import CutoffDescent.Basic

/-!
# The simultaneous descent and its correctness (Lemma `lem:onedescent`, cutoff part)

`Inst` packages the two trees at one threshold.  `F r` is the total weight of the positions of rank
at least `r` (the paper's `Ψ_t` evaluated at a rank).  The cutoff position `p*` of the paper is the
position whose rank `r` satisfies (W1) `R ≤ F r` and (W2) `F (r + 1) < R`; `exists_cut` and `cut_pos`
show that such a rank exists and is the rank of a position of positive weight.

The descent keeps one current node per tree (possibly empty), the accumulated weight `g` and the
accumulated number `c` of positive-weight positions.  `Inv` is the invariant of the paper: every
position outside the current subtrees is accumulated exactly when its rank exceeds `r`, and `p*`
lies in a current subtree.  The four update rules are `step`; `step_next` shows that each rule keeps
the invariant, and `descent_correct` is the resulting statement of the lemma.
-/
namespace CutoffDescent

/-- The two count/sum trees at one threshold (see the header of `Basic.lean`). -/
structure Inst where
  n : Bool → Nat
  rk : Bool → Nat → Nat
  w : Bool → Nat → Nat
  sp : Nat → Nat → Nat
  sp_gt : ∀ lo hi, lo + 2 ≤ hi → lo < sp lo hi
  sp_lt : ∀ lo hi, lo + 2 ≤ hi → sp lo hi < hi
  rk_mono : ∀ s i j, i < j → j < n s → rk s i < rk s j
  rk_disj : ∀ i j, i < n false → j < n true → rk false i ≠ rk true j

abbrev Node := Option (Nat × Nat)

/-- membership of index `j` in the node `[p.1, p.2)` -/
def inNode : Node → Nat → Bool
  | none, _ => false
  | some p, j => decide (p.1 ≤ j) && decide (j < p.2)

@[simp] theorem inNode_none (j : Nat) : inNode none j = false := rfl
@[simp] theorem inNode_some (p : Nat × Nat) (j : Nat) :
    inNode (some p) j = (decide (p.1 ≤ j) && decide (j < p.2)) := rfl

/-- number of positions of a node -/
def len : Node → Nat
  | none => 0
  | some p => p.2 - p.1

/-- replace the node of tree `s` -/
def upd (f : Bool → Node) (s : Bool) (v : Node) : Bool → Node := fun t => if t = s then v else f t

@[simp] theorem upd_same (f : Bool → Node) (s : Bool) (v : Node) : upd f s v s = v := by simp [upd]
@[simp] theorem upd_not (f : Bool → Node) (s : Bool) (v : Node) : upd f s v (!s) = f (!s) := by
  cases s <;> simp [upd]
@[simp] theorem upd_not' (f : Bool → Node) (s : Bool) (v : Node) : upd f (!s) v s = f s := by
  cases s <;> simp [upd]

theorem bool_cases (s xi : Bool) : s = xi ∨ s = !xi := by cases s <;> cases xi <;> simp

/-- state of the descent -/
structure St where
  nd : Bool → Node
  g : Nat
  c : Nat

inductive Res where
  | done (s : Bool) (j : Nat) (c : Nat)
  | next (st : St)

namespace Inst
variable (I : Inst)

theorem rk_le (s : Bool) {i j : Nat} (hij : i ≤ j) (hj : j < I.n s) : I.rk s i ≤ I.rk s j := by
  rcases Nat.lt_or_eq_of_le hij with h | h
  · exact Nat.le_of_lt (I.rk_mono s i j h hj)
  · subst h; exact Nat.le_refl _

theorem rk_inj {s t : Bool} {i j : Nat} (hi : i < I.n s) (hj : j < I.n t)
    (h : I.rk s i = I.rk t j) : s = t ∧ i = j := by
  cases s <;> cases t
  · refine ⟨rfl, ?_⟩
    rcases Nat.lt_trichotomy i j with h1 | h1 | h1
    · have := I.rk_mono false i j h1 hj; omega
    · exact h1
    · have := I.rk_mono false j i h1 hi; omega
  · exact absurd h (I.rk_disj i j hi hj)
  · exact absurd h.symm (I.rk_disj j i hj hi)
  · refine ⟨rfl, ?_⟩
    rcases Nat.lt_trichotomy i j with h1 | h1 | h1
    · have := I.rk_mono true i j h1 hj; omega
    · exact h1
    · have := I.rk_mono true j i h1 hi; omega

/-! ### The cutoff rank -/

/-- total weight of the positions of rank at least `r` -/
def F (r : Nat) : Nat := tot I.n (fun s j => decide (r ≤ I.rk s j)) I.w

/-- a strict upper bound on all ranks -/
def rkB : Nat :=
  sumIf (fun _ => true) (fun j => I.rk false j + 1) (I.n false) +
  sumIf (fun _ => true) (fun j => I.rk true j + 1) (I.n true)

theorem rk_lt_rkB {s : Bool} {j : Nat} (hj : j < I.n s) : I.rk s j < I.rkB := by
  unfold rkB
  cases s
  · have := le_sumIf (p := fun _ => true) (w := fun j => I.rk false j + 1) _ j hj rfl
    omega
  · have := le_sumIf (p := fun _ => true) (w := fun j => I.rk true j + 1) _ j hj rfl
    omega

theorem F_rkB : I.F I.rkB = 0 := by
  unfold F
  apply tot_false
  intro s j hj
  have := I.rk_lt_rkB hj
  simp only [decide_eq_false_iff_not]
  omega

theorem exists_cut {R : Nat} (hR : 0 < R) (h0 : R ≤ I.F 0) :
    ∃ r, R ≤ I.F r ∧ I.F (r + 1) < R := by
  have key : ∀ k, R ≤ I.F k ∨ ∃ r, R ≤ I.F r ∧ I.F (r + 1) < R := by
    intro k
    induction k with
    | zero => exact Or.inl h0
    | succ k ih =>
      rcases ih with h | h
      · by_cases h' : R ≤ I.F (k + 1)
        · exact Or.inl h'
        · exact Or.inr ⟨k, h, by omega⟩
      · exact Or.inr h
  rcases key I.rkB with h | h
  · rw [I.F_rkB] at h; omega
  · exact h

theorem F_split (r : Nat) :
    I.F r = I.F (r + 1) + tot I.n (fun s j => decide (I.rk s j = r)) I.w := by
  unfold F
  rw [← tot_or]
  · apply tot_congr
    intro s j _
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · intro s j _ hh
    simp only [decide_eq_true_eq] at hh
    omega

theorem cut_pos {R r : Nat} (hW1 : R ≤ I.F r) (hW2 : I.F (r + 1) < R) :
    ∃ s j, j < I.n s ∧ I.rk s j = r ∧ 0 < I.w s j := by
  have hs := I.F_split r
  have : 0 < tot I.n (fun s j => decide (I.rk s j = r)) I.w := by omega
  obtain ⟨s, j, hj, hp, hw⟩ := tot_pos this
  exact ⟨s, j, hj, by simpa using hp, hw⟩

/-! ### Tree nodes -/

/-- left child of an internal node; a leaf has no left part -/
def leftN (p : Nat × Nat) : Node := if p.1 + 2 ≤ p.2 then some (p.1, I.sp p.1 p.2) else none

/-- right child of an internal node; the right part of a leaf is the leaf itself -/
def rightN (p : Nat × Nat) : Nat × Nat := if p.1 + 2 ≤ p.2 then (I.sp p.1 p.2, p.2) else p

theorem rightN_fst_ge (p : Nat × Nat) : p.1 ≤ (I.rightN p).1 := by
  unfold rightN
  by_cases h : p.1 + 2 ≤ p.2
  · have := I.sp_gt p.1 p.2 h
    simp only [h, ite_true]
    omega
  · simp only [h, ite_false]
    omega

theorem rightN_snd (p : Nat × Nat) : (I.rightN p).2 = p.2 := by
  unfold rightN
  by_cases h : p.1 + 2 ≤ p.2 <;> simp [h]

theorem rightN_fst_lt (p : Nat × Nat) (hv : p.1 < p.2) : (I.rightN p).1 < p.2 := by
  unfold rightN
  by_cases h : p.1 + 2 ≤ p.2
  · simp only [h, ite_true]
    exact I.sp_lt _ _ h
  · simp only [h, ite_false]
    exact hv

theorem rightN_leaf (p : Nat × Nat) (h : ¬ p.1 + 2 ≤ p.2) : I.rightN p = p := by
  unfold rightN; simp [h]

theorem leftN_leaf (p : Nat × Nat) (h : ¬ p.1 + 2 ≤ p.2) : I.leftN p = none := by
  unfold leftN; simp [h]

/-- an index of the node lies in exactly one of its two parts -/
theorem mem_split (p : Nat × Nat) (j : Nat) :
    inNode (some p) j = (inNode (I.leftN p) j || inNode (some (I.rightN p)) j) := by
  unfold leftN rightN
  by_cases h : p.1 + 2 ≤ p.2
  · have h3 := I.sp_gt p.1 p.2 h
    have h4 := I.sp_lt p.1 p.2 h
    simp only [h, ite_true, inNode_some]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    omega
  · simp only [h, ite_false, inNode_none, Bool.false_or]

theorem mem_disj (p : Nat × Nat) (j : Nat) :
    ¬ (inNode (I.leftN p) j = true ∧ inNode (some (I.rightN p)) j = true) := by
  unfold leftN rightN
  by_cases h : p.1 + 2 ≤ p.2
  · simp only [h, ite_true, inNode_some, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp [h]

theorem left_lt (p : Nat × Nat) (j : Nat) (hj : inNode (I.leftN p) j = true) : j < (I.rightN p).1 := by
  unfold leftN at hj
  unfold rightN
  by_cases h : p.1 + 2 ≤ p.2
  · simp only [h, ite_true, inNode_some, Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
    omega
  · simp [h] at hj

theorem right_ge (p : Nat × Nat) (j : Nat) (hj : inNode (some (I.rightN p)) j = true) :
    (I.rightN p).1 ≤ j := by
  simp only [inNode_some, Bool.and_eq_true, decide_eq_true_eq] at hj
  exact hj.1

theorem right_sub (p : Nat × Nat) (j : Nat) (hj : inNode (some (I.rightN p)) j = true) :
    inNode (some p) j = true := by
  rw [I.mem_split p j, hj, Bool.or_true]

theorem left_sub (p : Nat × Nat) (j : Nat) (hj : inNode (I.leftN p) j = true) :
    inNode (some p) j = true := by
  rw [I.mem_split p j, hj, Bool.true_or]

theorem kappa_mem (p : Nat × Nat) (hv : p.1 < p.2) : inNode (some (I.rightN p)) (I.rightN p).1 = true := by
  simp only [inNode_some, Bool.and_eq_true, decide_eq_true_eq]
  have := I.rightN_fst_lt p hv
  have := I.rightN_snd p
  omega

theorem leftN_valid (p : Nat × Nat) (q : Nat × Nat) (h : I.leftN p = some q) :
    p.1 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ p.2 := by
  unfold leftN at h
  by_cases h2 : p.1 + 2 ≤ p.2
  · simp only [h2, ite_true, Option.some.injEq] at h
    subst h
    have := I.sp_gt p.1 p.2 h2
    have := I.sp_lt p.1 p.2 h2
    simp only
    omega
  · simp [h2] at h

theorem len_left (p : Nat × Nat) (hv : p.1 < p.2) : len (I.leftN p) < len (some p) := by
  unfold leftN
  by_cases h2 : p.1 + 2 ≤ p.2
  · have := I.sp_gt p.1 p.2 h2
    have := I.sp_lt p.1 p.2 h2
    simp only [h2, ite_true, len]
    omega
  · simp only [h2, ite_false, len]
    omega

theorem len_right_le (p : Nat × Nat) : len (some (I.rightN p)) ≤ len (some p) := by
  simp only [len]
  have := I.rightN_fst_ge p
  have := I.rightN_snd p
  omega

theorem len_right_lt (p : Nat × Nat) (h2 : p.1 + 2 ≤ p.2) : len (some (I.rightN p)) < len (some p) := by
  unfold rightN
  have := I.sp_gt p.1 p.2 h2
  have := I.sp_lt p.1 p.2 h2
  simp only [h2, ite_true, len]
  omega

/-! ### One step of the descent -/

/-- total weight of the positions of node `nd` of tree `s0` -/
def wNode (s0 : Bool) (nd : Node) : Nat := tot I.n (fun s j => decide (s = s0) && inNode nd j) I.w
/-- number of positive-weight positions of node `nd` of tree `s0` -/
def cNode (s0 : Bool) (nd : Node) : Nat := totc I.n (fun s j => decide (s = s0) && inNode nd j) I.w

/-- the current node whose right part has the higher lowest position (the nonempty one if the other is
empty): `ξ` of the paper -/
def pick (st : St) : Bool :=
  match st.nd false, st.nd true with
  | none, _ => true
  | some _, none => false
  | some a, some x => if I.rk true (I.rightN x).1 < I.rk false (I.rightN a).1 then false else true

/-- the stopping test: one current node is empty and the other is a leaf -/
def single (st : St) : Option (Bool × Nat) :=
  match st.nd false, st.nd true with
  | none, some p => if p.1 + 1 = p.2 then some (true, p.1) else none
  | some p, none => if p.1 + 1 = p.2 then some (false, p.1) else none
  | _, _ => none

/-- one step: the four rules of the paper (`ζ` internal: `γ₁ < R` / `γ₁ ≥ R`; `ζ` a leaf or empty:
`γ₂ ≥ R` / `γ₂ < R`) -/
def step (R : Nat) (st : St) : Res :=
  match single st with
  | some (s, j) => .done s j st.c
  | none =>
    match st.nd (I.pick st) with
    -- both nodes empty: unreachable under the invariant (`pick_some`); the C++ code throws here
    | none => .done (I.pick st) 0 st.c
    | some nx =>
      match st.nd (!(I.pick st)) with
      | some nz =>
        if nz.1 + 2 ≤ nz.2 then
          if st.g + I.wNode (I.pick st) (some (I.rightN nx)) + I.wNode (!(I.pick st)) (some (I.rightN nz)) < R
          then .next ⟨upd st.nd (I.pick st) (I.leftN nx),
                      st.g + I.wNode (I.pick st) (some (I.rightN nx)),
                      st.c + I.cNode (I.pick st) (some (I.rightN nx))⟩
          else .next ⟨upd st.nd (!(I.pick st)) (some (I.rightN nz)), st.g, st.c⟩
        else if R ≤ st.g + I.wNode (I.pick st) (some (I.rightN nx))
          then .next ⟨upd (upd st.nd (!(I.pick st)) none) (I.pick st) (some (I.rightN nx)), st.g, st.c⟩
          else .next ⟨upd st.nd (I.pick st) (I.leftN nx),
                      st.g + I.wNode (I.pick st) (some (I.rightN nx)),
                      st.c + I.cNode (I.pick st) (some (I.rightN nx))⟩
      | none =>
        if R ≤ st.g + I.wNode (I.pick st) (some (I.rightN nx))
          then .next ⟨upd (upd st.nd (!(I.pick st)) none) (I.pick st) (some (I.rightN nx)), st.g, st.c⟩
          else .next ⟨upd st.nd (I.pick st) (I.leftN nx),
                      st.g + I.wNode (I.pick st) (some (I.rightN nx)),
                      st.c + I.cNode (I.pick st) (some (I.rightN nx))⟩

/-- run the descent with a step budget -/
def run (R : Nat) : Nat → St → Option (Bool × Nat × Nat)
  | 0, _ => none
  | fuel + 1, st =>
    match I.step R st with
    | .done s j c => some (s, j, c)
    | .next st' => run R fuel st'

/-- the two roots, nothing accumulated -/
def init : St := ⟨fun s => if 0 < I.n s then some (0, I.n s) else none, 0, 0⟩

def size (st : St) : Nat := len (st.nd false) + len (st.nd true)

theorem len_sides (nd : Bool → Node) (xi : Bool) :
    len (nd false) + len (nd true) = len (nd xi) + len (nd (!xi)) := by
  cases xi <;> simp <;> omega

/-! ### The invariant -/

/-- accumulated positions: outside the current subtrees and of rank above `r` -/
def accP (r : Nat) (nd : Bool → Node) : Bool → Nat → Bool :=
  fun s j => !inNode (nd s) j && decide (r < I.rk s j)

structure Inv (r : Nat) (st : St) : Prop where
  valid : ∀ s p, st.nd s = some p → p.1 < p.2 ∧ p.2 ≤ I.n s
  mem : ∃ s j, j < I.n s ∧ inNode (st.nd s) j = true ∧ I.rk s j = r
  gacc : st.g = tot I.n (I.accP r st.nd) I.w
  cacc : st.c = totc I.n (I.accP r st.nd) I.w

section invariant
variable {I}
variable {r R : Nat} {st : St}

/-- positions outside the current subtrees never have rank `r` -/
theorem out_ne (hinv : I.Inv r st) {s : Bool} {j : Nat} (hj : j < I.n s)
    (hout : inNode (st.nd s) j = false) : I.rk s j ≠ r := by
  intro heq
  obtain ⟨s0, j0, hj0, hin0, hrk0⟩ := hinv.mem
  obtain ⟨rfl, rfl⟩ := I.rk_inj hj hj0 (heq.trans hrk0.symm)
  rw [hin0] at hout
  exact Bool.noConfusion hout

theorem node_lt (hinv : I.Inv r st) {s : Bool} {j : Nat} (hin : inNode (st.nd s) j = true) : j < I.n s := by
  cases h : st.nd s with
  | none => rw [h] at hin; simp at hin
  | some p =>
    rw [h] at hin
    have := hinv.valid s p h
    simp only [inNode_some, Bool.and_eq_true, decide_eq_true_eq] at hin
    omega

/-- (KA): if every current position of rank at least `r` lies in `S`, then `F r ≤ g + tot S` -/
theorem F_le (hinv : I.Inv r st) (S : Bool → Nat → Bool)
    (hS : ∀ s j, j < I.n s → inNode (st.nd s) j = true → r ≤ I.rk s j → S s j = true) :
    I.F r ≤ st.g + tot I.n S I.w := by
  have h1 : I.F r ≤ tot I.n (fun s j => I.accP r st.nd s j || S s j) I.w := by
    unfold F
    apply tot_mono
    intro s j hj hle
    simp only [decide_eq_true_eq] at hle
    simp only [Bool.or_eq_true]
    cases hin : inNode (st.nd s) j
    · left
      have := out_ne hinv hj hin
      simp only [accP, hin, Bool.not_false, Bool.true_and, decide_eq_true_eq]
      omega
    · right
      exact hS s j hj hin hle
  have h2 := tot_or_le (n := I.n) (w := I.w) (P := I.accP r st.nd) (Q := S)
  rw [hinv.gacc]
  omega

/-- (KB): accumulated positions and two disjoint sets of current positions of rank above `r` weigh at
most `F (r + 1)` together -/
theorem le_F (hinv : I.Inv r st) (S T : Bool → Nat → Bool)
    (hS : ∀ s j, j < I.n s → S s j = true → inNode (st.nd s) j = true ∧ r < I.rk s j)
    (hT : ∀ s j, j < I.n s → T s j = true → inNode (st.nd s) j = true ∧ r < I.rk s j)
    (hST : ∀ s j, j < I.n s → ¬ (S s j = true ∧ T s j = true)) :
    st.g + tot I.n S I.w + tot I.n T I.w ≤ I.F (r + 1) := by
  have e1 := tot_or (n := I.n) (w := I.w) (P := S) (Q := T) hST
  have e2 : tot I.n (fun s j => I.accP r st.nd s j || (S s j || T s j)) I.w =
      tot I.n (I.accP r st.nd) I.w + tot I.n (fun s j => S s j || T s j) I.w := tot_or (by
    intro s j hj hh
    obtain ⟨ha, hb⟩ := hh
    simp only [accP, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ha
    simp only [Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · have := (hS s j hj hb).1; rw [ha.1] at this; exact Bool.noConfusion this
    · have := (hT s j hj hb).1; rw [ha.1] at this; exact Bool.noConfusion this)
  have hm : tot I.n (fun s j => I.accP r st.nd s j || (S s j || T s j)) I.w ≤ I.F (r + 1) := by
    unfold F
    apply tot_mono
    intro s j hj hh
    simp only [Bool.or_eq_true] at hh
    simp only [decide_eq_true_eq]
    rcases hh with hh | hh | hh
    · simp only [accP, Bool.and_eq_true, decide_eq_true_eq] at hh
      omega
    · have := (hS s j hj hh).2; omega
    · have := (hT s j hj hh).2; omega
  rw [hinv.gacc]
  omega

/-- accumulating the right part `ξ_R` of the current node `ξ = nx` of tree `xi`, all of whose positions
have rank above `r`, keeps the invariant (rules `γ₁ < R` and `γ₂ < R`) -/
theorem accum_inv (hinv : I.Inv r st) {xi : Bool} {nx : Nat × Nat} (hnx : st.nd xi = some nx)
    (hgt : ∀ j, j < I.n xi → inNode (some (I.rightN nx)) j = true → r < I.rk xi j) :
    I.Inv r ⟨upd st.nd xi (I.leftN nx), st.g + I.wNode xi (some (I.rightN nx)),
             st.c + I.cNode xi (some (I.rightN nx))⟩ := by
  have hv := hinv.valid xi nx hnx
  -- pointwise: accumulated' = accumulated ∪ ξ_R
  have hpt : ∀ s j, j < I.n s →
      I.accP r (upd st.nd xi (I.leftN nx)) s j =
        (I.accP r st.nd s j || (decide (s = xi) && inNode (some (I.rightN nx)) j)) := by
    intro s j hj
    rcases bool_cases s xi with rfl | rfl
    · simp only [accP, upd_same]
      rw [hnx, I.mem_split nx j]
      have hd := I.mem_disj nx j
      cases hl : inNode (I.leftN nx) j <;> cases hr : inNode (some (I.rightN nx)) j
      · simp
      · have := hgt j hj hr
        simp [this]
      · simp
      · exact absurd ⟨hl, hr⟩ hd
    · simp only [accP, upd_not]
      cases xi <;> simp
  have hdisj : ∀ s j, j < I.n s →
      ¬ (I.accP r st.nd s j = true ∧ (decide (s = xi) && inNode (some (I.rightN nx)) j) = true) := by
    intro s j _ hh
    obtain ⟨ha, hb⟩ := hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨rfl, hb⟩ := hb
    simp only [accP, Bool.and_eq_true, Bool.not_eq_true'] at ha
    have := I.right_sub nx j hb
    rw [hnx, this] at ha
    exact Bool.noConfusion ha.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- valid
    intro s p hp
    rcases bool_cases s xi with rfl | rfl
    · simp only [upd_same] at hp
      have := I.leftN_valid nx p hp
      omega
    · simp only [upd_not] at hp
      exact hinv.valid _ p hp
  · -- mem: p* stays (it is not in ξ_R)
    obtain ⟨s0, j0, hj0, hin0, hrk0⟩ := hinv.mem
    refine ⟨s0, j0, hj0, ?_, hrk0⟩
    rcases bool_cases s0 xi with rfl | rfl
    · simp only [upd_same]
      rw [hnx, I.mem_split nx j0] at hin0
      simp only [Bool.or_eq_true] at hin0
      rcases hin0 with h | h
      · exact h
      · have := hgt j0 hj0 h; omega
    · simp only [upd_not]
      exact hin0
  · -- gacc
    show st.g + I.wNode xi (some (I.rightN nx)) = tot I.n (I.accP r (upd st.nd xi (I.leftN nx))) I.w
    have e := tot_or (n := I.n) (w := I.w) (P := I.accP r st.nd)
      (Q := fun s j => decide (s = xi) && inNode (some (I.rightN nx)) j) hdisj
    rw [tot_congr (fun s j hj => hpt s j hj), e, ← hinv.gacc]
    rfl
  · -- cacc
    show st.c + I.cNode xi (some (I.rightN nx)) = totc I.n (I.accP r (upd st.nd xi (I.leftN nx))) I.w
    have e := totc_or (n := I.n) (w := I.w) (P := I.accP r st.nd)
      (Q := fun s j => decide (s = xi) && inNode (some (I.rightN nx)) j) hdisj
    rw [totc_congr (fun s j hj => hpt s j hj), e, ← hinv.cacc]
    rfl

/-- shrinking the current subtrees by positions of rank below `r` keeps the invariant (rules
`γ₁ ≥ R` and `γ₂ ≥ R`) -/
theorem discard_inv (hinv : I.Inv r st) (nd' : Bool → Node)
    (hval : ∀ s p, nd' s = some p → p.1 < p.2 ∧ p.2 ≤ I.n s)
    (hsub : ∀ s j, j < I.n s → inNode (nd' s) j = true → inNode (st.nd s) j = true)
    (hlow : ∀ s j, j < I.n s → inNode (st.nd s) j = true → inNode (nd' s) j = false → I.rk s j < r) :
    I.Inv r ⟨nd', st.g, st.c⟩ := by
  have hpt : ∀ s j, j < I.n s → I.accP r nd' s j = I.accP r st.nd s j := by
    intro s j hj
    simp only [accP]
    cases h1 : inNode (st.nd s) j <;> cases h2 : inNode (nd' s) j
    · rfl
    · have := hsub s j hj h2; rw [h1] at this; exact Bool.noConfusion this
    · have := hlow s j hj h1 h2
      simp only [Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and]
      simp only [decide_eq_false_iff_not]
      omega
    · rfl
  refine ⟨hval, ?_, ?_, ?_⟩
  · obtain ⟨s0, j0, hj0, hin0, hrk0⟩ := hinv.mem
    refine ⟨s0, j0, hj0, ?_, hrk0⟩
    cases h : inNode (nd' s0) j0
    · have := hlow s0 j0 hj0 hin0 h; omega
    · rfl
  · show st.g = _
    rw [tot_congr hpt]
    exact hinv.gacc
  · show st.c = _
    rw [totc_congr hpt]
    exact hinv.cacc

/-- the side not picked is `!xi` -/
theorem pick_cases (st : St) :
    (st.nd false = none ∧ I.pick st = true) ∨
    (∃ a, st.nd false = some a ∧ st.nd true = none ∧ I.pick st = false) ∨
    (∃ a x, st.nd false = some a ∧ st.nd true = some x ∧
      ((I.rk true (I.rightN x).1 < I.rk false (I.rightN a).1 ∧ I.pick st = false) ∨
       (¬ I.rk true (I.rightN x).1 < I.rk false (I.rightN a).1 ∧ I.pick st = true))) := by
  unfold pick
  cases h1 : st.nd false with
  | none => left; exact ⟨rfl, rfl⟩
  | some a =>
    cases h2 : st.nd true with
    | none => right; left; exact ⟨a, rfl, rfl, rfl⟩
    | some x =>
      right; right
      refine ⟨a, x, rfl, rfl, ?_⟩
      by_cases h : I.rk true (I.rightN x).1 < I.rk false (I.rightN a).1
      · left; exact ⟨h, by simp [h]⟩
      · right; exact ⟨h, by simp [h]⟩

/-- rule for choosing `ξ`: if both nodes are nonempty, the picked node's right part starts higher -/
theorem pick_higher (hinv : I.Inv r st) {nx nz : Nat × Nat} (hnx : st.nd (I.pick st) = some nx)
    (hnz : st.nd (!(I.pick st)) = some nz) :
    I.rk (!(I.pick st)) (I.rightN nz).1 < I.rk (I.pick st) (I.rightN nx).1 := by
  rcases I.pick_cases st with ⟨h1, h2⟩ | ⟨a, h1, h2, h3⟩ | ⟨a, x, h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
  · rw [h2] at hnz; simp only [Bool.not_true] at hnz; rw [h1] at hnz; cases hnz
  · rw [h3] at hnz; simp only [Bool.not_false] at hnz; rw [h2] at hnz; cases hnz
  · rw [h4] at hnx hnz ⊢
    simp only [Bool.not_false] at hnz
    rw [h1] at hnx; rw [h2] at hnz
    simp only [Option.some.injEq] at hnx hnz
    subst hnx; subst hnz
    exact h3
  · rw [h4] at hnx hnz ⊢
    simp only [Bool.not_true] at hnz
    rw [h2] at hnx; rw [h1] at hnz
    simp only [Option.some.injEq] at hnx hnz
    subst hnx; subst hnz
    have va := hinv.valid false a h1
    have vx := hinv.valid true x h2
    have ha := I.rightN_fst_lt a va.1
    have hx := I.rightN_fst_lt x vx.1
    have hne := I.rk_disj (I.rightN a).1 (I.rightN x).1 (by omega) (by omega)
    simp only [Bool.not_true]
    omega

theorem pick_some (hinv : I.Inv r st) : ∃ nx, st.nd (I.pick st) = some nx := by
  obtain ⟨s0, j0, _, hin0, _⟩ := hinv.mem
  rcases I.pick_cases st with ⟨h1, h2⟩ | ⟨a, h1, h2, h3⟩ | ⟨a, x, h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
  · rw [h2]
    cases h : st.nd true with
    | some x => exact ⟨x, rfl⟩
    | none =>
      exfalso
      cases s0
      · rw [h1] at hin0; simp at hin0
      · rw [h] at hin0; simp at hin0
  · exact ⟨a, by rw [h3]; exact h1⟩
  · exact ⟨a, by rw [h4]; exact h1⟩
  · exact ⟨x, by rw [h4]; exact h2⟩

/-- under the invariant, `single st = some (s, j)` means that `(s, j)` is the only current position -/
theorem single_spec (hinv : I.Inv r st) {s : Bool} {j : Nat} (h : single st = some (s, j)) :
    j < I.n s ∧ inNode (st.nd s) j = true ∧
      ∀ t i, inNode (st.nd t) i = true → t = s ∧ i = j := by
  unfold single at h
  cases h1 : st.nd false with
  | none =>
    cases h2 : st.nd true with
    | none => rw [h1, h2] at h; simp at h
    | some p =>
      rw [h1, h2] at h
      simp only at h
      by_cases hp : p.1 + 1 = p.2
      · simp only [hp, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv := hinv.valid true p h2
        refine ⟨by omega, ?_, ?_⟩
        · rw [h2]; simp only [inNode_some, Bool.and_eq_true, decide_eq_true_eq]; omega
        · intro t i hi
          cases t
          · rw [h1] at hi; simp at hi
          · rw [h2] at hi
            simp only [inNode_some, Bool.and_eq_true, decide_eq_true_eq] at hi
            exact ⟨rfl, by omega⟩
      · simp [hp] at h
  | some p =>
    cases h2 : st.nd true with
    | some q => rw [h1, h2] at h; simp at h
    | none =>
      rw [h1, h2] at h
      simp only at h
      by_cases hp : p.1 + 1 = p.2
      · simp only [hp, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv := hinv.valid false p h1
        refine ⟨by omega, ?_, ?_⟩
        · rw [h1]; simp only [inNode_some, Bool.and_eq_true, decide_eq_true_eq]; omega
        · intro t i hi
          cases t
          · rw [h1] at hi
            simp only [inNode_some, Bool.and_eq_true, decide_eq_true_eq] at hi
            exact ⟨rfl, by omega⟩
          · rw [h2] at hi; simp at hi
      · simp [hp] at h

/-- `single st = none` excludes "one node empty, the other a leaf" -/
theorem single_none (hinv : I.Inv r st) (h : single st = none) {xi : Bool} {nx : Nat × Nat}
    (hnx : st.nd xi = some nx) (hz : st.nd (!xi) = none) : nx.1 + 2 ≤ nx.2 := by
  have hv := hinv.valid xi nx hnx
  unfold single at h
  cases xi
  · simp only [Bool.not_false] at hz
    rw [hnx, hz] at h
    simp only at h
    by_cases hp : nx.1 + 1 = nx.2
    · simp [hp] at h
    · omega
  · simp only [Bool.not_true] at hz
    rw [hnx, hz] at h
    simp only at h
    by_cases hp : nx.1 + 1 = nx.2
    · simp [hp] at h
    · omega

/-! ### The four rules keep the invariant -/

/-- current positions are in `ξ` or in `ζ` -/
theorem cur_cases (xi : Bool) (s : Bool) (j : Nat) {nd : Bool → Node} (h : inNode (nd s) j = true) :
    (s = xi ∧ inNode (nd xi) j = true) ∨ (s = !xi ∧ inNode (nd (!xi)) j = true) := by
  rcases bool_cases s xi with rfl | rfl
  · left; exact ⟨rfl, h⟩
  · right; exact ⟨rfl, h⟩

theorem rank_right (_hinv : I.Inv r st) {xi : Bool} {nx : Nat × Nat} (_hnx : st.nd xi = some nx)
    {j : Nat} (hj : j < I.n xi) (h : inNode (some (I.rightN nx)) j = true) :
    I.rk xi (I.rightN nx).1 ≤ I.rk xi j :=
  I.rk_le xi (I.right_ge nx j h) hj

theorem rank_left (hinv : I.Inv r st) {xi : Bool} {nx : Nat × Nat} (hnx : st.nd xi = some nx)
    {j : Nat} (h : inNode (I.leftN nx) j = true) :
    I.rk xi j < I.rk xi (I.rightN nx).1 := by
  have hv := hinv.valid xi nx hnx
  have := I.rightN_fst_lt nx hv.1
  exact I.rk_mono xi j _ (I.left_lt nx j h) (by omega)

/-- rule 1 (`ζ` internal, `γ₁ < R`): `ξ_R` lies above `p*` -/
theorem rule1 (hinv : I.Inv r st) (hW1 : R ≤ I.F r) {xi : Bool} {nx nz : Nat × Nat}
    (hnx : st.nd xi = some nx) (hnz : st.nd (!xi) = some nz)
    (hhigh : I.rk (!xi) (I.rightN nz).1 < I.rk xi (I.rightN nx).1)
    (hlt : st.g + I.wNode xi (some (I.rightN nx)) + I.wNode (!xi) (some (I.rightN nz)) < R) :
    ∀ j, j < I.n xi → inNode (some (I.rightN nx)) j = true → r < I.rk xi j := by
  have hvx := hinv.valid xi nx hnx
  have hvz := hinv.valid (!xi) nz hnz
  have hkap : r < I.rk xi (I.rightN nx).1 := by
    apply Nat.lt_of_not_le
    intro hle
    have hF := F_le hinv (fun s j => (decide (s = xi) && inNode (some (I.rightN nx)) j) ||
        (decide (s = !xi) && inNode (some (I.rightN nz)) j)) (by
      intro s j hj hin hrj
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases cur_cases xi s j hin with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · left
        refine ⟨rfl, ?_⟩
        rw [hnx, I.mem_split nx j] at h
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · have := rank_left hinv hnx h; omega
        · exact h
      · right
        refine ⟨rfl, ?_⟩
        rw [hnz, I.mem_split nz j] at h
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · have := rank_left hinv hnz h; omega
        · exact h)
    have h2 : tot I.n (fun s j => (decide (s = xi) && inNode (some (I.rightN nx)) j) ||
          (decide (s = !xi) && inNode (some (I.rightN nz)) j)) I.w ≤
        tot I.n (fun s j => decide (s = xi) && inNode (some (I.rightN nx)) j) I.w +
        tot I.n (fun s j => decide (s = !xi) && inNode (some (I.rightN nz)) j) I.w := tot_or_le
    unfold wNode at hlt
    omega
  intro j hj h
  have := rank_right hinv hnx hj h
  omega

/-- rule 2 (`ζ` internal, `γ₁ ≥ R`): `ζ_L` lies below `p*` -/
theorem rule2 (hinv : I.Inv r st) (hW2 : I.F (r + 1) < R) {xi : Bool} {nx nz : Nat × Nat}
    (hnx : st.nd xi = some nx) (hnz : st.nd (!xi) = some nz)
    (hhigh : I.rk (!xi) (I.rightN nz).1 < I.rk xi (I.rightN nx).1)
    (hge : ¬ st.g + I.wNode xi (some (I.rightN nx)) + I.wNode (!xi) (some (I.rightN nz)) < R) :
    I.rk (!xi) (I.rightN nz).1 ≤ r := by
  have hvx := hinv.valid xi nx hnx
  have hvz := hinv.valid (!xi) nz hnz
  apply Nat.le_of_not_lt
  intro hlt
  have h := le_F hinv (fun s j => decide (s = xi) && inNode (some (I.rightN nx)) j)
    (fun s j => decide (s = !xi) && inNode (some (I.rightN nz)) j)
    (by
      intro s j hj hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨rfl, hh⟩ := hh
      refine ⟨by rw [hnx]; exact I.right_sub nx j hh, ?_⟩
      have := rank_right hinv hnx hj hh
      omega)
    (by
      intro s j hj hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨rfl, hh⟩ := hh
      refine ⟨by rw [hnz]; exact I.right_sub nz j hh, ?_⟩
      have := rank_right hinv hnz hj hh
      omega)
    (by
      intro s j _ hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ := hh
      rw [h1] at h2
      cases xi <;> simp at h2)
  unfold wNode at hge
  omega

/-- rule 3 (`ζ` a leaf or empty, `γ₂ ≥ R`): `p*` is in `ξ_R` -/
theorem rule3 (hinv : I.Inv r st) (hW2 : I.F (r + 1) < R) {xi : Bool} {nx : Nat × Nat}
    (hnx : st.nd xi = some nx) (hge : R ≤ st.g + I.wNode xi (some (I.rightN nx))) :
    I.rk xi (I.rightN nx).1 ≤ r := by
  apply Nat.le_of_not_lt
  intro hlt
  have h := le_F hinv (fun s j => decide (s = xi) && inNode (some (I.rightN nx)) j)
    (fun _ _ => false)
    (by
      intro s j hj hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨rfl, hh⟩ := hh
      refine ⟨by rw [hnx]; exact I.right_sub nx j hh, ?_⟩
      have := rank_right hinv hnx hj hh
      omega)
    (by intro s j _ hh; exact Bool.noConfusion hh)
    (by intro s j _ hh; exact Bool.noConfusion hh.2)
  unfold wNode at hge
  omega

/-- rule 4 (`ζ` a leaf or empty, `γ₂ < R`): `ξ_R` lies above `p*` -/
theorem rule4 (hinv : I.Inv r st) (hW1 : R ≤ I.F r) {xi : Bool} {nx : Nat × Nat}
    (hnx : st.nd xi = some nx)
    (hz : st.nd (!xi) = none ∨ ∃ nz, st.nd (!xi) = some nz ∧ ¬ nz.1 + 2 ≤ nz.2 ∧
      I.rk (!xi) (I.rightN nz).1 < I.rk xi (I.rightN nx).1)
    (hlt : ¬ R ≤ st.g + I.wNode xi (some (I.rightN nx))) :
    ∀ j, j < I.n xi → inNode (some (I.rightN nx)) j = true → r < I.rk xi j := by
  have hvx := hinv.valid xi nx hnx
  have hkap : r < I.rk xi (I.rightN nx).1 := by
    apply Nat.lt_of_not_le
    intro hle
    have hF := F_le hinv (fun s j => decide (s = xi) && inNode (some (I.rightN nx)) j) (by
      intro s j hj hin hrj
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rcases cur_cases xi s j hin with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · refine ⟨rfl, ?_⟩
        rw [hnx, I.mem_split nx j] at h
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · have := rank_left hinv hnx h; omega
        · exact h
      · exfalso
        rcases hz with hz | ⟨nz, hnz, hleaf, hhigh⟩
        · rw [hz] at h; simp at h
        · rw [hnz] at h
          have hvz := hinv.valid (!xi) nz hnz
          rw [I.rightN_leaf nz hleaf] at hhigh
          simp only [inNode_some, Bool.and_eq_true, decide_eq_true_eq] at h
          have : j = nz.1 := by omega
          subst this
          omega)
    unfold wNode at hlt
    omega
  intro j hj h
  have := rank_right hinv hnx hj h
  omega

/-! ### The step lemma -/

/-- how the current nodes change in one step (used for the step bounds) -/
inductive Shape (I : Inst) (st st' : St) : Prop
  | acc (xi : Bool) (nx : Nat × Nat) (hnx : st.nd xi = some nx)
      (h : st'.nd = upd st.nd xi (I.leftN nx))
  | rightZ (z : Bool) (nz : Nat × Nat) (hnz : st.nd z = some nz) (hint : nz.1 + 2 ≤ nz.2)
      (h : st'.nd = upd st.nd z (some (I.rightN nz)))
  | keep (xi : Bool) (nx : Nat × Nat) (hnx : st.nd xi = some nx)
      (h : st'.nd = upd (upd st.nd (!xi) none) xi (some (I.rightN nx)))
      (hcase : nx.1 + 2 ≤ nx.2 ∨ ∃ nz, st.nd (!xi) = some nz)

theorem step_next (hinv : I.Inv r st) (hW1 : R ≤ I.F r) (hW2 : I.F (r + 1) < R) {st' : St}
    (h : I.step R st = .next st') : I.Inv r st' ∧ Shape I st st' := by
  unfold step at h
  split at h
  · cases h
  · rename_i hsingle
    split at h
    · cases h
    · rename_i nx hnx
      have hvx := hinv.valid _ nx hnx
      split at h
      · rename_i nz hnz
        have hhigh := pick_higher hinv hnx hnz
        have hvz := hinv.valid _ nz hnz
        split at h
        · rename_i hint
          split at h
          · rename_i hlt
            cases h
            exact ⟨accum_inv hinv hnx (rule1 hinv hW1 hnx hnz hhigh hlt), Shape.acc _ nx hnx rfl⟩
          · rename_i hge
            cases h
            have hk := rule2 hinv hW2 hnx hnz hhigh hge
            refine ⟨discard_inv hinv _ ?_ ?_ ?_, Shape.rightZ _ nz hnz hint rfl⟩
            · intro s p hp
              rcases bool_cases s (I.pick st) with rfl | rfl
              · simp only [upd_not'] at hp
                exact hinv.valid _ p hp
              · simp only [upd_same, Option.some.injEq] at hp
                subst hp
                have := I.rightN_fst_lt nz hvz.1
                rw [I.rightN_snd]
                omega
            · intro s j _ hin
              rcases bool_cases s (I.pick st) with rfl | rfl
              · simp only [upd_not'] at hin
                exact hin
              · simp only [upd_same] at hin
                rw [hnz]; exact I.right_sub nz j hin
            · intro s j hj hin hout
              rcases bool_cases s (I.pick st) with rfl | rfl
              · simp only [upd_not'] at hout
                rw [hout] at hin; exact Bool.noConfusion hin
              · simp only [upd_same] at hout
                rw [hnz, I.mem_split nz j, hout, Bool.or_false] at hin
                have := rank_left hinv hnz hin
                omega
        · rename_i hleaf
          split at h
          · rename_i hge
            cases h
            have hk := rule3 hinv hW2 hnx hge
            refine ⟨discard_inv hinv _ ?_ ?_ ?_, Shape.keep _ nx hnx rfl (Or.inr ⟨nz, hnz⟩)⟩
            · intro s p hp
              rcases bool_cases s (I.pick st) with rfl | rfl
              · simp only [upd_same, Option.some.injEq] at hp
                subst hp
                have := I.rightN_fst_lt nx hvx.1
                rw [I.rightN_snd]
                omega
              · simp only [upd_not, upd_same] at hp
                cases hp
            · intro s j _ hin
              rcases bool_cases s (I.pick st) with rfl | rfl
              · simp only [upd_same] at hin
                rw [hnx]; exact I.right_sub nx j hin
              · simp only [upd_not, upd_same] at hin
                simp at hin
            · intro s j hj hin hout
              rcases bool_cases s (I.pick st) with rfl | rfl
              · simp only [upd_same] at hout
                rw [hnx, I.mem_split nx j, hout, Bool.or_false] at hin
                have := rank_left hinv hnx hin
                omega
              · -- the leaf ζ lies below p*
                rw [hnz] at hin
                rw [I.rightN_leaf nz hleaf] at hhigh
                simp only [inNode_some, Bool.and_eq_true, decide_eq_true_eq] at hin
                have : j = nz.1 := by omega
                subst this
                omega
          · rename_i hlt
            cases h
            exact ⟨accum_inv hinv hnx (rule4 hinv hW1 hnx (Or.inr ⟨nz, hnz, hleaf, hhigh⟩) hlt),
              Shape.acc _ nx hnx rfl⟩
      · rename_i hz
        split at h
        · rename_i hge
          cases h
          have hk := rule3 hinv hW2 hnx hge
          refine ⟨discard_inv hinv _ ?_ ?_ ?_,
            Shape.keep _ nx hnx rfl (Or.inl (single_none hinv hsingle hnx hz))⟩
          · intro s p hp
            rcases bool_cases s (I.pick st) with rfl | rfl
            · simp only [upd_same, Option.some.injEq] at hp
              subst hp
              have := I.rightN_fst_lt nx hvx.1
              rw [I.rightN_snd]
              omega
            · simp only [upd_not, upd_same] at hp
              cases hp
          · intro s j _ hin
            rcases bool_cases s (I.pick st) with rfl | rfl
            · simp only [upd_same] at hin
              rw [hnx]; exact I.right_sub nx j hin
            · simp only [upd_not, upd_same] at hin
              simp at hin
          · intro s j hj hin hout
            rcases bool_cases s (I.pick st) with rfl | rfl
            · simp only [upd_same] at hout
              rw [hnx, I.mem_split nx j, hout, Bool.or_false] at hin
              have := rank_left hinv hnx hin
              omega
            · rw [hz] at hin; simp at hin
        · rename_i hlt
          cases h
          exact ⟨accum_inv hinv hnx (rule4 hinv hW1 hnx (Or.inl hz) hlt), Shape.acc _ nx hnx rfl⟩

/-- at the stop, the single remaining position has rank `r` and `c` counts the positive-weight
positions above it -/
theorem step_done (hinv : I.Inv r st) {s : Bool} {j c : Nat} (h : I.step R st = .done s j c) :
    j < I.n s ∧ I.rk s j = r ∧ c = totc I.n (fun t i => decide (r < I.rk t i)) I.w := by
  unfold step at h
  split at h
  · rename_i s' j' hs
    cases h
    obtain ⟨hj, hin, huniq⟩ := single_spec hinv hs
    obtain ⟨s0, j0, hj0, hin0, hrk0⟩ := hinv.mem
    obtain ⟨rfl, rfl⟩ := huniq s0 j0 hin0
    refine ⟨hj, hrk0, ?_⟩
    rw [hinv.cacc]
    apply totc_congr
    intro t i hi
    simp only [accP]
    cases hti : inNode (st.nd t) i
    · simp
    · obtain ⟨rfl, rfl⟩ := huniq t i hti
      simp [hrk0]
  · split at h
    · rename_i hn
      obtain ⟨nx, hnx⟩ := pick_some hinv
      rw [hnx] at hn
      cases hn
    · split at h
      · split at h
        · split at h <;> cases h
        · split at h <;> cases h
      · split at h <;> cases h

end invariant

/-! ### Initial state and the run -/

theorem init_inv {r : Nat} (hp : ∃ s j, j < I.n s ∧ I.rk s j = r) : I.Inv r I.init := by
  have hin : ∀ s j, j < I.n s → inNode (I.init.nd s) j = true := by
    intro s j hj
    simp only [init]
    have : 0 < I.n s := by omega
    simp only [this, ite_true, inNode_some, Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s p hp
    simp only [init] at hp
    by_cases h : 0 < I.n s
    · simp only [h, ite_true, Option.some.injEq] at hp
      subst hp
      simp only
      omega
    · simp only [h, ite_false] at hp
      cases hp
  · obtain ⟨s, j, hj, hr⟩ := hp
    exact ⟨s, j, hj, hin s j hj, hr⟩
  · show 0 = _
    rw [tot_false]
    intro s j hj
    simp [accP, hin s j hj]
  · show 0 = _
    rw [totc_false]
    intro s j hj
    simp [accP, hin s j hj]

theorem init_size : size I.init = I.n false + I.n true := by
  simp only [size, init]
  by_cases h1 : 0 < I.n false <;> by_cases h2 : 0 < I.n true <;> simp [h1, h2, len] <;> omega

/-- the measure `size` decreases along every transition shape -/
theorem shape_size {st st' : St} (hv : ∀ s p, st.nd s = some p → p.1 < p.2)
    (hs : Shape I st st') : size st' < size st := by
  cases hs with
  | acc xi nx hnx h =>
    have e1 : size st = len (some nx) + len (st.nd (!xi)) := by
      simp only [size]; rw [len_sides st.nd xi, hnx]
    have e2 : size st' = len (I.leftN nx) + len (st.nd (!xi)) := by
      simp only [size]; rw [len_sides st'.nd xi, h, upd_same, upd_not]
    have := I.len_left nx (hv xi nx hnx)
    omega
  | rightZ z nz hnz hint h =>
    have e1 : size st = len (some nz) + len (st.nd (!z)) := by
      simp only [size]; rw [len_sides st.nd z, hnz]
    have e2 : size st' = len (some (I.rightN nz)) + len (st.nd (!z)) := by
      simp only [size]; rw [len_sides st'.nd z, h, upd_same, upd_not]
    have := I.len_right_lt nz hint
    omega
  | keep xi nx hnx h hcase =>
    have e1 : size st = len (some nx) + len (st.nd (!xi)) := by
      simp only [size]; rw [len_sides st.nd xi, hnx]
    have e2 : size st' = len (some (I.rightN nx)) + len none := by
      simp only [size]; rw [len_sides st'.nd xi, h, upd_same, upd_not, upd_same]
    rcases hcase with hint | ⟨nz, hnz⟩
    · have := I.len_right_lt nx hint
      simp only [len] at e1 e2 this
      omega
    · have := I.len_right_le nx
      have hz := hv (!xi) nz hnz
      rw [hnz] at e1
      simp only [len] at e1 e2 this
      omega

theorem run_spec {R r : Nat} (hW1 : R ≤ I.F r) (hW2 : I.F (r + 1) < R) :
    ∀ fuel st, I.Inv r st → size st < fuel →
      ∃ s j c, I.run R fuel st = some (s, j, c) ∧ j < I.n s ∧ I.rk s j = r ∧
        c = totc I.n (fun t i => decide (r < I.rk t i)) I.w := by
  intro fuel
  induction fuel with
  | zero => intro st _ h; omega
  | succ k ih =>
    intro st hinv hsz
    simp only [run]
    cases hstep : I.step R st with
    | done s j c =>
      obtain ⟨hj, hr, hc⟩ := step_done hinv hstep
      exact ⟨s, j, c, rfl, hj, hr, hc⟩
    | next st' =>
      obtain ⟨hinv', hshape⟩ := step_next hinv hW1 hW2 hstep
      have := I.shape_size (fun s p hp => (hinv.valid s p hp).1) hshape
      exact ih st' hinv' (by omega)

/-- **Lemma `lem:onedescent`, cutoff part.**  For any instance (arbitrary tree shapes, arbitrary
interleaving of the two trees in the global order, arbitrary nonnegative weights) and any `R` with
`0 < R ≤` total weight, the descent stops at a position `(s, j)` of positive weight whose rank `ρ`
satisfies `R ≤ F ρ` (W1) and `F (ρ + 1) < R` (W2), i.e. at the cutoff position `p*`, and returns the
number `c` of positive-weight positions above it.  It needs fewer than `n false + n true + 1` steps. -/
theorem descent_correct {R : Nat} (hR : 0 < R) (hRt : R ≤ I.F 0) :
    ∃ s j c, I.run R (I.n false + I.n true + 1) I.init = some (s, j, c) ∧
      j < I.n s ∧ 0 < I.w s j ∧ R ≤ I.F (I.rk s j) ∧ I.F (I.rk s j + 1) < R ∧
      c = totc I.n (fun t i => decide (I.rk s j < I.rk t i)) I.w := by
  obtain ⟨r, hW1, hW2⟩ := I.exists_cut hR hRt
  obtain ⟨s0, j0, hj0, hrk0, hw0⟩ := I.cut_pos hW1 hW2
  obtain ⟨s, j, c, hrun, hj, hrk, hc⟩ :=
    I.run_spec hW1 hW2 (I.n false + I.n true + 1) I.init (I.init_inv ⟨s0, j0, hj0, hrk0⟩)
      (by rw [I.init_size]; omega)
  obtain ⟨rfl, rfl⟩ := I.rk_inj hj hj0 (hrk.trans hrk0.symm)
  refine ⟨_, _, c, hrun, hj, hw0, ?_, ?_, ?_⟩
  · rw [hrk]; exact hW1
  · rw [hrk]; exact hW2
  · rw [hrk]; exact hc

end Inst

end CutoffDescent
