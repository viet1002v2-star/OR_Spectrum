import CutoffDescent.Descent

/-!
# Step bound: `O(log N)` iterations for balanced trees (Lemma `lem:onedescent`, last sentence)

With the balanced split `sp lo hi = (lo + hi) / 2`, a node of length `d` has children of lengths
`d / 2` and `(d + 1) / 2`, and its height is `ht d = ⌈log₂ d⌉`.  The potential
`Φ = Σ_trees (ht (length of current node) + 1)` (empty nodes count 0) drops by at least one in every
step: each step moves a current node one level down or removes a leaf.  Hence the descent stops after at
most `Φ(roots) ≤ 2k + 2` steps when both trees have at most `2^k` positions.

Each step reads O(1) stored node fields (counts, sums, the key of the first position of a right part);
this cost-model statement is not formalized, only the number of iterations is.
-/
namespace CutoffDescent

/-- height of a balanced tree over `n` positions: `⌈log₂ n⌉` -/
def ht (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + ht ((n + 1) / 2)
termination_by n
decreasing_by omega

theorem ht_small (n : Nat) (h : n ≤ 1) : ht n = 0 := by
  rw [ht]; simp [h]

theorem ht_big (n : Nat) (h : 2 ≤ n) : ht n = 1 + ht ((n + 1) / 2) := by
  rw [ht]; simp [show ¬ n ≤ 1 by omega]

theorem ht_mono : ∀ a b, a ≤ b → ht a ≤ ht b
  | a, b, h => by
    by_cases ha : a ≤ 1
    · rw [ht_small a ha]; exact Nat.zero_le _
    · rw [ht_big a (by omega), ht_big b (by omega)]
      have := ht_mono ((a + 1) / 2) ((b + 1) / 2) (by omega)
      omega
termination_by _ b => b
decreasing_by omega

theorem ht_le : ∀ k n, n ≤ 2 ^ k → ht n ≤ k
  | 0, n, h => by
    simp at h
    rw [ht_small n (by omega)]
    exact Nat.le_refl 0
  | k + 1, n, h => by
    by_cases hn : n ≤ 1
    · rw [ht_small n hn]; exact Nat.zero_le _
    · rw [ht_big n (by omega)]
      have h2 : (n + 1) / 2 ≤ 2 ^ k := by
        rw [Nat.pow_succ] at h
        omega
      have := ht_le k ((n + 1) / 2) h2
      omega

/-- potential of one node -/
def phi : Node → Nat
  | none => 0
  | some p => ht (p.2 - p.1) + 1

namespace Inst
variable (I : Inst)

def pot (st : St) : Nat := phi (st.nd false) + phi (st.nd true)

theorem phi_sides (nd : Bool → Node) (xi : Bool) :
    phi (nd false) + phi (nd true) = phi (nd xi) + phi (nd (!xi)) := by
  cases xi <;> simp <;> omega

section halving
variable {I}
variable (hsp : ∀ lo hi, I.sp lo hi = (lo + hi) / 2)
include hsp

theorem phi_left (p : Nat × Nat) (_hv : p.1 < p.2) : phi (I.leftN p) < phi (some p) := by
  unfold leftN
  by_cases h2 : p.1 + 2 ≤ p.2
  · simp only [h2, ite_true, phi, hsp]
    have e1 : (p.1 + p.2) / 2 - p.1 = (p.2 - p.1) / 2 := by omega
    rw [e1, ht_big (p.2 - p.1) (by omega)]
    have := ht_mono ((p.2 - p.1) / 2) ((p.2 - p.1 + 1) / 2) (by omega)
    omega
  · simp only [h2, ite_false, phi]
    omega

theorem phi_right_lt (p : Nat × Nat) (h2 : p.1 + 2 ≤ p.2) : phi (some (I.rightN p)) < phi (some p) := by
  unfold rightN
  simp only [h2, ite_true, phi, hsp]
  have e1 : p.2 - (p.1 + p.2) / 2 = (p.2 - p.1 + 1) / 2 := by omega
  rw [e1, ht_big (p.2 - p.1) (by omega)]
  omega

theorem phi_right_le (p : Nat × Nat) : phi (some (I.rightN p)) ≤ phi (some p) := by
  by_cases h2 : p.1 + 2 ≤ p.2
  · exact Nat.le_of_lt (phi_right_lt hsp p h2)
  · rw [I.rightN_leaf p h2]; exact Nat.le_refl _

/-- the potential drops along every transition shape -/
theorem shape_pot {st st' : St} (hv : ∀ s p, st.nd s = some p → p.1 < p.2)
    (hs : Shape I st st') : pot st' < pot st := by
  cases hs with
  | acc xi nx hnx h =>
    have e1 : pot st = phi (some nx) + phi (st.nd (!xi)) := by
      simp only [pot]; rw [phi_sides st.nd xi, hnx]
    have e2 : pot st' = phi (I.leftN nx) + phi (st.nd (!xi)) := by
      simp only [pot]; rw [phi_sides st'.nd xi, h, upd_same, upd_not]
    have := phi_left hsp nx (hv xi nx hnx)
    omega
  | rightZ z nz hnz hint h =>
    have e1 : pot st = phi (some nz) + phi (st.nd (!z)) := by
      simp only [pot]; rw [phi_sides st.nd z, hnz]
    have e2 : pot st' = phi (some (I.rightN nz)) + phi (st.nd (!z)) := by
      simp only [pot]; rw [phi_sides st'.nd z, h, upd_same, upd_not]
    have := phi_right_lt hsp nz hint
    omega
  | keep xi nx hnx h hcase =>
    have e1 : pot st = phi (some nx) + phi (st.nd (!xi)) := by
      simp only [pot]; rw [phi_sides st.nd xi, hnx]
    have e2 : pot st' = phi (some (I.rightN nx)) + phi none := by
      simp only [pot]; rw [phi_sides st'.nd xi, h, upd_same, upd_not, upd_same]
    rcases hcase with hint | ⟨nz, hnz⟩
    · have := phi_right_lt hsp nx hint
      simp only [phi] at e1 e2 this
      omega
    · have := phi_right_le hsp nx
      rw [hnz] at e1
      simp only [phi] at e1 e2 this
      omega

end halving

theorem run_succ_of_some {R : Nat} : ∀ fuel st res, I.run R fuel st = some res → I.run R (fuel + 1) st = some res
  | 0, _, _, h => by simp [run] at h
  | fuel + 1, st, res, h => by
    simp only [run] at h ⊢
    cases hstep : I.step R st with
    | done s j c => rw [hstep] at h; exact h
    | next st' => rw [hstep] at h; exact run_succ_of_some fuel st' res h

theorem run_mono {R : Nat} (fuel m : Nat) (st : St) (res : Bool × Nat × Nat)
    (h : I.run R fuel st = some res) : I.run R (fuel + m) st = some res := by
  induction m with
  | zero => exact h
  | succ m ih => exact I.run_succ_of_some (fuel + m) st res ih

theorem run_terminates {R r : Nat} (hsp : ∀ lo hi, I.sp lo hi = (lo + hi) / 2)
    (hW1 : R ≤ I.F r) (hW2 : I.F (r + 1) < R) :
    ∀ fuel st, I.Inv r st → pot st < fuel → ∃ res, I.run R fuel st = some res := by
  intro fuel
  induction fuel with
  | zero => intro st _ h; omega
  | succ k ih =>
    intro st hinv hp
    simp only [run]
    cases hstep : I.step R st with
    | done s j c => exact ⟨(s, j, c), rfl⟩
    | next st' =>
      obtain ⟨hinv', hshape⟩ := step_next hinv hW1 hW2 hstep
      have := shape_pot hsp (fun s p hp => (hinv.valid s p hp).1) hshape
      exact ih st' hinv' (by omega)

theorem init_pot (k : Nat) (hk : ∀ s, I.n s ≤ 2 ^ k) : pot I.init ≤ 2 * k + 2 := by
  have h0 := ht_le k (I.n false) (hk false)
  have h1 := ht_le k (I.n true) (hk true)
  simp only [pot, init]
  by_cases a : 0 < I.n false <;> by_cases b : 0 < I.n true <;> simp [a, b, phi] <;> omega

/-- **Lemma `lem:onedescent`, step bound.**  With balanced trees (split `(lo + hi) / 2`) over at most
`2^k` positions each, the descent stops within `2k + 3` calls of `step` (at most `2k + 2` moves and the
final stop), with the same result as the unbounded run of `descent_correct`. -/
theorem descent_steps (hsp : ∀ lo hi, I.sp lo hi = (lo + hi) / 2) (k : Nat) (hk : ∀ s, I.n s ≤ 2 ^ k)
    {R : Nat} (hR : 0 < R) (hRt : R ≤ I.F 0) :
    ∃ s j c, I.run R (2 * k + 3) I.init = some (s, j, c) ∧
      j < I.n s ∧ 0 < I.w s j ∧ R ≤ I.F (I.rk s j) ∧ I.F (I.rk s j + 1) < R ∧
      c = totc I.n (fun t i => decide (I.rk s j < I.rk t i)) I.w := by
  obtain ⟨s, j, c, hrun, hspec⟩ := I.descent_correct hR hRt
  obtain ⟨r, hW1, hW2⟩ := I.exists_cut hR hRt
  obtain ⟨s0, j0, hj0, hrk0, _⟩ := I.cut_pos hW1 hW2
  obtain ⟨res, hres⟩ := I.run_terminates hsp hW1 hW2 (2 * k + 3) I.init
    (I.init_inv ⟨s0, j0, hj0, hrk0⟩) (by have := I.init_pot k hk; omega)
  -- both runs are prefixes of the same deterministic run
  have h1 := I.run_mono (2 * k + 3) (I.n false + I.n true + 1) I.init res hres
  have h2 := I.run_mono (I.n false + I.n true + 1) (2 * k + 3) I.init (s, j, c) hrun
  rw [Nat.add_comm (I.n false + I.n true + 1) (2 * k + 3)] at h2
  rw [h1] at h2
  cases h2
  exact ⟨s, j, c, hres, hspec⟩

end Inst

end CutoffDescent
