import CutoffDescent.Descent

/-!
# From the cutoff position to `k(t)` (Lemma `lem:onedescent`, first sentence)

On active positions the weight equals the value, and positions are ordered by value; so on
positive-weight positions the weight is nondecreasing in the rank (`hmono`).  Under this hypothesis the
descent's count `c` gives `k(t) = c + 1`:
* the `c + 1` positive-weight positions of rank at least `rk p*` reach `R`, and
* no set of positions with at most `c` positive-weight members reaches `R`.
Positions of weight zero never matter, so this is the minimum number of leverages whose sum reaches
`R(t)`, i.e. `k(t)` of the paper.
-/
namespace CutoffDescent

theorem cntIf_pos {p : Nat → Bool} {w : Nat → Nat} :
    ∀ n j, j < n → p j = true → 0 < w j → 1 ≤ cntIf p w n
  | 0, j, h, _, _ => absurd h (Nat.not_lt_zero j)
  | k + 1, j, h, hp, hw => by
    simp only [cntIf]
    by_cases hjk : j = k
    · subst hjk
      simp [hp, hw]
    · have := cntIf_pos k j (by omega) hp hw
      omega

theorem cntIf_le_one {p : Nat → Bool} {w : Nat → Nat} :
    ∀ n, (∀ i j, i < n → j < n → p i = true → p j = true → i = j) → cntIf p w n ≤ 1
  | 0, _ => by simp [cntIf]
  | k + 1, h => by
    simp only [cntIf]
    cases hk : p k
    · have := cntIf_le_one (w := w) k (fun i j hi hj => h i j (by omega) (by omega))
      simp
      omega
    · have h0 : cntIf p w k = 0 := cntIf_false k (fun i hi => by
        cases hpi : p i
        · rfl
        · have := h i k (by omega) (by omega) hpi hk
          omega)
      rw [h0]
      cases (decide (0 < w k)) <;> simp

namespace Inst
variable (I : Inst)

/-- the positions of rank above `ρ` -/
def above (ρ : Nat) : Bool → Nat → Bool := fun t i => decide (ρ < I.rk t i)

theorem totc_split (r : Nat) :
    totc I.n (fun s j => decide (r ≤ I.rk s j)) I.w =
      totc I.n (fun s j => decide (r < I.rk s j)) I.w +
      totc I.n (fun s j => decide (I.rk s j = r)) I.w := by
  rw [← totc_or]
  · apply totc_congr
    intro s j _
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · intro s j _ hh
    simp only [decide_eq_true_eq] at hh
    omega

/-- exactly one position, `p* = (s, j)`, has rank `rk s j`, and it has positive weight -/
theorem totc_rank_eq_one {s : Bool} {j : Nat} (hj : j < I.n s) (hw : 0 < I.w s j) :
    totc I.n (fun t i => decide (I.rk t i = I.rk s j)) I.w = 1 := by
  have huniq : ∀ t i, i < I.n t → I.rk t i = I.rk s j → t = s ∧ i = j :=
    fun t i hi h => I.rk_inj hi hj h
  unfold totc
  dsimp only
  cases s
  · have h1 : 1 ≤ cntIf (fun i => decide (I.rk false i = I.rk false j)) (I.w false) (I.n false) :=
      cntIf_pos _ j hj (by simp) hw
    have h2 : cntIf (fun i => decide (I.rk false i = I.rk false j)) (I.w false) (I.n false) ≤ 1 :=
      cntIf_le_one _ (fun a b ha hb hpa hpb => by
        simp only [decide_eq_true_eq] at hpa hpb
        have := (huniq false a ha hpa).2
        have := (huniq false b hb hpb).2
        omega)
    have h3 : cntIf (fun i => decide (I.rk true i = I.rk false j)) (I.w true) (I.n true) = 0 :=
      cntIf_false _ (fun i hi => by
        simp only [decide_eq_false_iff_not]
        intro h
        exact Bool.noConfusion (huniq true i hi h).1)
    omega
  · have h1 : 1 ≤ cntIf (fun i => decide (I.rk true i = I.rk true j)) (I.w true) (I.n true) :=
      cntIf_pos _ j hj (by simp) hw
    have h2 : cntIf (fun i => decide (I.rk true i = I.rk true j)) (I.w true) (I.n true) ≤ 1 :=
      cntIf_le_one _ (fun a b ha hb hpa hpb => by
        simp only [decide_eq_true_eq] at hpa hpb
        have := (huniq true a ha hpa).2
        have := (huniq true b hb hpb).2
        omega)
    have h3 : cntIf (fun i => decide (I.rk false i = I.rk true j)) (I.w false) (I.n false) = 0 :=
      cntIf_false _ (fun i hi => by
        simp only [decide_eq_false_iff_not]
        intro h
        exact Bool.noConfusion (huniq false i hi h).1)
    omega

/-- **Lemma `lem:onedescent`, `k(t) = c + 1`.**  If positive weights are nondecreasing in the rank
(weight = value on active positions, positions ordered by value), then the descent's count `c`
satisfies: the `c + 1` positive-weight positions of rank at least `rk p*` reach `R`, and every set
of positions with at most `c` positive-weight members stays below `R`. -/
theorem descent_k {R : Nat} (hR : 0 < R) (hRt : R ≤ I.F 0)
    (hmono : ∀ s i t j, i < I.n s → j < I.n t → I.rk s i < I.rk t j →
      0 < I.w s i → 0 < I.w t j → I.w s i ≤ I.w t j) :
    ∃ s j c, I.run R (I.n false + I.n true + 1) I.init = some (s, j, c) ∧
      totc I.n (fun t i => decide (I.rk s j ≤ I.rk t i)) I.w = c + 1 ∧
      R ≤ tot I.n (fun t i => decide (I.rk s j ≤ I.rk t i)) I.w ∧
      ∀ Q : Bool → Nat → Bool, totc I.n Q I.w ≤ c → tot I.n Q I.w < R := by
  obtain ⟨s, j, c, hrun, hj, hw, hW1, hW2, hc⟩ := I.descent_correct hR hRt
  refine ⟨s, j, c, hrun, ?_, hW1, ?_⟩
  · rw [I.totc_split, ← hc, I.totc_rank_eq_one hj hw]
  · intro Q hQ
    -- the positions above `p*`
    have hA : tot I.n (I.above (I.rk s j)) I.w < R := by
      have : tot I.n (I.above (I.rk s j)) I.w = I.F (I.rk s j + 1) := by
        unfold F
        apply tot_congr
        intro t i _
        rw [Bool.eq_iff_iff]
        simp only [above, decide_eq_true_eq]
        omega
      omega
    -- split `Q` and `A` along each other
    have eQ : tot I.n Q I.w = tot I.n (fun t i => Q t i && I.above (I.rk s j) t i) I.w + tot I.n (fun t i => Q t i && !I.above (I.rk s j) t i) I.w := by
      rw [← tot_or]
      · apply tot_congr; intro t i _; cases Q t i <;> cases I.above (I.rk s j) t i <;> rfl
      · intro t i _ hh; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
        exact Bool.noConfusion (hh.1.2.symm.trans hh.2.2)
    have eQc : totc I.n Q I.w = totc I.n (fun t i => Q t i && I.above (I.rk s j) t i) I.w + totc I.n (fun t i => Q t i && !I.above (I.rk s j) t i) I.w := by
      rw [← totc_or]
      · apply totc_congr; intro t i _; cases Q t i <;> cases I.above (I.rk s j) t i <;> rfl
      · intro t i _ hh; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
        exact Bool.noConfusion (hh.1.2.symm.trans hh.2.2)
    have eA : tot I.n (I.above (I.rk s j)) I.w = tot I.n (fun t i => Q t i && I.above (I.rk s j) t i) I.w + tot I.n (fun t i => I.above (I.rk s j) t i && !Q t i) I.w := by
      rw [← tot_or]
      · apply tot_congr; intro t i _; cases Q t i <;> cases I.above (I.rk s j) t i <;> rfl
      · intro t i _ hh; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
        exact Bool.noConfusion (hh.1.1.symm.trans hh.2.2)
    have eAc : totc I.n (I.above (I.rk s j)) I.w = totc I.n (fun t i => Q t i && I.above (I.rk s j) t i) I.w + totc I.n (fun t i => I.above (I.rk s j) t i && !Q t i) I.w := by
      rw [← totc_or]
      · apply totc_congr; intro t i _; cases Q t i <;> cases I.above (I.rk s j) t i <;> rfl
      · intro t i _ hh; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
        exact Bool.noConfusion (hh.1.1.symm.trans hh.2.2)
    have hcA : c = totc I.n (I.above (I.rk s j)) I.w := hc
    -- below `p*`, every positive weight is at most `w p*`; above it, at least `w p*`
    have hlow : tot I.n (fun t i => Q t i && !I.above (I.rk s j) t i) I.w ≤
        totc I.n (fun t i => Q t i && !I.above (I.rk s j) t i) I.w * I.w s j := by
      apply tot_le_totc_mul
      intro t i hi hh
      simp only [above, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hh
      by_cases hwt : 0 < I.w t i
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hh.2) with hlt | heq
        · exact hmono t i s j hi hj hlt hwt hw
        · obtain ⟨rfl, rfl⟩ := I.rk_inj hi hj heq
          exact Nat.le_refl _
      · omega
    have hhigh : totc I.n (fun t i => I.above (I.rk s j) t i && !Q t i) I.w * I.w s j ≤
        tot I.n (fun t i => I.above (I.rk s j) t i && !Q t i) I.w := by
      apply totc_mul_le_tot
      intro t i hi hh hwt
      simp only [above, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact hmono s j t i hj hi hh.1 hw hwt
    have hcnt : totc I.n (fun t i => Q t i && !I.above (I.rk s j) t i) I.w ≤ totc I.n (fun t i => I.above (I.rk s j) t i && !Q t i) I.w := by
      omega
    have hmul := Nat.mul_le_mul_right (I.w s j) hcnt
    omega

end Inst

end CutoffDescent
