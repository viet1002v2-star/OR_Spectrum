/-
Machine-checked core of Lemma `lem:onedescent` (cutoff by simultaneous descent) of
"Certifying Empirical CVaR under Interval Uncertainty with the Fewest Exact Queries", Section 6.2.

Abstract model (core Lean 4 only, no Mathlib).
* A position is a pair `(s, j)`: the tree `s : Bool` (`false` = the tree over the widths `d_i`,
  `true` = the tree over the upper endpoints `u_i`) and an array index `j < n s`.
* `rk s j` is the rank of `(s, j)` in the global order of the paper, "(value, tree, index)".  The only
  properties the descent uses are: ranks strictly increase with `j` inside each tree, and ranks of the
  two trees are distinct.  Ties between values are therefore covered: the paper breaks them by
  (tree, index), which is exactly what a strictly increasing, globally injective rank encodes.
* `w s j : Nat` is the weight of the position at the current threshold (`0` for inactive entries).
* A tree is any binary tree whose leaves are the array positions from left to right, given by a split
  rule common to the two trees: an internal node `[lo, hi)` (with `lo + 2 ≤ hi`) has children
  `[lo, sp lo hi)` and `[sp lo hi, hi)` for an arbitrary split function with `lo < sp lo hi < hi`.
  Leaves may sit at different depths, a tree may be empty, and the two trees may have different sizes.
  (The balanced split `(lo + hi) / 2` is used only for the step bound in `Steps.lean`.)
-/
namespace CutoffDescent

/-! ## 1. Filtered sums and counts over `j < n` -/

/-- `sumIf p w n = Σ_{j < n, p j} w j`. -/
def sumIf (p : Nat → Bool) (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumIf p w k + (if p k then w k else 0)

/-- `cntIf p w n = #{j < n : p j ∧ 0 < w j}` (positive-weight positions only). -/
def cntIf (p : Nat → Bool) (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cntIf p w k + (if p k && decide (0 < w k) then 1 else 0)

theorem sumIf_congr {p q : Nat → Bool} {w : Nat → Nat} :
    ∀ n, (∀ j, j < n → p j = q j) → sumIf p w n = sumIf q w n
  | 0, _ => rfl
  | k + 1, h => by
    simp only [sumIf]
    rw [sumIf_congr k (fun j hj => h j (by omega)), h k (by omega)]

theorem cntIf_congr {p q : Nat → Bool} {w : Nat → Nat} :
    ∀ n, (∀ j, j < n → p j = q j) → cntIf p w n = cntIf q w n
  | 0, _ => rfl
  | k + 1, h => by
    simp only [cntIf]
    rw [cntIf_congr k (fun j hj => h j (by omega)), h k (by omega)]

theorem sumIf_mono {p q : Nat → Bool} {w : Nat → Nat} :
    ∀ n, (∀ j, j < n → p j = true → q j = true) → sumIf p w n ≤ sumIf q w n
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    have ih := sumIf_mono (w := w) k (fun j hj => h j (by omega))
    have hk := h k (by omega)
    simp only [sumIf]
    by_cases hp : p k = true
    · simp [hp, hk hp] <;> omega
    · by_cases hq : q k = true <;> simp [hp, hq] <;> omega

theorem cntIf_mono {p q : Nat → Bool} {w : Nat → Nat} :
    ∀ n, (∀ j, j < n → p j = true → q j = true) → cntIf p w n ≤ cntIf q w n
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    have ih := cntIf_mono (w := w) k (fun j hj => h j (by omega))
    have hk := h k (by omega)
    simp only [cntIf]
    by_cases hp : p k = true
    · simp [hp, hk hp] <;> omega
    · by_cases hq : q k = true <;> simp [hp, hq] <;> omega

theorem sumIf_or {p q : Nat → Bool} {w : Nat → Nat} :
    ∀ n, (∀ j, j < n → ¬ (p j = true ∧ q j = true)) →
      sumIf (fun j => p j || q j) w n = sumIf p w n + sumIf q w n
  | 0, _ => rfl
  | k + 1, h => by
    have ih := sumIf_or (w := w) k (fun j hj => h j (by omega))
    have hk := h k (by omega)
    simp only [sumIf]
    rw [ih]
    clear h ih
    by_cases hp : p k = true <;> by_cases hq : q k = true <;> simp_all <;> omega

theorem cntIf_or {p q : Nat → Bool} {w : Nat → Nat} :
    ∀ n, (∀ j, j < n → ¬ (p j = true ∧ q j = true)) →
      cntIf (fun j => p j || q j) w n = cntIf p w n + cntIf q w n
  | 0, _ => rfl
  | k + 1, h => by
    have ih := cntIf_or (w := w) k (fun j hj => h j (by omega))
    have hk := h k (by omega)
    simp only [cntIf]
    rw [ih]
    clear h ih
    by_cases hp : p k = true <;> by_cases hq : q k = true <;> simp_all <;> omega

theorem sumIf_or_le {p q : Nat → Bool} {w : Nat → Nat} :
    ∀ n, sumIf (fun j => p j || q j) w n ≤ sumIf p w n + sumIf q w n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := sumIf_or_le (p := p) (q := q) (w := w) k
    simp only [sumIf]
    by_cases hp : p k = true <;> by_cases hq : q k = true <;> simp [hp, hq] <;> omega

theorem sumIf_false {p : Nat → Bool} {w : Nat → Nat} :
    ∀ n, (∀ j, j < n → p j = false) → sumIf p w n = 0
  | 0, _ => rfl
  | k + 1, h => by
    have e := sumIf_false (w := w) k (fun j hj => h j (by omega))
    have hk := h k (by omega)
    simp [sumIf, e, hk]

theorem cntIf_false {p : Nat → Bool} {w : Nat → Nat} :
    ∀ n, (∀ j, j < n → p j = false) → cntIf p w n = 0
  | 0, _ => rfl
  | k + 1, h => by
    have e := cntIf_false (w := w) k (fun j hj => h j (by omega))
    have hk := h k (by omega)
    simp [cntIf, e, hk]

theorem le_sumIf {p : Nat → Bool} {w : Nat → Nat} :
    ∀ n j, j < n → p j = true → w j ≤ sumIf p w n
  | 0, j, h, _ => absurd h (Nat.not_lt_zero j)
  | k + 1, j, h, hp => by
    simp only [sumIf]
    by_cases hjk : j = k
    · subst hjk
      simp [hp]
    · have := le_sumIf (w := w) k j (by omega) hp
      omega

theorem sumIf_pos {p : Nat → Bool} {w : Nat → Nat} :
    ∀ n, 0 < sumIf p w n → ∃ j, j < n ∧ p j = true ∧ 0 < w j
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | k + 1, h => by
    simp only [sumIf] at h
    by_cases hk : p k = true ∧ 0 < w k
    · exact ⟨k, by omega, hk.1, hk.2⟩
    · have h' : 0 < sumIf p w k := by
        by_cases hp : p k = true
        · have h0 : ¬ 0 < w k := fun hw => hk ⟨hp, hw⟩
          have : w k = 0 := by omega
          simp [hp, this] at h
          omega
        · simp [hp] at h
          omega
      obtain ⟨j, hj, hpj, hwj⟩ := sumIf_pos (w := w) k h'
      exact ⟨j, by omega, hpj, hwj⟩

/-- Every summand is at most `v`: the sum is at most `v` times the number of positive summands. -/
theorem sumIf_le_cnt_mul {p : Nat → Bool} {w : Nat → Nat} {v : Nat} :
    ∀ n, (∀ j, j < n → p j = true → w j ≤ v) → sumIf p w n ≤ cntIf p w n * v
  | 0, _ => by simp [sumIf, cntIf]
  | k + 1, h => by
    have ih := sumIf_le_cnt_mul (w := w) (v := v) k (fun j hj => h j (by omega))
    have hk := h k (by omega)
    simp only [sumIf, cntIf]
    by_cases hp : p k = true
    · by_cases hw : 0 < w k
      · have := hk hp
        simp [hp, hw, Nat.add_mul] <;> omega
      · have : w k = 0 := by omega
        simp [hp, this] <;> omega
    · simp [hp] <;> omega

/-- Every positive summand is at least `v`: the sum is at least `v` times the number of positive
summands. -/
theorem cnt_mul_le_sumIf {p : Nat → Bool} {w : Nat → Nat} {v : Nat} :
    ∀ n, (∀ j, j < n → p j = true → 0 < w j → v ≤ w j) → cntIf p w n * v ≤ sumIf p w n
  | 0, _ => by simp [sumIf, cntIf]
  | k + 1, h => by
    have ih := cnt_mul_le_sumIf (w := w) (v := v) k (fun j hj => h j (by omega))
    have hk := h k (by omega)
    simp only [sumIf, cntIf]
    by_cases hp : p k = true
    · by_cases hw : 0 < w k
      · have := hk hp hw
        simp [hp, hw, Nat.add_mul] <;> omega
      · have : w k = 0 := by omega
        simp [hp, this] <;> omega
    · simp [hp] <;> omega

/-! ## 2. Totals over the positions of both trees -/

/-- `tot n P w = Σ_{s, j < n s, P s j} w s j`. -/
def tot (n : Bool → Nat) (P : Bool → Nat → Bool) (w : Bool → Nat → Nat) : Nat :=
  sumIf (P false) (w false) (n false) + sumIf (P true) (w true) (n true)

/-- `totc n P w = #{(s, j) : j < n s, P s j, 0 < w s j}`. -/
def totc (n : Bool → Nat) (P : Bool → Nat → Bool) (w : Bool → Nat → Nat) : Nat :=
  cntIf (P false) (w false) (n false) + cntIf (P true) (w true) (n true)

section tot
variable {n : Bool → Nat} {w : Bool → Nat → Nat}

theorem tot_congr {P Q : Bool → Nat → Bool} (h : ∀ s j, j < n s → P s j = Q s j) :
    tot n P w = tot n Q w := by
  unfold tot
  rw [sumIf_congr _ (fun j hj => h false j hj), sumIf_congr _ (fun j hj => h true j hj)]

theorem totc_congr {P Q : Bool → Nat → Bool} (h : ∀ s j, j < n s → P s j = Q s j) :
    totc n P w = totc n Q w := by
  unfold totc
  rw [cntIf_congr _ (fun j hj => h false j hj), cntIf_congr _ (fun j hj => h true j hj)]

theorem tot_mono {P Q : Bool → Nat → Bool} (h : ∀ s j, j < n s → P s j = true → Q s j = true) :
    tot n P w ≤ tot n Q w := by
  unfold tot
  have h1 := sumIf_mono (w := w false) _ (fun j hj => h false j hj)
  have h2 := sumIf_mono (w := w true) _ (fun j hj => h true j hj)
  omega

theorem totc_mono {P Q : Bool → Nat → Bool} (h : ∀ s j, j < n s → P s j = true → Q s j = true) :
    totc n P w ≤ totc n Q w := by
  unfold totc
  have h1 := cntIf_mono (w := w false) _ (fun j hj => h false j hj)
  have h2 := cntIf_mono (w := w true) _ (fun j hj => h true j hj)
  omega

theorem tot_or {P Q : Bool → Nat → Bool} (h : ∀ s j, j < n s → ¬ (P s j = true ∧ Q s j = true)) :
    tot n (fun s j => P s j || Q s j) w = tot n P w + tot n Q w := by
  unfold tot
  rw [sumIf_or (p := P false) (q := Q false) _ (fun j hj => h false j hj),
    sumIf_or (p := P true) (q := Q true) _ (fun j hj => h true j hj)]
  omega

theorem totc_or {P Q : Bool → Nat → Bool} (h : ∀ s j, j < n s → ¬ (P s j = true ∧ Q s j = true)) :
    totc n (fun s j => P s j || Q s j) w = totc n P w + totc n Q w := by
  unfold totc
  rw [cntIf_or (p := P false) (q := Q false) _ (fun j hj => h false j hj),
    cntIf_or (p := P true) (q := Q true) _ (fun j hj => h true j hj)]
  omega

theorem tot_or_le {P Q : Bool → Nat → Bool} :
    tot n (fun s j => P s j || Q s j) w ≤ tot n P w + tot n Q w := by
  unfold tot
  dsimp only
  have h1 := sumIf_or_le (p := P false) (q := Q false) (w := w false) (n false)
  have h2 := sumIf_or_le (p := P true) (q := Q true) (w := w true) (n true)
  omega

theorem tot_false {P : Bool → Nat → Bool} (h : ∀ s j, j < n s → P s j = false) : tot n P w = 0 := by
  unfold tot
  rw [sumIf_false _ (fun j hj => h false j hj), sumIf_false _ (fun j hj => h true j hj)]

theorem totc_false {P : Bool → Nat → Bool} (h : ∀ s j, j < n s → P s j = false) :
    totc n P w = 0 := by
  unfold totc
  rw [cntIf_false _ (fun j hj => h false j hj), cntIf_false _ (fun j hj => h true j hj)]

theorem tot_pos {P : Bool → Nat → Bool} (h : 0 < tot n P w) :
    ∃ s j, j < n s ∧ P s j = true ∧ 0 < w s j := by
  unfold tot at h
  by_cases h1 : 0 < sumIf (P false) (w false) (n false)
  · obtain ⟨j, hj, hp, hw⟩ := sumIf_pos _ h1
    exact ⟨false, j, hj, hp, hw⟩
  · have h2 : 0 < sumIf (P true) (w true) (n true) := by omega
    obtain ⟨j, hj, hp, hw⟩ := sumIf_pos _ h2
    exact ⟨true, j, hj, hp, hw⟩

theorem le_tot {P : Bool → Nat → Bool} {s : Bool} {j : Nat} (hj : j < n s) (hp : P s j = true) :
    w s j ≤ tot n P w := by
  unfold tot
  cases s
  · have := le_sumIf (p := P false) (w := w false) _ j hj hp
    omega
  · have := le_sumIf (p := P true) (w := w true) _ j hj hp
    omega

theorem tot_le_totc_mul {P : Bool → Nat → Bool} {v : Nat}
    (h : ∀ s j, j < n s → P s j = true → w s j ≤ v) : tot n P w ≤ totc n P w * v := by
  unfold tot totc
  have h1 := sumIf_le_cnt_mul (p := P false) (w := w false) _ (fun j hj => h false j hj)
  have h2 := sumIf_le_cnt_mul (p := P true) (w := w true) _ (fun j hj => h true j hj)
  rw [Nat.add_mul]
  omega

theorem totc_mul_le_tot {P : Bool → Nat → Bool} {v : Nat}
    (h : ∀ s j, j < n s → P s j = true → 0 < w s j → v ≤ w s j) : totc n P w * v ≤ tot n P w := by
  unfold tot totc
  have h1 := cnt_mul_le_sumIf (p := P false) (w := w false) _ (fun j hj => h false j hj)
  have h2 := cnt_mul_le_sumIf (p := P true) (w := w true) _ (fun j hj => h true j hj)
  rw [Nat.add_mul]
  omega

end tot

end CutoffDescent
