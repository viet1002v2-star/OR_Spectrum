import CutoffDescent.Descent

/-!
# The running instance (paper `ex:run6`): Target A at `t = 7`

All values are scaled by 10 so that they are integers.  Tree `false` holds the widths in the order
(d, index): days 3, 1, 2, 4, 5, 6 with `d = 8, 10, 10, 15, 15, 15`; tree `true` holds the upper
endpoints in the order (u, index): days 3, 2, 4, 1, 5, 6.  At `t = 7` only days 1, 5, 6 are active (in
the first tree, weights 10, 15, 15) and `R(7) = 3.5`, i.e. `35`.  The global order (value, tree, index)
gives the ranks below.  The descent stops at the position of day 1 (tree `false`, index 1) with
`c = 2`, hence `k(7) = 3`, as in the paper.
-/
namespace CutoffDescent

def exRk (s : Bool) (j : Nat) : Nat :=
  if s then [0, 1, 2, 6, 10, 11].getD j 0 else [3, 4, 5, 7, 8, 9].getD j 0

def exW (s : Bool) (j : Nat) : Nat :=
  if s then 0 else [0, 10, 0, 0, 15, 15].getD j 0

def exInst : Inst where
  n := fun _ => 6
  rk := exRk
  w := exW
  sp := fun lo hi => (lo + hi) / 2
  sp_gt := by intro lo hi h; omega
  sp_lt := by intro lo hi h; omega
  rk_mono := by
    intro s i j hij hj
    have key : ∀ j, j < 6 → ∀ i, i < j → exRk s i < exRk s j := by cases s <;> decide
    exact key j hj i hij
  rk_disj := by
    intro i j hi hj
    have key : ∀ i, i < 6 → ∀ j, j < 6 → exRk false i ≠ exRk true j := by decide
    exact key i hi j hj

/-- the descent on the running instance returns day 1 (tree `false`, index 1) and `c = 2` -/
theorem ex_run6 : exInst.run 35 13 exInst.init = some (false, 1, 2) := by decide

end CutoffDescent
