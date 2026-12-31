# Lean 4 check of `lem:onedescent` (cutoff by simultaneous descent)

The Lean project formalizes the core of Lemma A.3 in Appendix A. It uses core Lean 4 with the version pinned in `lean-toolchain`. Run the following from this directory.

```bash
bash check.sh
```

| file | contents |
|---|---|
| `CutoffDescent/Basic.lean` | filtered sums and counts over `j < n`, totals over both trees |
| `CutoffDescent/Descent.lean` | the model, `F`, the cutoff rank, `step`/`run`, the invariant, `rule1`–`rule4`, `step_next`, **`descent_correct`** |
| `CutoffDescent/KofT.lean` | **`descent_k`** (`k(t) = c + 1`) |
| `CutoffDescent/Steps.lean` | **`descent_steps`** (balanced trees: at most `2k + 3` steps) |
| `CutoffDescent/Example.lean` | six-item example, checked by `decide`: the descent returns day 1 with `c = 2`, so `k(7) = 3` |
| `Check.lean` | `#print axioms` for the three main theorems |

The expected output of `Check.lean` is that each theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorryAx` and no added axiom.

The archived build and kernel replay log is in `../data/table2/lean_check.log`. Names such as `ex:run6` in the source refer to the six-item example used during development. This example is self-contained in `Example.lean`.

## Model

| paper | Lean (`CutoffDescent/Descent.lean`) |
|---|---|
| the two count/sum trees over 𝒟 (widths) and 𝒰 (upper endpoints) | `Inst`: sides `s : Bool`, sizes `n s`, positions `(s, j)` with `j < n s` |
| order of positions by (value, tree, index) | `rk s j : Nat`, strictly increasing in `j` inside a tree (`rk_mono`), distinct across trees (`rk_disj`). Ties between values are broken by (tree, index), so a total order is exactly what the descent sees. |
| weight `d_i` / `u_i − t` if active, `0` if inactive | `w s j : Nat` |
| balanced binary tree over the array | any binary tree given by a split rule common to the two trees: node `[lo, hi)`, children `[lo, sp lo hi)` and `[sp lo hi, hi)`, for an arbitrary split with `lo < sp lo hi < hi`. Leaves may be at different depths, trees may be empty, sizes may differ. The paper builds both trees over the same K positions, and the C++ code uses one power-of-two `base` for both, so one shared split rule is no restriction. |
| `Ψ_t(p)` | `F (rk p)`: total weight of the positions of rank ≥ `rk p` |
| `p*`: largest position with `Ψ_t(p*) ≥ R` | the position of rank `ρ` with `R ≤ F ρ` (W1) and `F (ρ + 1) < R` (W2) |
| the four update rules (ζ internal: γ₁ < R / γ₁ ≥ R; ζ a leaf or empty: γ₂ ≥ R / γ₂ < R) | `step`, `run` |

## Theorems

**`Inst.descent_correct`** (`Descent.lean`). Hypotheses: any instance as above, and `0 < R ≤` total weight. Conclusion: the descent stops at a position `(s, j)` such that:
- it has positive weight;
- `R ≤ F (rk s j)` and `F (rk s j + 1) < R`, so it is `p*`;
- it returns `c`, the number of positive-weight positions above `p*`.

It needs at most `n false + n true + 1` calls of `step`. The proof is the invariant of the paper: every position outside the current subtrees is accumulated exactly when its rank exceeds `rk p*`, and `p*` stays in a current subtree. Each rule is a separate lemma (`rule1` … `rule4`), argued from (W1) or (W2) exactly as in the paper.

**`Inst.descent_k`** (`KofT.lean`). This is the first sentence of the lemma, at position level. It adds the hypothesis `hmono`: positive weights are nondecreasing in rank. In the paper this follows from "active weight = value" and the order by value, a bridge that is not formalized (see below). Under `hmono`:
- the `c + 1` positive-weight positions at or above `p*` reach `R`;
- every set of positions with at most `c` positive-weight members stays below `R`.

So `k(t) = c + 1`. The proof is an exchange argument with the pivot value `w p*`.

**`Inst.descent_steps`** (`Steps.lean`). With the balanced split `(lo + hi) / 2` and at most `2^k` positions per tree, the descent stops within `2k + 3` calls of `step`, with the same result. The potential `Σ (⌈log₂ len⌉ + 1)` over the two current nodes drops by at least one per step.

## Not covered (stated plainly)

- **Weights are natural numbers.** This matches every experiment, since all data are integers. For rational data, multiply all weights and `R` by a common denominator: every decision of the descent is a comparison of sums with `R`, so its behaviour is unchanged. Real data reduce to rational data by the usual argument that a nonempty system of rational linear equalities and strict inequalities has a rational solution. Neither reduction is formalized.
- **Items versus positions, and the hypotheses of the model.** That the positive position weights form `Λ_t` is the modelling step in the paragraph before the lemma: an item has at most one active position, since A_t and X_t are disjoint, and inactive positions weigh 0. So is the step from Lean's `c` (positive-weight positions) to the paper's accumulated count of active entries. Two facts are needed for this and are not formalized. First, the sorted arrays and the order (value, tree, index) satisfy `rk_mono` and `rk_disj`. Second, `hmono` holds: active weights equal values, and `u_i − t > 0` for active entries of the second tree (`lem:onesweep`). The C++ power-of-two padded trees are an `Inst`: padding positions get key +∞ and weight 0 and sit after all real positions. This identification lies outside the formal model.
- **Cost model.** Only the number of iterations is proved. That one iteration costs O(1) (stored counts and sums, the key of the first position of a right part) is a RAM-model statement and is not formalized.
- **The rest of `prop:onelevel`.** `lem:onethreshold` (threshold reduction) and `lem:onesweep` (event order at `t = ℓ_i = u_j`) are not formalized. They are proved in Appendix A and tested end to end by `exhaustive_small`: 3,654,620 cross-checks against an all-subsets table, N ≤ 7.
- **The C++ code** (`one_tail_exact_descent`) is not verified by Lean. It is checked against the O(N log² N) variant at every threshold (gate G11) and by the exhaustive run.
