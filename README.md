# GoldbachObservations

Lean 4 / Mathlib proofs of the exact rules found by observing J.S.'s two Goldbach spreadsheets:
**Goldbach.ods** (the Fermat lattice: cell `(a, b)` holds `a² − b² = (a − b)(a + b)`) and
**GoldbachCombo.ods** (the combination triangle: row `d`, column `i` holds `p_i + p_(i+d)`).
The results come from the v19 pilot and the v19.1 triangle run (26 Dec 2026).

Author: Farland, Joseph S. (ORCID 0009-0007-6809-804X).

No sieve method and no model of the primes is used anywhere. Every theorem is checked by the
Lean kernel with only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`.

## Build

Toolchain `leanprover/lean4:v4.38.0-rc2`, Mathlib `e7d43ba`.

```
lake exe cache get
lake build
```

## Contents

### `GoldbachObservations/Pilot.lean` (namespace `V19`, from the pilot)
Farey link identity and determinant, two odd primes sum to twice their midpoint, diamond rule,
parity of a pp cell, mod-3 rule, `24 ∣ p² − 1` and `24 ∣ q² − p²`, smallest dilation case (`30 ∣ ab`).

### `GoldbachObservations/TriangleBasic.lean` (namespace `V19b`, from the v19.1 run)
For any strictly increasing sequence: interlacing `T(d,i) < T(d+1,i) < T(d,i+1)`, the 2×2 identity,
the slot step, and the 3×3 block determinant.

### `GoldbachObservations/Lattice.lean` (Fermat lattice, easy tier)
| Finding | Lean |
|---|---|
| Lattice order is the cone order `|p' − p| ≤ q' − q` | `cone_order` |
| A chain meets each column once; an antichain meets each row once | `coneLE_same_column`, `coneLE_same_row`, `chain_card_le_columns`, `antichain_card_le_rows` |
| The pp set is a shifted Young diagram (rows are intervals, columns are initial segments, row lengths strictly decrease) | `row_interval`, `column_initial`, `row_card_strict` |
| pp cells have coprime coordinates | `pp_coprime` |
| Farey forest: at most one linked cell in a lower column, never two in one column | `farey_unique_parent`, `farey_not_same_column` |
| Value classes of `a² − b²` mod 72 / 36 / 24 / 12 by `a mod 6` | `value_class` |
| Dilation theorem, full form, and its exact exception set `a − b ≤ 2m + 1` | `dilation_full`, `dilation_primes_large`, `dilation_exception` |
| Mod-3 rigidity, and the proved half of OEIS A343974 | `mod_three_rigidity`, `a343974_half` |
| Slide graph: crossing lemma and chord lemma | `crossing`, `chord` |

### `GoldbachObservations/Triangle.lean` (combination triangle, easy tier)
| Finding | Lean |
|---|---|
| Slot path step law `s_{d+1} ∈ {s_d, s_d − 1}` | `slot_step_law` |
| Row law: a hit in row `d+1` comes right after a down step, and is followed by a flat step | `row_law`, `row_law_above`, `flat_no_hit` |
| Hit law: after a down step at level `k`, `N` is hit iff `N − p_k` is a term | `hit_law` |
| Leaper rule: equal entries `(d,i)`, `(d',i')` with `i < i'` have `d − d' ≥ (i' − i) + 1` | `leaper`, `leaper_vector` |
| Reflection lemma for holes at a stage | `reflection` |
| A hole-free stage with top prime `P > 13` forces `P − 8, P − 6, P − 2, P` prime | `holefree_quadruplet` |

Most of these hold for **any** strictly increasing sequence in place of the primes. That is itself a
finding: these rules carry no information about which numbers are prime, so none of them can force a
Goldbach pair on its own.

## Not yet formalized
- Harder tier: Legendre colour identities, the odd-cycle criterion for determining cell sets,
  the slide-graph connectivity criterion, permanent vanishing for large `n`, Greene–Kleitman shape
  for unions of `k` chains, the addable-cell description of the triangle's Young diagram.
- Exception lists (for example the 92 square-difference columns, last 3300) are finite computations
  up to a stated bound; they are not claims about all `N`.
