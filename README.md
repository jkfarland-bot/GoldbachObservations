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

### `GoldbachObservations/Harder.lean` (harder tier)
| Finding | Lean |
|---|---|
| Greene–Kleitman: a union of `k` chains has at most `∑ min(k, column length)` cells; rows are chains; the top `k` rows reach this bound, so the chain shape is `μ(A)` | `union_chains_column`, `union_chains_bound`, `row_is_chain`, `rows_eq_column_mins` |
| Legendre colour table: even columns show only `++`/`--`; odd columns are mixed exactly when `p ≡ 3 mod 4`; the colour is the character of `2a`; no zero symbols; square columns `2a = s²` are all `++` | `colour_even`, `colour_odd_one`, `colour_odd_mixed`, `colour_eq_symbol_of_sum`, `colour_nonzero`, `colour_square` |
| Odd-cycle criterion: a cell set determines an entry iff its component has an odd closed walk (both directions), applied to the triangle | `determined_of_odd`, `not_determined_of_no_odd`, `determines_entry` |
| Addable cells of `λ(X)`: one per column with `2p_i ≤ X`, plus exactly one on the diagonal | `addable_iff_pos`, `addable_unique`, `addable_exists`, `addable_column`, `addable_diag_exists`, `addable_diag_unique` |
| Slide graph: a cut prime `r` with `r⁺ + v ≥ 2A + 2L` separates the window | `slide_cut` |

### `GoldbachObservations/Slide.lean` (slide graph, full criterion)
| Finding | Lean |
|---|---|
| Crossing cells are connected; unconnected cells are strictly nested; containment is kept along a path | `crossing_conn`, `nested_of_not_conn`, `contains_of_conn` |
| Theorem D, converse: two unconnected cells are separated by a cut `r` with `r⁺ + v ≥ 2A + 2L` (with `Harder.slide_cut`, the full criterion) | `cut_of_not_conn` |

### `GoldbachObservations/Permanent.lean` (permanent vanishing)
| Finding | Lean |
|---|---|
| Lemma A1: numbers prime to 3 are joined only with difference 3 or sum 3 | `edge_prime_to_three` |
| A perfect matching of the sheet graph on `1..n` forces `n − 2⌊n/3⌋ ≤ 2π(2n)` | `matching_bound` |
| With Rosser–Schoenfeld as a named hypothesis, `perm X_n = 0` for every `n ≥ 10^7` | `RosserSchoenfeld`, `no_perfect_matching_of_large` |

### `GoldbachObservations/More.lean` (further exact rules)
| Finding | Lean |
|---|---|
| Linked cells lie in columns of opposite parity | `farey_opposite_parity` |
| For linked cells with no prime equal to 3, `24 ∣ Vd` and `24 ∣ Vs` | `farey_24` |
| New sums at a stage: `p_k + p_(k−j)` is old iff a prefix of the last `j` gaps equals a disjoint suffix; `j = 1` is always new; an old `j = 2` sum forces a 3-term AP | `old_sum_iff`, `new_sum_one`, `old_sum_two_ap` |
| Product-order width: the exchange lemma behind criterion (C) | `exchange` |
| Young growth: cells of value `N` are addable corners of `λ(N − 2)` and never touch, even diagonally | `growth_addable`, `growth_isolated` |

### `GoldbachObservations/FlatRun.lean` (slot path)
| Finding | Lean |
|---|---|
| Rows at level `k` form one run: `s_d(N) = k` iff `below(N − p_k) ≤ k + d ≤ below(N − p_(k−1))` | `slot_eq_iff` |
| Flat-run law: the run has `1 + #{p_j ∈ [N − p_k, N − p_(k−1))}` rows | `flat_run` |

## Six-hour v19.2 run (26 Dec 2026)

### `GoldbachObservations/SixHour.lean` (elementary exact rules)
| Finding | Lean |
|---|---|
| Z1/B15: `2 × 2` block determinant `= (p_i + p_(i+d))(g_(i+d+1) − g_(i+d)) − g_(i+d)(g_i + g_(i+d))`, any sequence | `block2_det` |
| B15: if the gap does not grow, the block determinant is negative (increasing nonnegative sequence) | `block2_det_neg` |
| Z1 A2: `3 × 3` Schur form `det = (p_i + p_(i+d)) S_3 + R` | `block3_det` |
| Z9 R2 / Z5 L1: a pp cell with `a − b ≠ 3` has exactly one of `a, b` divisible by 3 | `pp_cell_xor_three` |
| Z3 I.4: two positive multiples of 3 never form a pp cell; both prime to 3 forces `a − b = 3` | `not_pp_of_three_dvd`, `pp_cell_both_coprime` |
| B15(4): rows have opposite parity; `B(6) = {1}`, `B(9) = {2, 4}`; `3 ∤ v`, `2v − 3` composite ⇒ all rows of `v` are multiples of 3 | `rows_parity`, `rows_six`, `rows_nine`, `rows_three_dvd` |
| Z7-B: `p > 3`, `p, p + g, p + 2g` prime ⇒ `6 ∣ g` | `six_dvd_of_prime_triple` |
| Y3: `3 ∤ pq`, `p + q ≡ 2 (mod 3)` ⇒ `p ≡ q ≡ 1` | `residue_rule` |
| Y4 T1: for `3 ∤ h` a summand shared by `N, N + h, N + 2h` is `N − 3`, and this happens iff `N − 3, h + 3, 2h + 3` are prime | `shared_summand_iff` |
| V5 / B10(4): a `k`-term progression of primes `> k` has every prime `l ≤ k` dividing the difference | `prime_dvd_common_difference` |
| Y3 L2 / K1: squares are never primitive roots mod an odd prime; cubes never mod `q ≡ 1 (mod 3)` | `sq_not_primitive_root`, `cube_not_primitive_root` |

### `GoldbachObservations/SixHourCarries.lean` (binary carries)
| Finding | Lean |
|---|---|
| Kummer: `carries2 p q` (2-adic valuation of `(p+q).choose p`) counts the binary carries | `carries2_eq_card` |
| D4 L1: for odd `p, q`, `carries2 p q = v2(p + q) + carries2 (p − 1) (q − 1)` | `carries2_odd` |
| U4 R1: `carries2 p q ≥ v2(p + q)`, equality iff `(p+q−2).choose (p−1)` is odd | `carries2_odd_ge` |
| D4: `carries2 u (2^j − u) = j − v2(u)` | `carries2_pow` |

### `GoldbachObservations/SixHourDecode.lean` (decoding and index differences)
| Finding | Lean |
|---|---|
| Z2 Theorem A: `d + 1` entries of row `d + 2` determine the `2d + 1` window, against any increasing decoding by members of the set | `window_decoding` |
| P1 Lemma 1: equal index difference, `N < N'` ⇒ the lower index moves up and `N' − N ≥ 4·shift` | `shift_lemma` |
| P1 Cor 2(b), Lemma 3: collisions of `D` differ by at least 4; `D(N)` plus the least lower index determines `N` | `collision_gap`, `D_and_least_index_determine` |
| P1 Theorem 4(a): rule R2 implies at most one Goldbach exception (abstract form) | `R2_at_most_one_exception` |

Not formalized from this run: the analytic theorems (k-term progressions in `P(N)` for almost all `N`,
local-maximum densities, primitive-root Theorem B, Theorem M). They rest on Green–Tao, Maynard and
Montgomery–Vaughan, which are not in Mathlib.

Most of these hold for **any** strictly increasing sequence in place of the primes. That is itself a
finding: these rules carry no information about which numbers are prime, so none of them can force a
Goldbach pair on its own.

## Twelve-hour v20 run (26-27 Dec 2026)

### `GoldbachObservations/Run5d.lean` (lane T4, Theorem 5d (i))
- `abs_D_le`: for every `±1` sequence `c`, `|Σ_{n≤m} (-1)^n c(n)| ≤ (m+1) - #{n < m : c n = c (n+1)}`,
  the number of maximal constant runs. Sharp for `c(n) = (-1)^n`. Applied to `c(n) = χ₋₄(p_n)`.

### `GoldbachObservations/TwoCup.lean` (lane T2, 2-cups and 2-caps)
- `stepA`: the midpoint recursion; more than `C(a+b, a)` reals contain a weak doubling chain
  (`y_{j+1} - y_j ≥ y_j - y_0`) of length `a+2`, or one of length `b+2` in the negated set.
- `cup_of_chain`: `y_0, y_1, y_3, …, y_{2m-3}` of a weak doubling chain of length `2m-2` is an
  `m`-point 2-cup.
- `cup_or_cap`: more than `C(2k+2l-8, 2k-4)` reals contain a `k`-point 2-cup or an `l`-point 2-cap.
- `g2_four_four`: any 71 reals contain a 4-point 2-cup or 2-cap, so `g₂(4,4) ≤ 70`
  (with BP24's 22-point sets: `22 ≤ g₂(4,4) ≤ 70`).

### `GoldbachObservations/TwoCupH2.lean` (lane T2, Theorem H2 upper bound)
- `upper`: `3l - 4` reals contain a 3-point 2-cup or an `l`-point 2-cap, i.e. `g₂(3,l) ≤ 3l - 5`.

### `GoldbachObservations/TwoCupH2Lower.lean` (lane T2, Theorem H2 construction)
- `lower`: blind prover BP24's block construction (here with tails `0` and `16^u·(25, 40, 64)`)
  gives `3l - 5` reals with no 3-point 2-cup and no `l`-point 2-cap. With `upper`,
  `g₂(3,l) = 3l - 5` exactly, for every `l ≥ 3`.

### `GoldbachObservations/RX.lean` (lane T2, Theorem RX)
- `theoremRX`: for `k, l ≥ 3` the largest set of reals with no `k`-cup and no `l`-cap (strict
  monotone gaps; 3-term progressions are neither) has exactly `C(k+l-4, k-2) + C(k+l-6, k-3)`
  points. Upper bound: the Erdős–Szekeres split with the tie case absorbed (`split`). Lower bound:
  the doubling construction `A ∪ (D + B)` (`combine`). First values `g(m,m) = 3, 8, 26, 90`, so
  `R(m) = 4, 9, 27, 91`.

### `GoldbachObservations/RaceQ.lean` (lane T5, Theorem Q)
- `two_eps`: class parity, `2 ε(p+q) = χ₋₃(p) + χ₋₃(q)` for primes `p, q ≥ 5`.
- `theoremQ_a`: for the mod-3 class race `D(X) = Σ_{N ≤ X} ε(N) r(N)` (`ε = +1, -1` on
  `N ≡ 2, 4 mod 6`; `r` = unordered partitions into odd primes), exactly
  `2 D(X) = Σ_{5 ≤ p ≤ X} Δ(X - p) + Δ(X/2) - 2 Δ(X - 3)`, `Δ(y) = Σ_{5 ≤ q ≤ y} χ₋₃(q)`.
- `A_le_two`: for `N ≡ 1 (mod 3)`, at most two representations `N = p + s²` with `p, s` prime
  (one has `s = 3`, the other `p = 3`).

### `GoldbachObservations/Run5dRuns.lean` (lane T4, Theorem 5d (i), odd-run form)
- `abs_D_le_Rodd`: for every `±1` sequence, `|Σ_{n≤m} (-1)^n c(n)|` is at most the number of
  odd-length maximal constant runs of `c 0, …, c m` (even runs cancel). Sharp for `c(n) = (-1)^n`.

### `GoldbachObservations/HeredH.lean` (lane T2, Theorem H, hereditary transfer)
- `theoremH`: for a hereditary, translation-invariant property `F` of finite integer sets,
  (a) bounded-diameter `m`-strings of consecutive primes in `F` at arbitrarily large index, for
  every `m` ⇒ (a') one `m`-string of primes `> m` in `F`, for every `m` ⇒ (b) admissible `k`-sets
  in `F` for every `k` ⇒ (a). The step (b) ⇒ (a) uses Banks–Freiberg–Turnage-Butterbaugh
  (arXiv 1311.7003, Thm 1) as the named hypothesis `BFTB` (Maynard-type, not in Mathlib); the other
  steps are unconditional (`admissible_Str`: `m` primes `> m` are admissible).
- `admissible_pow`, `sidon_pow`, `apfree_pow`: `{k#·2^j : 1 ≤ j ≤ k}` is admissible, Sidon and
  3-AP-free; `H2`: under `BFTB`, Sidon and 3-AP-free `m`-strings of consecutive primes for every `m`.
- `H1_residue`: three points with all differences `≡ c (mod D)` force `c ≡ 0`.

### `GoldbachObservations/O21.lean` (seat O21, Lemma D and Theorem T on summand sets)
- `lemmaD` (order-only, any summand set `A`): for `N ≤ N'`, `L(N) = L(N') ↔ S(N') = S(N) + (N' - N)`
  and `S(N) = S(N') ↔ L(N') = L(N) + (N' - N)` (`S`, `L` = smaller, larger summands of column `N`).
- `theoremT_i`, `theoremT_ii` (odd primes, residue forcing): equal smaller-summand sets with
  `N > 2l` force column `N` to avoid the class `N' mod l` (and `N'` the class `N mod l`); equal
  larger-summand sets allow at most the single partition `p = l - c`, resp. `p' = l + c`.

### `GoldbachObservations/RXS.lean` (lane T2, Theorem RX-S)
- `theoremRXS`: in a `(k,l)`-extremal set (`k, l ≥ 4`) the right endpoints `B` of `(k-1)`-cups form
  a final segment, `A = S \ B` is `(k-1,l)`-extremal, `B` is `(k,l-1)`-extremal, every point of `A`
  lies below every point of `B`, and `A` is exactly the set of left endpoints of `(l-1)`-caps.
  Infrastructure: reflection `x ↦ -x` (`hasCup_negS`), cut lemma (`cupEnds_final`), `Hr_symm`.

### `GoldbachObservations/RXD.lean` (lane T2, Lemma D, blind prover BP11)
- `lemmaD`: in a `(k,l)`-extremal set (`k, l ≥ 4`) split `A | B`, every difference inside `A` and
  every difference inside `B` is at most every cross difference; so
  `min B - max A ≥ max(diam A, diam B)`. Proved by the simultaneous induction `spine` on `k + l`,
  carrying the spine facts (cups/caps through the first two, last two, first and third points).

### `GoldbachObservations/RXC.lean` (lane T2, Theorem RX-C: junction structure and count arithmetic)
- `junction_cup`, `junction_cap`: in an extremal `Y = A | B` every cross triple `(x, x', q)` is a cup or
  flat and every `(p, q, q')` is a cap or flat, with flats only at the two junction triples
  `(min A, max A, min B)` and `(max A, min B, max B)` (from Lemma D).
- `count_recursion`, `count_unique`: `2^(C(k+l-4,k-2) - 2)` is the unique solution of `N = 4·N·N`
  with `N(3,l) = 2^(l-3)`, `N(k,3) = 2^(k-3)`. (The enumeration of realised sign patterns itself,
  including the base cases `k = 3`, `l = 3` and the realisability of all four junction choices, is not
  formalized.)

### `GoldbachObservations/WindowT.lean` (lane T2-1, Theorem W / Theorem T (i),(ii), Theorem N)
- `theoremW_A`: a window rule `ψ(g_i, …, g_{i+K-1})` (any predicate `ψ`) holds for every strictly
  increasing odd sequence iff `ψ` holds on all words of positive even gaps.
- `theoremW_B`, `theoremW_primes`: if `ψ` holds on admissible words (partial sums miss a class mod
  every prime `q ≤ K+1`) the rule holds for the primes from the first prime `> K+1` on.
- `theoremN`: the same on every infinite set of primes, e.g. primes `≡ 1 mod 4` (`p1_sumset`: their
  pairwise sums are `≡ 2 mod 4`), so local window rules carry no binary-Goldbach content.

### v21 six-hour run (28 Dec 2026): `V21Triple`, `V21LemmaZ`, `V21O14`, `V21LemmaT`, `V21Shift`, `V21LemmaC`, `V21K1B`, `V21Window`, `V21Theorem8`, `V21K5C`, `V21K1O`, `V21K1A`, `V21SC1L`
- `V21Triple.T_subset`, `T_le_two`, `T_eq_two_iff`: if `3 ∤ N`, the primes `p < N` with `N - p` and
  `N + p` prime lie in `{3, N - 3}`; so `T(N) ≤ 2`, with `T(N) = 2` iff `N - 3`, `N + 3`, `2N - 3` are prime.
- `V21LemmaZ.lemma_Z`: for even `N` and odd `p < N`, `(N | N - p) = (N* | p)` (Jacobi symbols), with
  `N* = N` if `4 ∣ N` and `-N` otherwise; `Z1` (partition form) and `lemma_Z_inert`: the parity of the
  number of prime factors of `N - p` inert in `ℚ(√N)` is fixed by `p` alone (`jacobi_eq_neg_one_pow`).
- `V21O14.O14_ID`: for `n ≥ 3`, `#{odd m ≤ n : m prime, Ω(2n-m) ≥ 2} - #{odd m ≤ n : Ω(m) ≥ 2, 2n-m prime}
  = π(n) + π(n-1) - π(2n-2) - 1`.
- `V21LemmaT.lemmaT_i`, `lemmaT_ii`, `lemmaT_iii`: the Fermat cell `(n, d)`, `v = n² - d²`, has no divisor
  of `v` in `(n - d, n]` when `n + d` is prime, when `n - d` is an odd prime and `2d ≤ n`, or when `d² < n`.
- `V21Shift.shift`, `shift_card`, `shift_empty`, `shift_full`: for a finite set `S` of primes and even `N`,
  deleting the larger members `Q` of partitions of `N` in `S` raises `L_S(N) = Σ λ(N - p)` by `|Q|`,
  `|Q| = r_S(N) - [N/2 ∈ S]`, leaves no off-diagonal partition, and deleting `N/2` too raises it by `r_S(N)`.
- `V21LemmaC.lemma_C`, `relGraph_colorable`: for forms `a n + b` (`a ≥ 1`, `b` odd) related by odd `c, c'`
  and `e = ±1` with `c a = c' a'`, `c b - c' b' = 2e`, the colour `(odd part of a)·b mod 4` changes along every
  relation, so the relation graph is bipartite. `K3D_indep`, `K3D_necessary`, `K3D_pigeonhole`: a bipartite
  graph on `k` vertices has an independent `⌈k/2⌉`-set, so "every `m`-subset has an edge" needs `m ≥ ⌈k/2⌉ + 1`;
  `ν` disjoint edges and `m = ν + 1` suffice.
- `V21K1B.K1B_flip`: for `X ≡ 2 mod 4` with `X - 3` prime, reversing the `χ₋₄` colour of `X - 3` gives
  `mono(c; X) + [r*(X) = 1] = mono(χ₋₄; X)`; `K1B_cor`: if `χ₋₄` is optimal at such `X ≥ 10`, then `X = q + r`
  with primes `3 < q < r`.
- `V21Window.lemma_13_1_lower`, `lemma_13_1_upper`: for `N ≡ 2 mod 6`, `N ≥ 8`, the least set of primes
  meeting every representation of `N` and `N + 2` has exactly `r(N) + r(N+2) - [N - 3 prime]` elements.
- `V21Theorem8.theorem8`: for nonzero `t₁, …, t_k ∈ ℤ[x]`, the even `N ≤ X` with `N = p + q`, primes `p, q`
  both dividing `∏ tⱼ(N)`, number at most `Σ dⱼ + π(X)(1 + Σ (2dⱼ + Lⱼ))`, `Lⱼ = ⌈log₂(Hⱼ(dⱼ+1))⌉`
  (no prime-number estimate). `cov_density_zero`: this count is `o(X)` (Mathlib's Chebyshev bound);
  `not_eventually_covered`: no finite family of polynomial terms supplies witnesses for all large even `N`.
- `V21K5C.K5C`: if `h(N) > 0`, `κ x(N) < 1` and `r(N) ≥ h(N) e(N) (1 - κ x(N))` for even `N ≥ N₁`, with
  `e(N) = inf_{even M > N} r(M)`, then each zero of `r` above `N₁` has a later one; `K5C_infinite`: the
  zeros above `N₁` are none or infinitely many.
- `V21K1O.K1O`: two-colour `[1, m]`; column `s` is mono if `s = i + j`, `i < j`, same colour. The minimum
  number of mono columns is `⌊(m-1)/2⌋` for `m ≥ 1`, `m ≠ 3, 5` (`K1O_lower` for every `m ≥ 6` by an
  induction `m → m + 2`; `K1O_attained` by the parity colouring); `K1O_exceptions`: `0` at `m = 3`, `1` at `m = 5`.
- `V21K1A.K1A`: every two-colouring of the primes makes some `N ∈ [a, b]` monochromatic through `N = p + q`,
  `p ≠ q` odd primes, iff the window contains `p + q` and `q + s` for three consecutive odd primes `p < q < s`.
- `V21SC1L.SC1L`: with `h(N) ≤ H` meaning `N = p + q` (odd primes) and `(a, u) ≠ 0`, `|uq - ap| ≤ H`,
  `a, u ≤ H`, the even `N ≤ X` with `h(N) ≤ H` number at most `C H² X / log X` for `1 ≤ H ≤ √X`,
  unconditionally (Mathlib's `θ(y) ≤ y log 4`); `SC1L_height`: if all even `N ∈ [6, X]` have `h(N) ≤ H`
  then `X/2 - 3 ≤ C H² X / log X`, so `max_{N ≤ X} h(N) ≫ √(log X)`.

### v22 fifteen-hour run (29-30 Dec 2026): `GoldbachObservations/V22/`
Files written by the run's Lean bench seats LB-1 to LB-11 (module name = seat + request). Every file imports
only Mathlib; finite parts use `decide +kernel` on Bool checkers with proved bridge lemmas (no `native_decide`).
- **Exception lists, finite ranges.** `LB1_E1_1`: `N = a + b` with `d(a) = d(b)` for every `N ∈ [3, 2000]` except
  `{3, 4, 6, 11, 17, 51}`, plus the multiplicative lemma `E1_1_R4_lemmaL`. `LB1_E1_3`, `LB1_E1_4`, `LB1_E2_2`
  (the `(3,2)` index relation for even `N ∈ [1186, 5000]`, failing at 1184), `LB2_E1_7` (`O3(N) = 0` list to 2400).
- **Theorem X34 and its relatives.** `LB3_E1_8`: for even `N ∈ [4, 2000]` a prime `p ∈ (N/2, N)` with `q(N) ∣ N - p`
  exists iff `N ∉ {4, 6, 26, 40}`. `LB4_E1_10`: the odd form (exceptions `{9, 11, 15, 25, 31, 35, 37, 59}`) and
  R2-R5. `LB5_E1_8_R2`: AP prime gaps at most 1200 below `10^5` for `q ≤ 13`. `LB6_E1_12`, `LB8_E1_14_E4_2`:
  coprime-partner lists for primorials.
- **R_23# chain.** `LB7_E1_13_LemmaC` (Lemma C, universal sets), `LB8_E1_13_Step1`, `LB9_E1_13_Chain.chain23`:
  every even `N ∈ [2·10^7, 40955958420]` has a prime `p ∈ (N/2, N)` with `gcd(N - p, 23#) = 1`.
- **Core-sheet laws, in general.** `LB5_TheoremIP` (Theorem IP with its exact exception list), `LB6_E2_8`
  (IP-ROW for every even `h`, CC, E and F with exact lists), `LB8_E2_10` (Theorem OBL and JZ (i), complete list),
  `LB9_E4_2` (K4 characterisation `U` and uniqueness, `K3_BOTH`, `K3_UP`), `LB9_E2_12` (link graph LG on `[8, 2000]`).
- **Theorem A (cover counts).** `LB3_TheoremA_1000` (finite check), `LB4_TheoremA_4mod6`, `LB4_TheoremA_all`
  (all three residues mod 6, every `N`).
- **Parity-cell structure.** `LB7_P6A`: P6-A in its corrected form (the original statement fails at `N = 6`),
  parts B, C and the mirror form.
- **Rickards-Stange erratum.** `LB8_Erratum`: the square clause of arXiv 2401.01860 Thm 2.6 fails for the
  numerator case `(16, 3, 441)` and the denominator case `(4, 37, 1225)` (and N2-N4, D2-D3); `LB9_SKB8`: `3^ω(m) ≤ m`
  for odd `m` and the square forms.
- **Goldbach parity transform (SK-D).** `LB10_SKD1_E43` (finite cases R1-R3 of SK-D1, E4-3 covers),
  `LB11_SKD1_PT1` (PT-1 tied to the literal `r'_A`), `LB10_K4_BP12` (K4 against BP12's counterexamples).
- **Blind-prover checks and small lemmas.** `LB1_E2_1_lemma`, `LB2_BP1_S1`, `LB2_BP1_S3` (odd finite abelian groups:
  at most 2 non-monochromatic elements, attained), `LB3_BP2_S1S2` (`φ(m) ≡ 2 mod 4` classification),
  `LB4_BP3_S2`, `LB6_SKC_LemmaE`, `LB7_E3_3` (F_3[t] degree-4 exception).
The large certificate chains are in `chains/` (next section). The analytic Riesz/GRH results are not formalized:
they rest on certified zeros not available in Mathlib.

### Certificate chains (v22 run): `chains/`
About 430 generated modules from Lean bench seats LB-11 to LB-16, outside the default `lake build` target.
They are compiled by `chains/build.py` (dependency order, one at a time by default: several modules need 5-7 GB) and
checked in CI by the separate workflow `chains.yml`, which runs only when `chains/` changes and takes several
hours. `chains/Audit.lean` prints the axioms of the main results.
- `LB13.e17_43` (`LB13S43/Full63.lean`): for every even `N` with `4 ≤ N ≤ 184427452654538345699932640`,
  there is a prime `p` with `N < 2p`, `p < N` and `gcd(N - p, 43#) = 1` iff `N ∉ E43`.
- `LB13.chain53_18` (`LB14S53/Chain53_18.lean`): the same for `53#` on even `N ∈ [2·10^7, 4638034167133]`
  (steps 1-18 of the 119 needed for the full R_53# range).
- `LB14.rm_shape`, `rm_shape_53` (`LB14S53/RM.lean`): the RM-SHAPE reduction in general.
- `LB11SKD2.R1`-`R3`, `LB12SKD.level11`, `level13`: SK-D parity-transform cases (Theorem 3, `j ≤ 3`, levels 11 and 13).
- R_53# steps 19-119, the downward chain below `2·10^7` (20 sets, `chains/gen53/down53.txt`) and the base
  `4 ≤ N ≤ 1663`: not stored as Lean files. `chains/gen53/` holds the deterministic generator (`gen.py`,
  `gendown.py`, `mkbase53.py`, `mkfull53.py`, with `sets53.txt`), and the workflow `chains53.yml` regenerates
  and kernel-checks every step in parallel jobs, then assembles `LB13.chain53_119` and the full theorem
  `LB13.e19_53`: for every even `N` from 4 to the top of step 119 (about `1.17·10^43`), a prime `p` with
  `N/2 < p < N` and `gcd(N - p, 53#) = 1` exists iff `N ∉ E53` (32 values, last 136).
Method: universal residue sets with a proved-sound checker (`decide +kernel`), primality of the certificate
primes by Mathlib, and a glue lemma per step. No `sorry`, no `native_decide`.

## Not yet formalized
- Permanent vanishing on the finite range `14852 ≤ n < 10^7`. This is a machine computation (seat O4),
  and the Rosser–Schoenfeld bound is a hypothesis here because it is not in Mathlib.
- The finiteness of any exception list (for example the 50 colour-exception columns, last 619).
  These are open: they are checked up to a stated bound, not proved for all `N`.
