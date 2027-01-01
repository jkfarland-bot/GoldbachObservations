import Mathlib

/-!
# E2-15: Theorem DI for `pmin(N) ≤ 1381` (v22 run, lanes/E2/E2-15/OBS.md O4, s.2; code/dib.py)

For even `N` let `p = pmin(N)` be the least prime with `N - p` prime. Theorem DI:
if `5 ≤ p ≤ 1381` then `D(N) = #{primes in (N - p, N - 3]} < I(p) = #{odd primes < p}`.

Proof: `q ↦ N - q` maps the primes counted by `D(N)` to odd composites `m ∈ [9, p - 2]`
(`m` prime would be a smaller summand), and, for `p ≥ 17`, `m ≢ N (mod l)` for `l = 3, 5, 7, 11, 13`
(else `l ∣ q` with `q > 13`); also `p ≢ N (mod l)`. The finite certificate `scan` checks, for every
residue `r` of `N` mod `15015 = 3·5·7·11·13`, that the count of such `m` stays below `I(p)` at every
compatible prime `17 ≤ p ≤ 1381` (the bound B_L of the run, exact residue enumeration).
-/

namespace V22Q_DI

def PM : ℕ := 13834567835286799385802722821933400484816315792812446712206188823510460209356148175350985236741806895499456168519282105326350645294321003407593731924987401873840777319154890265695072459031353742110257277513332789997493560889814337558070808528664574225640655456131631327414642754818571646470185831240425721064417403119704098326525740412821594224308366109280276926418636661395088765619743452405006185639662724507042501503144

/-- odd prime table below 1400 -/
def isP (n : ℕ) : Bool := (PM >>> n) % 2 == 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt0 : ∀ n ∈ Finset.Ico 0 100, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt1 : ∀ n ∈ Finset.Ico 100 200, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt2 : ∀ n ∈ Finset.Ico 200 300, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt3 : ∀ n ∈ Finset.Ico 300 400, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt4 : ∀ n ∈ Finset.Ico 400 500, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt5 : ∀ n ∈ Finset.Ico 500 600, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt6 : ∀ n ∈ Finset.Ico 600 700, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt7 : ∀ n ∈ Finset.Ico 700 800, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt8 : ∀ n ∈ Finset.Ico 800 900, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt9 : ∀ n ∈ Finset.Ico 900 1000, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt10 : ∀ n ∈ Finset.Ico 1000 1100, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt11 : ∀ n ∈ Finset.Ico 1100 1200, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt12 : ∀ n ∈ Finset.Ico 1200 1300, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pt13 : ∀ n ∈ Finset.Ico 1300 1400, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  decide +kernel

lemma ptab_ok : ∀ n < 1400, (isP n = true ↔ (n.Prime ∧ n ≠ 2)) := by
  intro n hn
  by_cases h0 : n < 100
  · exact pt0 n (by simp; omega)
  by_cases h1 : n < 200
  · exact pt1 n (by simp; omega)
  by_cases h2 : n < 300
  · exact pt2 n (by simp; omega)
  by_cases h3 : n < 400
  · exact pt3 n (by simp; omega)
  by_cases h4 : n < 500
  · exact pt4 n (by simp; omega)
  by_cases h5 : n < 600
  · exact pt5 n (by simp; omega)
  by_cases h6 : n < 700
  · exact pt6 n (by simp; omega)
  by_cases h7 : n < 800
  · exact pt7 n (by simp; omega)
  by_cases h8 : n < 900
  · exact pt8 n (by simp; omega)
  by_cases h9 : n < 1000
  · exact pt9 n (by simp; omega)
  by_cases h10 : n < 1100
  · exact pt10 n (by simp; omega)
  by_cases h11 : n < 1200
  · exact pt11 n (by simp; omega)
  by_cases h12 : n < 1300
  · exact pt12 n (by simp; omega)
  · exact pt13 n (by simp; omega)

def resOK (r m : ℕ) : Bool :=
  m % 3 != r % 3 && m % 5 != r % 5 && m % 7 != r % 7 && m % 11 != r % 11 && m % 13 != r % 13

def goodB (r m : ℕ) : Bool := decide (9 ≤ m) && m % 2 == 1 && !isP m && resOK r m

abbrev E := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def typ (m : ℕ) : ℕ := if isP m then (if 17 ≤ m then 3 else 2) else (if 9 ≤ m then 1 else 0)

def entry (m : ℕ) : E := (typ m, m % 3, m % 5, m % 7, m % 11, m % 13)

/-- entries for the odd numbers `m, m + 2, ...` (`n` of them) -/
def gen : ℕ → ℕ → List E
  | _, 0 => []
  | m, n + 1 => entry m :: gen (m + 2) n

def T : List E := [(0, 1, 1, 1, 1, 1), (2, 0, 3, 3, 3, 3), (2, 2, 0, 5, 5, 5), (2, 1, 2, 0, 7, 7), (1, 0, 4, 2, 9, 9), (2, 2, 1, 4, 0, 11), (2, 1, 3, 6, 2, 0), (1, 0, 0, 1, 4, 2), (3, 2, 2, 3, 6, 4), (3, 1, 4, 5, 8, 6), (1, 0, 1, 0, 10, 8), (3, 2, 3, 2, 1, 10), (1, 1, 0, 4, 3, 12), (1, 0, 2, 6, 5, 1), (3, 2, 4, 1, 7, 3), (3, 1, 1, 3, 9, 5), (1, 0, 3, 5, 0, 7), (1, 2, 0, 0, 2, 9), (3, 1, 2, 2, 4, 11), (1, 0, 4, 4, 6, 0), (3, 2, 1, 6, 8, 2), (3, 1, 3, 1, 10, 4), (1, 0, 0, 3, 1, 6), (3, 2, 2, 5, 3, 8), (1, 1, 4, 0, 5, 10), (1, 0, 1, 2, 7, 12), (3, 2, 3, 4, 9, 1), (1, 1, 0, 6, 0, 3), (1, 0, 2, 1, 2, 5), (3, 2, 4, 3, 4, 7), (3, 1, 1, 5, 6, 9), (1, 0, 3, 0, 8, 11), (1, 2, 0, 2, 10, 0), (3, 1, 2, 4, 1, 2), (1, 0, 4, 6, 3, 4), (3, 2, 1, 1, 5, 6), (3, 1, 3, 3, 7, 8), (1, 0, 0, 5, 9, 10), (1, 2, 2, 0, 0, 12), (3, 1, 4, 2, 2, 1), (1, 0, 1, 4, 4, 3), (3, 2, 3, 6, 6, 5), (1, 1, 0, 1, 8, 7), (1, 0, 2, 3, 10, 9), (3, 2, 4, 5, 1, 11), (1, 1, 1, 0, 3, 0), (1, 0, 3, 2, 5, 2), (1, 2, 0, 4, 7, 4), (3, 1, 2, 6, 9, 6), (1, 0, 4, 1, 0, 8), (3, 2, 1, 3, 2, 10), (3, 1, 3, 5, 4, 12), (1, 0, 0, 0, 6, 1), (3, 2, 2, 2, 8, 3), (3, 1, 4, 4, 10, 5), (1, 0, 1, 6, 1, 7), (3, 2, 3, 1, 3, 9), (1, 1, 0, 3, 5, 11), (1, 0, 2, 5, 7, 0), (1, 2, 4, 0, 9, 2), (1, 1, 1, 2, 0, 4), (1, 0, 3, 4, 2, 6), (1, 2, 0, 6, 4, 8), (3, 1, 2, 1, 6, 10), (1, 0, 4, 3, 8, 12), (3, 2, 1, 5, 10, 1), (1, 1, 3, 0, 1, 3), (1, 0, 0, 2, 3, 5), (3, 2, 2, 4, 5, 7), (3, 1, 4, 6, 7, 9), (1, 0, 1, 1, 9, 11), (1, 2, 3, 3, 0, 0), (1, 1, 0, 5, 2, 2), (1, 0, 2, 0, 4, 4), (3, 2, 4, 2, 6, 6), (3, 1, 1, 4, 8, 8), (1, 0, 3, 6, 10, 10), (1, 2, 0, 1, 1, 12), (3, 1, 2, 3, 3, 1), (1, 0, 4, 5, 5, 3), (1, 2, 1, 0, 7, 5), (3, 1, 3, 2, 9, 7), (1, 0, 0, 4, 0, 9), (3, 2, 2, 6, 2, 11), (1, 1, 4, 1, 4, 0), (1, 0, 1, 3, 6, 2), (3, 2, 3, 5, 8, 4), (1, 1, 0, 0, 10, 6), (1, 0, 2, 2, 1, 8), (3, 2, 4, 4, 3, 10), (3, 1, 1, 6, 5, 12), (1, 0, 3, 1, 7, 1), (1, 2, 0, 3, 9, 3), (1, 1, 2, 5, 0, 5), (1, 0, 4, 0, 2, 7), (3, 2, 1, 2, 4, 9), (3, 1, 3, 4, 6, 11), (1, 0, 0, 6, 8, 0), (3, 2, 2, 1, 10, 2), (3, 1, 4, 3, 1, 4), (1, 0, 1, 5, 3, 6), (1, 2, 3, 0, 5, 8), (1, 1, 0, 2, 7, 10), (1, 0, 2, 4, 9, 12), (1, 2, 4, 6, 0, 1), (3, 1, 1, 1, 2, 3), (1, 0, 3, 3, 4, 5), (1, 2, 0, 5, 6, 7), (1, 1, 2, 0, 8, 9), (1, 0, 4, 2, 10, 11), (1, 2, 1, 4, 1, 0), (3, 1, 3, 6, 3, 2), (1, 0, 0, 1, 5, 4), (3, 2, 2, 3, 7, 6), (3, 1, 4, 5, 9, 8), (1, 0, 1, 0, 0, 10), (3, 2, 3, 2, 2, 12), (1, 1, 0, 4, 4, 1), (1, 0, 2, 6, 6, 3), (3, 2, 4, 1, 8, 5), (3, 1, 1, 3, 10, 7), (1, 0, 3, 5, 1, 9), (1, 2, 0, 0, 3, 11), (1, 1, 2, 2, 5, 0), (1, 0, 4, 4, 7, 2), (3, 2, 1, 6, 9, 4), (1, 1, 3, 1, 0, 6), (1, 0, 0, 3, 2, 8), (3, 2, 2, 5, 4, 10), (1, 1, 4, 0, 6, 12), (1, 0, 1, 2, 8, 1), (3, 2, 3, 4, 10, 3), (1, 1, 0, 6, 1, 5), (1, 0, 2, 1, 3, 7), (3, 2, 4, 3, 5, 9), (3, 1, 1, 5, 7, 11), (1, 0, 3, 0, 9, 0), (1, 2, 0, 2, 0, 2), (3, 1, 2, 4, 2, 4), (1, 0, 4, 6, 4, 6), (3, 2, 1, 1, 6, 8), (3, 1, 3, 3, 8, 10), (1, 0, 0, 5, 10, 12), (1, 2, 2, 0, 1, 1), (1, 1, 4, 2, 3, 3), (1, 0, 1, 4, 5, 5), (3, 2, 3, 6, 7, 7), (1, 1, 0, 1, 9, 9), (1, 0, 2, 3, 0, 11), (1, 2, 4, 5, 2, 0), (1, 1, 1, 0, 4, 2), (1, 0, 3, 2, 6, 4), (1, 2, 0, 4, 8, 6), (3, 1, 2, 6, 10, 8), (1, 0, 4, 1, 1, 10), (3, 2, 1, 3, 3, 12), (3, 1, 3, 5, 5, 1), (1, 0, 0, 0, 7, 3), (3, 2, 2, 2, 9, 5), (1, 1, 4, 4, 0, 7), (1, 0, 1, 6, 2, 9), (1, 2, 3, 1, 4, 11), (1, 1, 0, 3, 6, 0), (1, 0, 2, 5, 8, 2), (1, 2, 4, 0, 10, 4), (3, 1, 1, 2, 1, 6), (1, 0, 3, 4, 3, 8), (1, 2, 0, 6, 5, 10), (3, 1, 2, 1, 7, 12), (1, 0, 4, 3, 9, 1), (1, 2, 1, 5, 0, 3), (1, 1, 3, 0, 2, 5), (1, 0, 0, 2, 4, 7), (3, 2, 2, 4, 6, 9), (3, 1, 4, 6, 8, 11), (1, 0, 1, 1, 10, 0), (3, 2, 3, 3, 1, 2), (1, 1, 0, 5, 3, 4), (1, 0, 2, 0, 5, 6), (3, 2, 4, 2, 7, 8), (1, 1, 1, 4, 9, 10), (1, 0, 3, 6, 0, 12), (1, 2, 0, 1, 2, 1), (3, 1, 2, 3, 4, 3), (1, 0, 4, 5, 6, 5), (1, 2, 1, 0, 8, 7), (3, 1, 3, 2, 10, 9), (1, 0, 0, 4, 1, 11), (1, 2, 2, 6, 3, 0), (3, 1, 4, 1, 5, 2), (1, 0, 1, 3, 7, 4), (3, 2, 3, 5, 9, 6), (1, 1, 0, 0, 0, 8), (1, 0, 2, 2, 2, 10), (3, 2, 4, 4, 4, 12), (1, 1, 1, 6, 6, 1), (1, 0, 3, 1, 8, 3), (1, 2, 0, 3, 10, 5), (3, 1, 2, 5, 1, 7), (1, 0, 4, 0, 3, 9), (3, 2, 1, 2, 5, 11), (1, 1, 3, 4, 7, 0), (1, 0, 0, 6, 9, 2), (1, 2, 2, 1, 0, 4), (3, 1, 4, 3, 2, 6), (1, 0, 1, 5, 4, 8), (1, 2, 3, 0, 6, 10), (1, 1, 0, 2, 8, 12), (1, 0, 2, 4, 10, 1), (3, 2, 4, 6, 1, 3), (3, 1, 1, 1, 3, 5), (1, 0, 3, 3, 5, 7), (1, 2, 0, 5, 7, 9), (1, 1, 2, 0, 9, 11), (1, 0, 4, 2, 0, 0), (3, 2, 1, 4, 2, 2), (3, 1, 3, 6, 4, 4), (1, 0, 0, 1, 6, 6), (1, 2, 2, 3, 8, 8), (3, 1, 4, 5, 10, 10), (1, 0, 1, 0, 1, 12), (3, 2, 3, 2, 3, 1), (1, 1, 0, 4, 5, 3), (1, 0, 2, 6, 7, 5), (3, 2, 4, 1, 9, 7), (1, 1, 1, 3, 0, 9), (1, 0, 3, 5, 2, 11), (1, 2, 0, 0, 4, 0), (3, 1, 2, 2, 6, 2), (1, 0, 4, 4, 8, 4), (3, 2, 1, 6, 10, 6), (3, 1, 3, 1, 1, 8), (1, 0, 0, 3, 3, 10), (3, 2, 2, 5, 5, 12), (1, 1, 4, 0, 7, 1), (1, 0, 1, 2, 9, 3), (1, 2, 3, 4, 0, 5), (1, 1, 0, 6, 2, 7), (1, 0, 2, 1, 4, 9), (3, 2, 4, 3, 6, 11), (1, 1, 1, 5, 8, 0), (1, 0, 3, 0, 10, 2), (1, 2, 0, 2, 1, 4), (3, 1, 2, 4, 3, 6), (1, 0, 4, 6, 5, 8), (3, 2, 1, 1, 7, 10), (1, 1, 3, 3, 9, 12), (1, 0, 0, 5, 0, 1), (1, 2, 2, 0, 2, 3), (3, 1, 4, 2, 4, 5), (1, 0, 1, 4, 6, 7), (3, 2, 3, 6, 8, 9), (1, 1, 0, 1, 10, 11), (1, 0, 2, 3, 1, 0), (3, 2, 4, 5, 3, 2), (1, 1, 1, 0, 5, 4), (1, 0, 3, 2, 7, 6), (1, 2, 0, 4, 9, 8), (1, 1, 2, 6, 0, 10), (1, 0, 4, 1, 2, 12), (3, 2, 1, 3, 4, 1), (3, 1, 3, 5, 6, 3), (1, 0, 0, 0, 8, 5), (1, 2, 2, 2, 10, 7), (1, 1, 4, 4, 1, 9), (1, 0, 1, 6, 3, 11), (1, 2, 3, 1, 5, 0), (1, 1, 0, 3, 7, 2), (1, 0, 2, 5, 9, 4), (1, 2, 4, 0, 0, 6), (3, 1, 1, 2, 2, 8), (1, 0, 3, 4, 4, 10), (1, 2, 0, 6, 6, 12), (3, 1, 2, 1, 8, 1), (1, 0, 4, 3, 10, 3), (1, 2, 1, 5, 1, 5), (1, 1, 3, 0, 3, 7), (1, 0, 0, 2, 5, 9), (3, 2, 2, 4, 7, 11), (1, 1, 4, 6, 9, 0), (1, 0, 1, 1, 0, 2), (3, 2, 3, 3, 2, 4), (1, 1, 0, 5, 4, 6), (1, 0, 2, 0, 6, 8), (3, 2, 4, 2, 8, 10), (3, 1, 1, 4, 10, 12), (1, 0, 3, 6, 1, 1), (1, 2, 0, 1, 3, 3), (3, 1, 2, 3, 5, 5), (1, 0, 4, 5, 7, 7), (1, 2, 1, 0, 9, 9), (1, 1, 3, 2, 0, 11), (1, 0, 0, 4, 2, 0), (3, 2, 2, 6, 4, 2), (1, 1, 4, 1, 6, 4), (1, 0, 1, 3, 8, 6), (3, 2, 3, 5, 10, 8), (1, 1, 0, 0, 1, 10), (1, 0, 2, 2, 3, 12), (3, 2, 4, 4, 5, 1), (3, 1, 1, 6, 7, 3), (1, 0, 3, 1, 9, 5), (1, 2, 0, 3, 0, 7), (3, 1, 2, 5, 2, 9), (1, 0, 4, 0, 4, 11), (1, 2, 1, 2, 6, 0), (3, 1, 3, 4, 8, 2), (1, 0, 0, 6, 10, 4), (3, 2, 2, 1, 1, 6), (3, 1, 4, 3, 3, 8), (1, 0, 1, 5, 5, 10), (1, 2, 3, 0, 7, 12), (1, 1, 0, 2, 9, 1), (1, 0, 2, 4, 0, 3), (1, 2, 4, 6, 2, 5), (3, 1, 1, 1, 4, 7), (1, 0, 3, 3, 6, 9), (1, 2, 0, 5, 8, 11), (1, 1, 2, 0, 10, 0), (1, 0, 4, 2, 1, 2), (3, 2, 1, 4, 3, 4), (3, 1, 3, 6, 5, 6), (1, 0, 0, 1, 7, 8), (3, 2, 2, 3, 9, 10), (1, 1, 4, 5, 0, 12), (1, 0, 1, 0, 2, 1), (3, 2, 3, 2, 4, 3), (1, 1, 0, 4, 6, 5), (1, 0, 2, 6, 8, 7), (3, 2, 4, 1, 10, 9), (3, 1, 1, 3, 1, 11), (1, 0, 3, 5, 3, 0), (1, 2, 0, 0, 5, 2), (1, 1, 2, 2, 7, 4), (1, 0, 4, 4, 9, 6), (1, 2, 1, 6, 0, 8), (3, 1, 3, 1, 2, 10), (1, 0, 0, 3, 4, 12), (3, 2, 2, 5, 6, 1), (1, 1, 4, 0, 8, 3), (1, 0, 1, 2, 10, 5), (3, 2, 3, 4, 1, 7), (1, 1, 0, 6, 3, 9), (1, 0, 2, 1, 5, 11), (1, 2, 4, 3, 7, 0), (3, 1, 1, 5, 9, 2), (1, 0, 3, 0, 0, 4), (1, 2, 0, 2, 2, 6), (1, 1, 2, 4, 4, 8), (1, 0, 4, 6, 6, 10), (3, 2, 1, 1, 8, 12), (1, 1, 3, 3, 10, 1), (1, 0, 0, 5, 1, 3), (1, 2, 2, 0, 3, 5), (3, 1, 4, 2, 5, 7), (1, 0, 1, 4, 7, 9), (1, 2, 3, 6, 9, 11), (1, 1, 0, 1, 0, 0), (1, 0, 2, 3, 2, 2), (3, 2, 4, 5, 4, 4), (1, 1, 1, 0, 6, 6), (1, 0, 3, 2, 8, 8), (1, 2, 0, 4, 10, 10), (3, 1, 2, 6, 1, 12), (1, 0, 4, 1, 3, 1), (1, 2, 1, 3, 5, 3), (3, 1, 3, 5, 7, 5), (1, 0, 0, 0, 9, 7), (1, 2, 2, 2, 0, 9), (3, 1, 4, 4, 2, 11), (1, 0, 1, 6, 4, 0), (3, 2, 3, 1, 6, 2), (1, 1, 0, 3, 8, 4), (1, 0, 2, 5, 10, 6), (1, 2, 4, 0, 1, 8), (3, 1, 1, 2, 3, 10), (1, 0, 3, 4, 5, 12), (1, 2, 0, 6, 7, 1), (3, 1, 2, 1, 9, 3), (1, 0, 4, 3, 0, 5), (3, 2, 1, 5, 2, 7), (1, 1, 3, 0, 4, 9), (1, 0, 0, 2, 6, 11), (1, 2, 2, 4, 8, 0), (3, 1, 4, 6, 10, 2), (1, 0, 1, 1, 1, 4), (3, 2, 3, 3, 3, 6), (1, 1, 0, 5, 5, 8), (1, 0, 2, 0, 7, 10), (1, 2, 4, 2, 9, 12), (1, 1, 1, 4, 0, 1), (1, 0, 3, 6, 2, 3), (1, 2, 0, 1, 4, 5), (3, 1, 2, 3, 6, 7), (1, 0, 4, 5, 8, 9), (1, 2, 1, 0, 10, 11), (1, 1, 3, 2, 1, 0), (1, 0, 0, 4, 3, 2), (3, 2, 2, 6, 5, 4), (1, 1, 4, 1, 7, 6), (1, 0, 1, 3, 9, 8), (1, 2, 3, 5, 0, 10), (1, 1, 0, 0, 2, 12), (1, 0, 2, 2, 4, 1), (3, 2, 4, 4, 6, 3), (3, 1, 1, 6, 8, 5), (1, 0, 3, 1, 10, 7), (1, 2, 0, 3, 1, 9), (1, 1, 2, 5, 3, 11), (1, 0, 4, 0, 5, 0), (3, 2, 1, 2, 7, 2), (3, 1, 3, 4, 9, 4), (1, 0, 0, 6, 0, 6), (3, 2, 2, 1, 2, 8), (3, 1, 4, 3, 4, 10), (1, 0, 1, 5, 6, 12), (1, 2, 3, 0, 8, 1), (1, 1, 0, 2, 10, 3), (1, 0, 2, 4, 1, 5), (3, 2, 4, 6, 3, 7), (1, 1, 1, 1, 5, 9), (1, 0, 3, 3, 7, 11), (1, 2, 0, 5, 9, 0), (1, 1, 2, 0, 0, 2), (1, 0, 4, 2, 2, 4), (1, 2, 1, 4, 4, 6), (3, 1, 3, 6, 6, 8), (1, 0, 0, 1, 8, 10), (3, 2, 2, 3, 10, 12), (3, 1, 4, 5, 1, 1), (1, 0, 1, 0, 3, 3), (3, 2, 3, 2, 5, 5), (1, 1, 0, 4, 7, 7), (1, 0, 2, 6, 9, 9), (1, 2, 4, 1, 0, 11), (1, 1, 1, 3, 2, 0), (1, 0, 3, 5, 4, 2), (1, 2, 0, 0, 6, 4), (3, 1, 2, 2, 8, 6), (1, 0, 4, 4, 10, 8), (3, 2, 1, 6, 1, 10), (3, 1, 3, 1, 3, 12), (1, 0, 0, 3, 5, 1), (3, 2, 2, 5, 7, 3), (1, 1, 4, 0, 9, 5), (1, 0, 1, 2, 0, 7), (1, 2, 3, 4, 2, 9), (1, 1, 0, 6, 4, 11), (1, 0, 2, 1, 6, 0), (1, 2, 4, 3, 8, 2), (1, 1, 1, 5, 10, 4), (1, 0, 3, 0, 1, 6), (1, 2, 0, 2, 3, 8), (3, 1, 2, 4, 5, 10), (1, 0, 4, 6, 7, 12), (3, 2, 1, 1, 9, 1), (1, 1, 3, 3, 0, 3), (1, 0, 0, 5, 2, 5), (1, 2, 2, 0, 4, 7), (3, 1, 4, 2, 6, 9), (1, 0, 1, 4, 8, 11), (1, 2, 3, 6, 10, 0), (1, 1, 0, 1, 1, 2), (1, 0, 2, 3, 3, 4), (3, 2, 4, 5, 5, 6), (1, 1, 1, 0, 7, 8), (1, 0, 3, 2, 9, 10), (1, 2, 0, 4, 0, 12), (3, 1, 2, 6, 2, 1), (1, 0, 4, 1, 4, 3), (3, 2, 1, 3, 6, 5), (1, 1, 3, 5, 8, 7), (1, 0, 0, 0, 10, 9), (3, 2, 2, 2, 1, 11), (1, 1, 4, 4, 3, 0), (1, 0, 1, 6, 5, 2), (3, 2, 3, 1, 7, 4), (1, 1, 0, 3, 9, 6), (1, 0, 2, 5, 0, 8), (1, 2, 4, 0, 2, 10), (1, 1, 1, 2, 4, 12), (1, 0, 3, 4, 6, 1), (1, 2, 0, 6, 8, 3), (3, 1, 2, 1, 10, 5), (1, 0, 4, 3, 1, 7), (3, 2, 1, 5, 3, 9), (1, 1, 3, 0, 5, 11), (1, 0, 0, 2, 7, 0), (3, 2, 2, 4, 9, 2), (1, 1, 4, 6, 0, 4), (1, 0, 1, 1, 2, 6), (3, 2, 3, 3, 4, 8), (1, 1, 0, 5, 6, 10), (1, 0, 2, 0, 8, 12), (1, 2, 4, 2, 10, 1), (3, 1, 1, 4, 1, 3), (1, 0, 3, 6, 3, 5), (1, 2, 0, 1, 5, 7), (3, 1, 2, 3, 7, 9), (1, 0, 4, 5, 9, 11), (1, 2, 1, 0, 0, 0), (1, 1, 3, 2, 2, 2), (1, 0, 0, 4, 4, 4), (1, 2, 2, 6, 6, 6), (3, 1, 4, 1, 8, 8), (1, 0, 1, 3, 10, 10), (3, 2, 3, 5, 1, 12), (1, 1, 0, 0, 3, 1), (1, 0, 2, 2, 5, 3), (3, 2, 4, 4, 7, 5), (3, 1, 1, 6, 9, 7), (1, 0, 3, 1, 0, 9), (1, 2, 0, 3, 2, 11), (1, 1, 2, 5, 4, 0), (1, 0, 4, 0, 6, 2), (3, 2, 1, 2, 8, 4), (3, 1, 3, 4, 10, 6), (1, 0, 0, 6, 1, 8), (1, 2, 2, 1, 3, 10), (3, 1, 4, 3, 5, 12), (1, 0, 1, 5, 7, 1), (1, 2, 3, 0, 9, 3), (1, 1, 0, 2, 0, 5), (1, 0, 2, 4, 2, 7), (3, 2, 4, 6, 4, 9), (3, 1, 1, 1, 6, 11), (1, 0, 3, 3, 8, 0), (1, 2, 0, 5, 10, 2), (1, 1, 2, 0, 1, 4), (1, 0, 4, 2, 3, 6), (3, 2, 1, 4, 5, 8), (3, 1, 3, 6, 7, 10), (1, 0, 0, 1, 9, 12), (1, 2, 2, 3, 0, 1), (3, 1, 4, 5, 2, 3), (1, 0, 1, 0, 4, 5), (1, 2, 3, 2, 6, 7), (1, 1, 0, 4, 8, 9), (1, 0, 2, 6, 10, 11), (1, 2, 4, 1, 1, 0), (1, 1, 1, 3, 3, 2), (1, 0, 3, 5, 5, 4), (1, 2, 0, 0, 7, 6), (3, 1, 2, 2, 9, 8), (1, 0, 4, 4, 0, 10), (3, 2, 1, 6, 2, 12), (3, 1, 3, 1, 4, 1), (1, 0, 0, 3, 6, 3), (3, 2, 2, 5, 8, 5), (1, 1, 4, 0, 10, 7), (1, 0, 1, 2, 1, 9), (3, 2, 3, 4, 3, 11), (1, 1, 0, 6, 5, 0), (1, 0, 2, 1, 7, 2), (3, 2, 4, 3, 9, 4), (1, 1, 1, 5, 0, 6), (1, 0, 3, 0, 2, 8), (1, 2, 0, 2, 4, 10), (3, 1, 2, 4, 6, 12), (1, 0, 4, 6, 8, 1), (1, 2, 1, 1, 10, 3), (3, 1, 3, 3, 1, 5), (1, 0, 0, 5, 3, 7), (1, 2, 2, 0, 5, 9), (3, 1, 4, 2, 7, 11), (1, 0, 1, 4, 9, 0), (1, 2, 3, 6, 0, 2), (1, 1, 0, 1, 2, 4), (1, 0, 2, 3, 4, 6), (1, 2, 4, 5, 6, 8), (1, 1, 1, 0, 8, 10), (1, 0, 3, 2, 10, 12), (1, 2, 0, 4, 1, 1), (1, 1, 2, 6, 3, 3), (1, 0, 4, 1, 5, 5), (3, 2, 1, 3, 7, 7), (3, 1, 3, 5, 9, 9), (1, 0, 0, 0, 0, 11), (1, 2, 2, 2, 2, 0), (1, 1, 4, 4, 4, 2), (1, 0, 1, 6, 6, 4), (3, 2, 3, 1, 8, 6), (1, 1, 0, 3, 10, 8), (1, 0, 2, 5, 1, 10), (1, 2, 4, 0, 3, 12), (3, 1, 1, 2, 5, 1), (1, 0, 3, 4, 7, 3), (1, 2, 0, 6, 9, 5), (1, 1, 2, 1, 0, 7), (1, 0, 4, 3, 2, 9), (3, 2, 1, 5, 4, 11), (1, 1, 3, 0, 6, 0), (1, 0, 0, 2, 8, 2), (3, 2, 2, 4, 10, 4), (1, 1, 4, 6, 1, 6), (1, 0, 1, 1, 3, 8), (3, 2, 3, 3, 5, 10), (1, 1, 0, 5, 7, 12), (1, 0, 2, 0, 9, 1), (1, 2, 4, 2, 0, 3), (3, 1, 1, 4, 2, 5), (1, 0, 3, 6, 4, 7), (1, 2, 0, 1, 6, 9), (1, 1, 2, 3, 8, 11), (1, 0, 4, 5, 10, 0), (1, 2, 1, 0, 1, 2), (3, 1, 3, 2, 3, 4), (1, 0, 0, 4, 5, 6), (3, 2, 2, 6, 7, 8), (1, 1, 4, 1, 9, 10), (1, 0, 1, 3, 0, 12), (3, 2, 3, 5, 2, 1), (1, 1, 0, 0, 4, 3), (1, 0, 2, 2, 6, 5), (3, 2, 4, 4, 8, 7), (3, 1, 1, 6, 10, 9), (1, 0, 3, 1, 1, 11), (1, 2, 0, 3, 3, 0), (3, 1, 2, 5, 5, 2), (1, 0, 4, 0, 7, 4), (1, 2, 1, 2, 9, 6), (1, 1, 3, 4, 0, 8), (1, 0, 0, 6, 2, 10), (1, 2, 2, 1, 4, 12), (3, 1, 4, 3, 6, 1), (1, 0, 1, 5, 8, 3), (1, 2, 3, 0, 10, 5), (1, 1, 0, 2, 1, 7), (1, 0, 2, 4, 3, 9), (3, 2, 4, 6, 5, 11), (1, 1, 1, 1, 7, 0), (1, 0, 3, 3, 9, 2), (1, 2, 0, 5, 0, 4), (1, 1, 2, 0, 2, 6), (1, 0, 4, 2, 4, 8), (1, 2, 1, 4, 6, 10), (1, 1, 3, 6, 8, 12), (1, 0, 0, 1, 10, 1), (3, 2, 2, 3, 1, 3), (3, 1, 4, 5, 3, 5), (1, 0, 1, 0, 5, 7), (3, 2, 3, 2, 7, 9), (1, 1, 0, 4, 9, 11), (1, 0, 2, 6, 0, 0), (3, 2, 4, 1, 2, 2), (3, 1, 1, 3, 4, 4), (1, 0, 3, 5, 6, 6), (1, 2, 0, 0, 8, 8), (3, 1, 2, 2, 10, 10), (1, 0, 4, 4, 1, 12), (3, 2, 1, 6, 3, 1), (3, 1, 3, 1, 5, 3), (1, 0, 0, 3, 7, 5), (3, 2, 2, 5, 9, 7), (1, 1, 4, 0, 0, 9), (1, 0, 1, 2, 2, 11), (1, 2, 3, 4, 4, 0), (1, 1, 0, 6, 6, 2), (1, 0, 2, 1, 8, 4), (3, 2, 4, 3, 10, 6), (3, 1, 1, 5, 1, 8), (1, 0, 3, 0, 3, 10), (1, 2, 0, 2, 5, 12), (3, 1, 2, 4, 7, 1), (1, 0, 4, 6, 9, 3), (1, 2, 1, 1, 0, 5), (1, 1, 3, 3, 2, 7), (1, 0, 0, 5, 4, 9), (1, 2, 2, 0, 6, 11), (1, 1, 4, 2, 8, 0), (1, 0, 1, 4, 10, 2), (1, 2, 3, 6, 1, 4), (1, 1, 0, 1, 3, 6), (1, 0, 2, 3, 5, 8), (1, 2, 4, 5, 7, 10), (1, 1, 1, 0, 9, 12), (1, 0, 3, 2, 0, 1), (1, 2, 0, 4, 2, 3), (1, 1, 2, 6, 4, 5), (1, 0, 4, 1, 6, 7), (3, 2, 1, 3, 8, 9), (1, 1, 3, 5, 10, 11), (1, 0, 0, 0, 1, 0), (3, 2, 2, 2, 3, 2), (1, 1, 4, 4, 5, 4), (1, 0, 1, 6, 7, 6), (3, 2, 3, 1, 9, 8), (1, 1, 0, 3, 0, 10), (1, 0, 2, 5, 2, 12), (1, 2, 4, 0, 4, 1), (3, 1, 1, 2, 6, 3)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma T_eq : T = gen 1 691 := by decide +kernel

def okE (a b c d e : ℕ) (x : E) : Bool :=
  x.2.1 != a && x.2.2.1 != b && x.2.2.2.1 != c && x.2.2.2.2.1 != d && x.2.2.2.2.2 != e

/-- scan with `k` = good count and `i` = odd prime count below the current entry -/
def scanE (a b c d e : ℕ) : List E → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: xs, k, i =>
    (!(x.1 == 3 && okE a b c d e x) || decide (k < i)) &&
      scanE a b c d e xs (k + if x.1 == 1 && okE a b c d e x then 1 else 0)
        (i + if 2 ≤ x.1 then 1 else 0)

def cntG (r a b : ℕ) : ℕ := ((Finset.Ico a b).filter (fun m => goodB r m = true)).card
def cntP (a b : ℕ) : ℕ := ((Finset.Ico a b).filter (fun m => isP m = true)).card

lemma isP_even {m : ℕ} (hm : m % 2 = 0) (h : m < 1400) : isP m = false := by
  by_contra hc
  have := (ptab_ok m h).mp (by simpa using hc)
  rcases this.1.eq_two_or_odd with e | e
  · exact this.2 e
  · omega

lemma split_G (r : ℕ) {m b : ℕ} (hm : m % 2 = 1) (hmb : m + 2 ≤ b) :
    cntG r m b = (if goodB r m then 1 else 0) + cntG r (m + 2) b := by
  unfold cntG
  have : Finset.Ico m b = insert m (insert (m + 1) (Finset.Ico (m + 2) b)) := by
    ext x; simp; omega
  rw [this, Finset.filter_insert, Finset.filter_insert]
  have h1 : goodB r (m + 1) = false := by simp [goodB]; omega
  simp only [h1, Bool.false_eq_true, ite_false]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]; omega
  · simp

lemma split_P {m b : ℕ} (hm : m % 2 = 1) (hmb : m + 2 ≤ b) (hb : b ≤ 1400) :
    cntP m b = (if isP m then 1 else 0) + cntP (m + 2) b := by
  unfold cntP
  have : Finset.Ico m b = insert m (insert (m + 1) (Finset.Ico (m + 2) b)) := by
    ext x; simp; omega
  rw [this, Finset.filter_insert, Finset.filter_insert]
  have h1 : isP (m + 1) = false := isP_even (by omega) (by omega)
  simp only [h1, Bool.false_eq_true, ite_false]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]; omega
  · simp

lemma okE_entry (r m : ℕ) :
    okE (r % 3) (r % 5) (r % 7) (r % 11) (r % 13) (entry m) = resOK r m := by
  simp [okE, entry, resOK]

lemma typ3 (m : ℕ) : ((entry m).1 == 3) = (isP m && decide (17 ≤ m)) := by
  simp only [entry, typ]
  cases isP m <;> by_cases h : 17 ≤ m <;> by_cases h9 : 9 ≤ m <;> simp [h, h9]

lemma typ1 (r m : ℕ) (hm : m % 2 = 1) : ((entry m).1 == 1 && resOK r m) = goodB r m := by
  simp only [entry, typ, goodB]
  cases isP m <;> by_cases h : 17 ≤ m <;> by_cases h9 : 9 ≤ m <;> simp [h, h9, hm]

lemma typ2 (m : ℕ) : (2 ≤ (entry m).1) = (isP m = true) := by
  simp only [entry, typ]
  cases isP m <;> by_cases h : 17 ≤ m <;> by_cases h9 : 9 ≤ m <;> simp [h, h9]

lemma scan_sound (r : ℕ) : ∀ n m c i, m % 2 = 1 → m + 2 * n ≤ 1400 →
    scanE (r % 3) (r % 5) (r % 7) (r % 11) (r % 13) (gen m n) c i = true →
    ∀ k < n, isP (m + 2 * k) = true → resOK r (m + 2 * k) = true → 17 ≤ m + 2 * k →
      c + cntG r m (m + 2 * k) < i + cntP m (m + 2 * k) := by
  intro n
  induction n with
  | zero => intro m c i _ _ _ k hk; omega
  | succ n ih =>
    intro m c i hm hb h k hk hp hr h17
    simp only [gen, scanE, Bool.and_eq_true, okE_entry, typ3, typ1 r m hm, typ2] at h
    obtain ⟨h0, hrest⟩ := h
    rcases k with _ | k
    · simp only [Nat.mul_zero, Nat.add_zero] at hp hr h17 ⊢
      simp only [cntG, cntP, Finset.Ico_self, Finset.filter_empty, Finset.card_empty,
        Nat.add_zero]
      simp [hp, hr, h17] at h0
      exact h0
    · have := ih (m + 2) _ _ (by omega) (by omega) hrest k (by omega)
        (by rw [show m + 2 + 2 * k = m + 2 * (k + 1) by ring]; exact hp)
        (by rw [show m + 2 + 2 * k = m + 2 * (k + 1) by ring]; exact hr) (by omega)
      rw [split_G r hm (by omega), split_P hm (by omega) (by omega)]
      rw [show m + 2 + 2 * k = m + 2 * (k + 1) by ring] at this
      omega

def chkR (r : ℕ) : Bool := scanE (r % 3) (r % 5) (r % 7) (r % 11) (r % 13) T 0 0

/-- all residues `r ∈ [s, s + n)` pass the scan -/
def allScan (s : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chkR s && allScan (s + 1) n

lemma allScan_sound : ∀ n s, allScan s n = true → ∀ r, s ≤ r → r < s + n →
    chkR r = true := by
  intro n
  induction n with
  | zero => intro s _ r h1 h2; omega
  | succ n ih =>
    intro s h r h1 h2
    simp only [allScan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · subst e; exact h.1
    · exact ih (s + 1) h.2 r (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0 : allScan 0 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1 : allScan 1001 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2 : allScan 2002 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3 : allScan 3003 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s4 : allScan 4004 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5 : allScan 5005 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s6 : allScan 6006 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s7 : allScan 7007 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s8 : allScan 8008 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s9 : allScan 9009 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s10 : allScan 10010 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s11 : allScan 11011 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s12 : allScan 12012 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s13 : allScan 13013 1001 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s14 : allScan 14014 1001 = true := by decide +kernel

lemma scan_all (r : ℕ) (hr : r < 15015) : chkR r = true := by
  by_cases h0 : r < 1001
  · exact allScan_sound _ _ s0 r (by omega) (by omega)
  by_cases h1 : r < 2002
  · exact allScan_sound _ _ s1 r (by omega) (by omega)
  by_cases h2 : r < 3003
  · exact allScan_sound _ _ s2 r (by omega) (by omega)
  by_cases h3 : r < 4004
  · exact allScan_sound _ _ s3 r (by omega) (by omega)
  by_cases h4 : r < 5005
  · exact allScan_sound _ _ s4 r (by omega) (by omega)
  by_cases h5 : r < 6006
  · exact allScan_sound _ _ s5 r (by omega) (by omega)
  by_cases h6 : r < 7007
  · exact allScan_sound _ _ s6 r (by omega) (by omega)
  by_cases h7 : r < 8008
  · exact allScan_sound _ _ s7 r (by omega) (by omega)
  by_cases h8 : r < 9009
  · exact allScan_sound _ _ s8 r (by omega) (by omega)
  by_cases h9 : r < 10010
  · exact allScan_sound _ _ s9 r (by omega) (by omega)
  by_cases h10 : r < 11011
  · exact allScan_sound _ _ s10 r (by omega) (by omega)
  by_cases h11 : r < 12012
  · exact allScan_sound _ _ s11 r (by omega) (by omega)
  by_cases h12 : r < 13013
  · exact allScan_sound _ _ s12 r (by omega) (by omega)
  by_cases h13 : r < 14014
  · exact allScan_sound _ _ s13 r (by omega) (by omega)
  · exact allScan_sound _ _ s14 r (by omega) (by omega)

/-- the certificate: for every residue class and every compatible prime `17 ≤ p ≤ 1381` -/
theorem cert (r p : ℕ) (hr : r < 15015) (hp : p.Prime) (h17 : 17 ≤ p) (hP : p ≤ 1381)
    (hc : resOK r p = true) : cntG r 1 p < cntP 1 p := by
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have e : 1 + 2 * (p / 2) = p := by omega
  have h0 := scan_all r hr
  unfold chkR at h0
  rw [T_eq] at h0
  have := scan_sound r 691 1 0 0 rfl (by norm_num) h0 (p / 2) (by omega)
    (by rw [e]; exact (ptab_ok p (by omega)).mpr ⟨hp, by omega⟩) (by rw [e]; exact hc) (by omega)
  rw [e] at this
  omega

/-! ### The reduction -/

def D (N p : ℕ) : ℕ := ((Finset.Ioc (N - p) (N - 3)).filter Nat.Prime).card
def I (p : ℕ) : ℕ := ((Finset.range p).filter (fun q => q.Prime ∧ q ≠ 2)).card

lemma eq_of_mod {q l : ℕ} (hl : 2 ≤ l) (hd : q % l = 0) (hq : q.Prime) : q = l := by
  rcases hq.eq_one_or_self_of_dvd l (Nat.dvd_of_mod_eq_zero hd) with e | e <;> omega

lemma resOK_of {N x : ℕ} (hx : x ≤ N) (hq : (N - x).Prime) (h13 : 13 < N - x) :
    resOK (N % 15015) x = true := by
  simp only [resOK, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro heq
  · have := eq_of_mod (l := 3) (by norm_num) (by omega) hq; omega
  · have := eq_of_mod (l := 5) (by norm_num) (by omega) hq; omega
  · have := eq_of_mod (l := 7) (by norm_num) (by omega) hq; omega
  · have := eq_of_mod (l := 11) (by norm_num) (by omega) hq; omega
  · have := eq_of_mod (l := 13) (by norm_num) (by omega) hq; omega

/-- Theorem DI for `pmin(N) ∈ [5, 1381]` -/
theorem theoremDI (N p : ℕ) (he : N % 2 = 0) (hp : p.Prime) (hq : (N - p).Prime)
    (hmin : ∀ p' < p, p'.Prime → ¬ (N - p').Prime) (h5 : 5 ≤ p) (hP : p ≤ 1381) :
    D N p < I p := by
  have hq2 := hq.two_le
  have hpN : p ≤ N - p := by
    by_contra h
    push Not at h
    exact hmin (N - p) h hq (by rwa [show N - (N - p) = p by omega])
  have hpo : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  let G : Finset ℕ := (Finset.range p).filter (fun m => 9 ≤ m ∧ m % 2 = 1 ∧ ¬ m.Prime ∧
      (17 ≤ p → resOK (N % 15015) m = true))
  have hinj : D N p ≤ G.card := by
    unfold D
    apply Finset.card_le_card_of_injOn (fun q => N - q)
    · intro q hqm
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hqm
      obtain ⟨⟨h1, h2⟩, pq⟩ := hqm
      have hqo : q % 2 = 1 := (pq.eq_two_or_odd).resolve_left (by omega)
      have hmn : ¬ (N - q).Prime := by
        intro hm
        exact hmin (N - q) (by omega) hm (by rwa [show N - (N - q) = q by omega])
      simp only [G, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_, by omega, hmn, fun h17 => ?_⟩
      · by_contra h9
        have : N - q = 3 ∨ N - q = 5 ∨ N - q = 7 := by omega
        rcases this with e | e | e <;> rw [e] at hmn <;> norm_num at hmn
      · exact resOK_of (by omega) (by rwa [show N - (N - q) = q by omega]) (by omega)
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at ha hb
      simp only at hab
      omega
  by_cases h17 : 17 ≤ p
  · have hc : resOK (N % 15015) p = true := resOK_of (by omega) hq (by omega)
    have hcert := cert (N % 15015) p (Nat.mod_lt _ (by norm_num)) hp h17 hP hc
    have hG : G.card ≤ cntG (N % 15015) 1 p := by
      apply Finset.card_le_card
      intro m hm
      simp only [G, Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨hmp, h9, hmo, hmn, hres⟩ := hm
      simp only [Finset.mem_filter, Finset.mem_Ico, goodB, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true']
      refine ⟨⟨by omega, hmp⟩, ⟨⟨h9, hmo⟩, ?_⟩, hres h17⟩
      by_contra hc'
      simp only [Bool.not_eq_false] at hc'
      exact hmn ((ptab_ok m (by omega)).mp hc').1
    have hI : cntP 1 p = I p := by
      unfold cntP I
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, (ptab_ok m (by omega)).mp h3⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨by have := h3.1.two_le; omega, h2⟩, (ptab_ok m (by omega)).mpr h3⟩
    omega
  · have hG : G.card ≤
        ((Finset.range p).filter (fun m => 9 ≤ m ∧ m % 2 = 1 ∧ ¬ m.Prime)).card := by
      apply Finset.card_le_card
      intro m hm
      simp only [G, Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
    have small : ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ),
        ((Finset.range p).filter (fun m => 9 ≤ m ∧ m % 2 = 1 ∧ ¬ m.Prime)).card < I p := by
      unfold I; decide
    have hpS : p ∈ ({5, 7, 11, 13} : Finset ℕ) := by
      have : p < 17 := by omega
      interval_cases p <;> simp_all <;> norm_num at hp
    have := small p hpS
    omega

end V22Q_DI

#print axioms V22Q_DI.theoremDI
