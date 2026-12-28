import Mathlib

/-!
# v20 run (27 Dec 2026), lane T2: Theorem H2, upper bound

`g₂(3, l) ≤ 3l - 5`: every `3l - 4` reals contain a 3-point 2-cup or an `l`-point 2-cap.
(The matching construction, `3l - 5` reals with neither, is blind prover BP24's; it is in
`TwoCupH2Lower.lean`.) A 3-point 2-cup is `a < b < c` with `c - b ≥ 2 (b - a)`; a 2-cap is a chain in
which every consecutive triple `A < B < C` has `B - A ≥ 2 (C - B)`.

With `l = k + 2` and the points `x 0 < ⋯ < x (3k+1)`, if no triple `(x i, x (i+1), x (3k+1))` is a
2-cup then the tails `c - x i` (with `c = x (3k+1)`) grow by a factor `> 3/2` per step, so by more
than `3` every three steps, and `x 0, x 3, …, x (3k), x (3k+1)` is a `(k+2)`-point 2-cap.
-/

namespace GoldbachObservations.TwoCupH2

/-- An `n`-point 2-cap. -/
def Cap (g : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i, i + 1 < n → g i < g (i + 1)) ∧
    (∀ i, i + 2 < n → 2 * (g (i + 2) - g (i + 1)) ≤ g (i + 1) - g i)

theorem upper (k : ℕ) (x : ℕ → ℝ) (hx : ∀ i, i < 3 * k + 1 → x i < x (i + 1)) :
    (∃ i j l, i < j ∧ j < l ∧ l ≤ 3 * k + 1 ∧ 2 * (x j - x i) ≤ x l - x j) ∨
    Cap (fun i => if i ≤ k then x (3 * i) else x (3 * k + 1)) (k + 2) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hno, hcap⟩ := hcon
  apply hcap
  set c := x (3 * k + 1) with hc
  have mono : ∀ i, i ≤ 3 * k + 1 → x i ≤ c := by
    intro i hi
    induction h : 3 * k + 1 - i generalizing i with
    | zero => rw [show i = 3 * k + 1 by omega]
    | succ d ih => exact (hx i (by omega)).le.trans (ih (i + 1) (by omega) (by omega))
  -- one step: the tail grows by a factor > 3/2
  have step : ∀ i, i + 1 ≤ 3 * k → 3 * (c - x (i + 1)) ≤ 2 * (c - x i) := by
    intro i hi
    have := hno i (i + 1) (3 * k + 1) (by omega) (by omega) le_rfl
    linarith
  have three : ∀ j, j + 1 ≤ k → 3 * (c - x (3 * j + 3)) ≤ c - x (3 * j) := by
    intro j hj
    have s1 := step (3 * j) (by omega)
    have s2 := step (3 * j + 1) (by omega)
    have s3 := step (3 * j + 2) (by omega)
    have m3 := mono (3 * j + 3) (by omega)
    have e1 : 3 * j + 1 + 1 = 3 * j + 2 := by omega
    have e2 : 3 * j + 2 + 1 = 3 * j + 3 := by omega
    rw [e1] at s2; rw [e2] at s3
    nlinarith
  constructor
  · intro i hi
    by_cases h1 : i + 1 ≤ k
    · simp only [show i ≤ k by omega, h1, ite_true]
      have e : 3 * (i + 1) = 3 * i + 1 + 1 + 1 := by ring
      rw [e]
      exact ((hx _ (by omega)).trans (hx _ (by omega))).trans (hx _ (by omega))
    · have : i = k := by omega
      subst this
      simp only [le_refl, ite_true, show ¬ i + 1 ≤ i by omega, ite_false]
      exact hx _ (by omega)
  · intro i hi
    have t := three i (by omega)
    have e : 3 * (i + 1) = 3 * i + 3 := by ring
    by_cases h2 : i + 2 ≤ k
    · simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, h2, ite_true]
      rw [e]
      have m := mono (3 * (i + 2)) (by omega)
      linarith
    · simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, h2, ite_true, ite_false]
      rw [e]
      linarith

end GoldbachObservations.TwoCupH2
