import Mathlib

/-!
# v20 run (27 Dec 2026), lane T4: Theorem 5d (i), the run bound

For any `±1` sequence `c`, put `D(Y) = Σ_{n<Y} (-1)^n c(n)` and let `S(Y)` count the indices
`n < Y - 1` with `c(n) = c(n+1)`. Then `|D(Y)| ≤ Y - S(Y)` (the number of maximal constant runs
of `c(0), …, c(Y-1)`). Lane T4 applies it to `c(n) = χ₋₄(p_n)`; the statement is order-only and
holds for every `±1` sequence (blind prover BP35 upheld it).
-/

namespace GoldbachObservations.Run5d

/-- The alternating sum `D(Y) = Σ_{n<Y} (-1)^n c(n)`. -/
def D (c : ℕ → ℤ) (Y : ℕ) : ℤ := ∑ n ∈ Finset.range Y, (-1) ^ n * c n

/-- `S(m+1)`: the number of `n < m` with `c n = c (n+1)`. -/
def S (c : ℕ → ℤ) (m : ℕ) : ℕ := ((Finset.range m).filter (fun n => c n = c (n + 1))).card

lemma S_succ (c : ℕ → ℤ) (m : ℕ) :
    S c (m + 1) = S c m + if c m = c (m + 1) then 1 else 0 := by
  unfold S
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- The invariant behind Theorem 5d: with `T = (-1)^m c(m)` the last signed term,
either `|D| ≤ K - 1` or `|D - T| ≤ K - 1`, where `K = (m+1) - S(m+1)`. -/
lemma invariant (c : ℕ → ℤ) (hc : ∀ n, c n = 1 ∨ c n = -1) (m : ℕ) :
    |D c (m + 1)| ≤ (m : ℤ) - S c m ∨
      |D c (m + 1) - (-1) ^ m * c m| ≤ (m : ℤ) - S c m := by
  induction m with
  | zero => right; simp [D, S]
  | succ m ih =>
    have hD : D c (m + 2) = D c (m + 1) + (-1) ^ (m + 1) * c (m + 1) := by
      simp [D, Finset.sum_range_succ]
    rw [S_succ]
    rcases hc m with h1 | h1 <;> rcases hc (m + 1) with h2 | h2
    all_goals
      simp only [h1, h2] at ih ⊢
      rw [hD, h2]
      simp only [pow_succ]
      push_cast
      rcases neg_one_pow_eq_or ℤ m with hp | hp <;> rw [hp] at ih ⊢ <;> norm_num at ih ⊢
    all_goals
      rcases ih with ih | ih
    all_goals
      first
      | (left; rw [abs_le] at ih ⊢; constructor <;> linarith [ih.1, ih.2])
      | (right; rw [abs_le] at ih ⊢; constructor <;> linarith [ih.1, ih.2])

/-- **Theorem 5d (i).** For every `±1` sequence and every `Y ≥ 1`,
`|D(Y)| ≤ Y - S(Y)`, the number of maximal constant runs among `c(0), …, c(Y-1)`. -/
theorem abs_D_le (c : ℕ → ℤ) (hc : ∀ n, c n = 1 ∨ c n = -1) (m : ℕ) :
    |D c (m + 1)| ≤ ((m + 1 : ℕ) : ℤ) - S c m := by
  have hT : |(-1 : ℤ) ^ m * c m| = 1 := by
    rcases hc m with h | h <;> simp [h]
  rcases invariant c hc m with h | h
  · push_cast; linarith
  · have := abs_sub_abs_le_abs_sub (D c (m + 1)) ((-1) ^ m * c m)
    push_cast; linarith

/-- The bound is sharp: for `c(n) = (-1)^n` there are no equal neighbours and `D(Y) = Y`. -/
example (m : ℕ) : D (fun n => (-1) ^ n) (m + 1) = m + 1 := by
  simp only [D, ← pow_add, ← two_mul, pow_mul]
  simp

end GoldbachObservations.Run5d
