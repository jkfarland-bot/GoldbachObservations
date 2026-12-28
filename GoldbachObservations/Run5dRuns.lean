import Mathlib
import GoldbachObservations.Run5d

/-!
# v20 run (27 Dec 2026), lane T4: Theorem 5d (i), the odd-run form

Split `c(0), …, c(m)` into maximal constant runs. A run of even length contributes `0` to
`D = Σ (-1)^n c(n)`, and a run of odd length contributes `±1`. So `|D(m+1)| ≤ R_odd(m)`, the
number of odd-length runs. This sharpens `Run5d.abs_D_le`, which uses all runs.

The runs are tracked by scanning:
* `L m` is the length of the run that contains `c m`;
* `Ccl m` is the number of odd-length runs already closed before that run;
* `R_odd m = Ccl m + (L m mod 2)`.
-/

namespace GoldbachObservations.Run5d

/-- Length of the run that contains `c m`. -/
def L (c : ℕ → ℤ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => if c (m + 1) = c m then L c m + 1 else 1

/-- Number of closed odd-length runs among `c 0, …, c m`. -/
def Ccl (c : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => Ccl c m + if c (m + 1) ≠ c m ∧ L c m % 2 = 1 then 1 else 0

/-- Number of odd-length maximal runs of `c 0, …, c m`. -/
def Rodd (c : ℕ → ℤ) (m : ℕ) : ℕ := Ccl c m + L c m % 2

lemma run_invariant (c : ℕ → ℤ) (hc : ∀ n, c n = 1 ∨ c n = -1) (m : ℕ) :
    ∃ E : ℤ, |E| ≤ Ccl c m ∧
      D c (m + 1) = E + if L c m % 2 = 1 then (-1) ^ m * c m else 0 := by
  induction m with
  | zero => exact ⟨0, by simp [Ccl], by simp [D, L]⟩
  | succ m ih =>
    obtain ⟨E, hE, hD⟩ := ih
    have hD' : D c (m + 2) = D c (m + 1) + (-1) ^ (m + 1) * c (m + 1) := by
      simp [D, Finset.sum_range_succ]
    have hcm : |c m| = 1 := by rcases hc m with h | h <;> simp [h]
    by_cases hs : c (m + 1) = c m
    · simp only [L, Ccl, hs, ite_true, ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
      refine ⟨E, hE, ?_⟩
      rw [hD', hD, pow_succ, hs]
      rcases Nat.mod_two_eq_zero_or_one (L c m) with h | h
      · simp [h, Nat.succ_mod_two_eq_one_iff.2 h]
      · have h' : (L c m + 1) % 2 = 0 := by omega
        simp only [h, ite_true, h', show (0 : ℕ) ≠ 1 by omega, ite_false]
        ring
    · simp only [L, Ccl, hs, ite_false, ne_eq, not_false_eq_true, true_and]
      refine ⟨E + if L c m % 2 = 1 then (-1) ^ m * c m else 0, ?_, ?_⟩
      · split_ifs with h
        · push_cast
          calc |E + (-1) ^ m * c m| ≤ |E| + |(-1) ^ m * c m| := abs_add_le _ _
            _ ≤ Ccl c m + 1 := by rw [abs_mul, hcm]; simp; linarith
        · simpa using hE
      · rw [hD', hD]; simp

/-- **Theorem 5d (i), odd-run form.** For every `±1` sequence, `|Σ_{n ≤ m} (-1)^n c(n)|` is at
most the number of odd-length maximal constant runs of `c 0, …, c m`. -/
theorem abs_D_le_Rodd (c : ℕ → ℤ) (hc : ∀ n, c n = 1 ∨ c n = -1) (m : ℕ) :
    |D c (m + 1)| ≤ Rodd c m := by
  obtain ⟨E, hE, hD⟩ := run_invariant c hc m
  have hcm : |c m| = 1 := by rcases hc m with h | h <;> simp [h]
  rw [hD, Rodd]
  push_cast
  split_ifs with h
  · calc |E + (-1) ^ m * c m| ≤ |E| + |(-1) ^ m * c m| := abs_add_le _ _
      _ ≤ Ccl c m + (L c m % 2 : ℕ) := by rw [abs_mul, hcm, h]; simp; linarith
  · have : ((L c m : ℤ) % 2) = 0 := by exact_mod_cast (by omega : L c m % 2 = 0)
    rw [this]; simpa using hE

/-- Sharpness: for `c n = (-1)^n` (every run has length 1), `D(m+1) = m + 1 = R_odd(m)`. -/
example (m : ℕ) : D (fun n => (-1) ^ n) (m + 1) = m + 1 := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    rw [D, Finset.sum_range_succ, ← D, ih, ← pow_add, ← two_mul, pow_mul]; simp

end GoldbachObservations.Run5d
