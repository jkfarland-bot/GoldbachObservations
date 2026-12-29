import Mathlib

/-!
# v21 run (28 Dec 2026), lane K5: Prop K5-C (a conditional chain)

`r` a natural-valued function on even `N`, `e(N) = inf_{even M > N} r(M)`. If for all even `N ≥ N₁`
`h(N) > 0`, `κ x(N) < 1` and `r(N) ≥ h(N) e(N) (1 - κ x(N))`, then every even `N₀ ≥ N₁` with
`r(N₀) = 0` has an even `M > N₀` with `r(M) = 0`: the zeros above `N₁` are none or infinitely many.
(Blind check: BP14. Logic only.)
-/

namespace GoldbachObservations.V21K5C

theorem K5C (r : ℕ → ℕ) (h x : ℕ → ℝ) (κ : ℝ) (N₁ : ℕ) (e : ℕ → ℕ)
    (he : ∀ N, e N = sInf {v | ∃ M, N < M ∧ Even M ∧ r M = v})
    (hyp : ∀ N, N₁ ≤ N → Even N → 0 < h N ∧ κ * x N < 1 ∧ h N * e N * (1 - κ * x N) ≤ r N) :
    ∀ N₀, N₁ ≤ N₀ → Even N₀ → r N₀ = 0 → ∃ M, N₀ < M ∧ Even M ∧ r M = 0 := by
  intro N₀ hN₀ hE h0
  by_contra hno
  push Not at hno
  have hne : ({v | ∃ M, N₀ < M ∧ Even M ∧ r M = v} : Set ℕ).Nonempty :=
    ⟨r (N₀ + 2), N₀ + 2, by omega, hE.add even_two, rfl⟩
  obtain ⟨M, hM, hME, hMv⟩ := Nat.sInf_mem hne
  have hepos : 0 < e N₀ := by
    rw [he]; rw [← hMv]; exact Nat.pos_of_ne_zero (hno M hM hME)
  obtain ⟨hh, hk, hr⟩ := hyp N₀ hN₀ hE
  rw [h0] at hr
  have : (0 : ℝ) < h N₀ * e N₀ * (1 - κ * x N₀) := by
    have : (0 : ℝ) < e N₀ := by exact_mod_cast hepos
    have : (0 : ℝ) < 1 - κ * x N₀ := by linarith
    positivity
  push_cast at hr
  linarith

/-- The zeros of `r` above `N₁` are none or infinitely many. -/
theorem K5C_infinite (r : ℕ → ℕ) (h x : ℕ → ℝ) (κ : ℝ) (N₁ : ℕ) (e : ℕ → ℕ)
    (he : ∀ N, e N = sInf {v | ∃ M, N < M ∧ Even M ∧ r M = v})
    (hyp : ∀ N, N₁ ≤ N → Even N → 0 < h N ∧ κ * x N < 1 ∧ h N * e N * (1 - κ * x N) ≤ r N)
    (N₀ : ℕ) (hN₀ : N₁ ≤ N₀) (hE : Even N₀) (h0 : r N₀ = 0) :
    {M | N₁ ≤ M ∧ Even M ∧ r M = 0}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  -- climb from N₀ past B
  have climb : ∀ n : ℕ, ∃ M, N₀ + n ≤ M ∧ N₁ ≤ M ∧ Even M ∧ r M = 0 := by
    intro n
    induction n with
    | zero => exact ⟨N₀, by omega, hN₀, hE, h0⟩
    | succ n ih =>
      obtain ⟨M, h1, h2, h3, h4⟩ := ih
      obtain ⟨M', hM', hE', h0'⟩ := K5C r h x κ N₁ e he hyp M h2 h3 h4
      exact ⟨M', by omega, by omega, hE', h0'⟩
  obtain ⟨M, h1, h2, h3, h4⟩ := climb (B + 1)
  have := hB ⟨h2, h3, h4⟩
  omega

end GoldbachObservations.V21K5C
