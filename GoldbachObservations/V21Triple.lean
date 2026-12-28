import Mathlib

/-!
# v21 run (28 Dec 2026), observer O11: balanced triples `N - p, p, N + p`

`T(N)` counts primes `p < N` with `N - p` and `N + p` both prime. If `3 ∤ N`, the only candidates are
`p = 3` and `p = N - 3`, so `T(N) ≤ 2`, with equality exactly when `N - 3`, `N + 3` and `2N - 3` are
all prime. (Blind check: BP11.)
-/

namespace GoldbachObservations.V21Triple

open Finset

/-- The primes `p < N` with `N - p` and `N + p` both prime. -/
def Tset (N : ℕ) : Finset ℕ :=
  (range N).filter (fun p => p.Prime ∧ (N - p).Prime ∧ (N + p).Prime)

lemma prime_of_three_dvd {q : ℕ} (hq : q.Prime) (h : 3 ∣ q) : q = 3 :=
  ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by norm_num)).symm

theorem T_subset (N : ℕ) (h3 : ¬ 3 ∣ N) : Tset N ⊆ {3, N - 3} := by
  intro p hp
  simp only [Tset, mem_filter, mem_range] at hp
  obtain ⟨hlt, hp, hNp, hNq⟩ := hp
  simp only [mem_insert, mem_singleton]
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  right
  have hpm : p % 3 ≠ 0 := by
    intro h; exact hp3 (prime_of_three_dvd hp (Nat.dvd_of_mod_eq_zero h))
  have hNm : N % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have h2 := hp.two_le
  have hsplit : (N - p) % 3 = 0 ∨ (N + p) % 3 = 0 := by
    have e : N = p + (N - p) := by omega
    have hp' : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hN' : N % 3 = 1 ∨ N % 3 = 2 := by omega
    rcases hp' with hp' | hp' <;> rcases hN' with hN' | hN' <;> omega
  rcases hsplit with h | h
  · have := prime_of_three_dvd hNp (Nat.dvd_of_mod_eq_zero h); omega
  · have := prime_of_three_dvd hNq (Nat.dvd_of_mod_eq_zero h); omega

theorem T_le_two (N : ℕ) (h3 : ¬ 3 ∣ N) : (Tset N).card ≤ 2 :=
  (card_le_card (T_subset N h3)).trans (card_insert_le _ _)

theorem T_eq_two_iff (N : ℕ) (h3 : ¬ 3 ∣ N) :
    (Tset N).card = 2 ↔ (N - 3).Prime ∧ (N + 3).Prime ∧ (2 * N - 3).Prime := by
  constructor
  · intro hc
    have hne : (3 : ℕ) ≠ N - 3 := by
      intro h
      have : ({3, N - 3} : Finset ℕ).card ≤ 1 := by rw [← h]; simp
      have := card_le_card (T_subset N h3); omega
    have heq : Tset N = {3, N - 3} := eq_of_subset_of_card_le (T_subset N h3)
      (by rw [hc, card_pair hne])
    have h3m : (3 : ℕ) ∈ Tset N := by rw [heq]; simp
    have hNm : N - 3 ∈ Tset N := by rw [heq]; simp
    simp only [Tset, mem_filter, mem_range] at h3m hNm
    refine ⟨h3m.2.2.1, h3m.2.2.2, ?_⟩
    have : N + (N - 3) = 2 * N - 3 := by omega
    rw [← this]; exact hNm.2.2.2
  · rintro ⟨h1, h2, h4⟩
    have hN : 5 ≤ N := by have := h1.two_le; omega
    have hne : (3 : ℕ) ≠ N - 3 := by intro h; apply h3; omega
    have hsub : ({3, N - 3} : Finset ℕ) ⊆ Tset N := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [Tset, mem_filter, mem_range]
      rcases hx with rfl | rfl
      · exact ⟨by omega, Nat.prime_three, h1, h2⟩
      · refine ⟨by omega, h1, ?_, ?_⟩
        · rw [show N - (N - 3) = 3 by omega]; exact Nat.prime_three
        · rw [show N + (N - 3) = 2 * N - 3 by omega]; exact h4
    have := card_le_card hsub
    rw [card_pair hne] at this
    exact le_antisymm (T_le_two N h3) this

end GoldbachObservations.V21Triple
