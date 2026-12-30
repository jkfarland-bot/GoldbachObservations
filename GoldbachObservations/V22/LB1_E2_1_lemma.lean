import Mathlib

namespace V22_LB1_E2_1_lemma


namespace LB1_E2_1_lemma

/-! LB-1: E2-1's lemma (lanes/E2/E2-1/OBS.md O5), in general.
a(n) = #{d prime : n - d, n + d prime}.  (Natural subtraction: if d ≥ n then n - d = 0 is not prime,
so every such d is < n and the count over `Finset.range n` is the full count; see `E2_1_lt`.) -/

def a (n : ℕ) : ℕ := ((Finset.range n).filter (fun d => d.Prime ∧ (n - d).Prime ∧ (n + d).Prime)).card

theorem E2_1_lt (n d : ℕ) (h1 : (n - d).Prime) : d < n := by
  by_contra h
  have : n - d = 0 := by omega
  rw [this] at h1
  exact Nat.not_prime_zero h1

theorem E2_1_mem (n d : ℕ) (h6 : ¬ 6 ∣ n) (hd : d.Prime) (h1 : (n - d).Prime) (h2 : (n + d).Prime) :
    (n % 2 = 1 ∧ d = 2) ∨ (n % 2 = 0 ∧ (d = 3 ∨ d = n - 3)) := by
  have hlt := E2_1_lt n d h1
  have p3 : ∀ q, q.Prime → q % 3 = 0 → q = 3 := fun q hq hm =>
    ((hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm)).resolve_left (by norm_num)).symm
  have p2 : ∀ q, q.Prime → q % 2 = 0 → q = 2 := fun q hq hm =>
    ((hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hm)).resolve_left (by norm_num)).symm
  have d2 := hd.two_le
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · right
    refine ⟨hn, ?_⟩
    have hdodd : d % 2 = 1 := by
      by_contra h
      have hd2 := p2 d hd (by omega)
      subst hd2
      have e1 := p2 (n - 2) h1 (by omega)
      have e2 := p2 (n + 2) h2 (by omega)
      omega
    by_cases h3 : d % 3 = 0
    · exact Or.inl (p3 d hd h3)
    · right
      have hn3 : n % 3 ≠ 0 := by omega
      have hcase : (n - d) % 3 = 0 ∨ (n + d) % 3 = 0 := by
        have hd3 : d % 3 = 1 ∨ d % 3 = 2 := by omega
        have hn3' : n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hd3 with hd3 | hd3 <;> rcases hn3' with hn3' | hn3' <;> omega
      rcases hcase with h | h
      · have := p3 _ h1 h; omega
      · have := p3 _ h2 h; omega
  · left
    refine ⟨hn, ?_⟩
    by_contra hne
    have hdo : d % 2 = 1 := by
      by_contra h
      exact hne (p2 d hd (by omega))
    have := p2 (n + d) h2 (by omega)
    omega

/-- E2-1 lemma: if 6 does not divide n then a(n) ≤ 2. -/
theorem E2_1_a_le_two (n : ℕ) (h6 : ¬ 6 ∣ n) : a n ≤ 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · calc a n ≤ ({3, n - 3} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_range] at hd
          rcases E2_1_mem n d h6 hd.2.1 hd.2.2.1 hd.2.2.2 with h | h
          · omega
          · rcases h.2 with h' | h' <;> simp [h']
      _ ≤ 2 := Finset.card_le_two
  · calc a n ≤ ({2} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_range] at hd
          rcases E2_1_mem n d h6 hd.2.1 hd.2.2.1 hd.2.2.2 with h | h
          · simp [h.2]
          · omega
      _ ≤ 2 := by simp

/-- sharper odd case: n odd ⇒ a(n) ≤ 1. -/
theorem E2_1_a_le_one_of_odd (n : ℕ) (hn : n % 2 = 1) : a n ≤ 1 := by
  have h6 : ¬ 6 ∣ n := by omega
  calc a n ≤ ({2} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_range] at hd
        rcases E2_1_mem n d h6 hd.2.1 hd.2.2.1 hd.2.2.2 with h | h
        · simp [h.2]
        · omega
    _ = 1 := by simp



end LB1_E2_1_lemma


end V22_LB1_E2_1_lemma
