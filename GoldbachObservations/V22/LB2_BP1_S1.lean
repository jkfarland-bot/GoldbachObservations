import Mathlib

namespace V22_LB2_BP1_S1


namespace LB2_BP1_S1

/-! LB-2 (Lean bench): BP1 S1 sharpened (proof/BP1/PROOFS.md S1, Theorem 1).
(a) if 3 ∤ n then every prime d with n - d and n + d prime lies in {3, n - 3} (any parity of n);
(b) if n is odd then every such d equals 2.  Natural subtraction: n - d prime forces d < n.
Not for circulation: J.S. decides. -/

theorem prime_of_dvd_eq {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (h : p ∣ q) : q = p :=
  ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.one_lt.ne').symm

/-- BP1 S1 (a), sharpened: 3 ∤ n, d, n - d, n + d prime ⇒ d ∈ {3, n - 3}. -/
theorem BP1_S1_a (n d : ℕ) (h3 : ¬ 3 ∣ n) (hd : d.Prime) (h1 : (n - d).Prime) (h2 : (n + d).Prime) :
    d = 3 ∨ d = n - 3 := by
  have hlt : d < n := by
    by_contra h
    rw [show n - d = 0 by omega] at h1
    exact Nat.not_prime_zero h1
  have hd2 := hd.two_le
  have h12 := h1.two_le
  by_cases hd3 : 3 ∣ d
  · exact Or.inl (prime_of_dvd_eq hd Nat.prime_three hd3)
  · right
    have : 3 ∣ (n - d) ∨ 3 ∣ (n + d) := by
      have hd' : d % 3 = 1 ∨ d % 3 = 2 := by omega
      have hn' : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hd' with hd' | hd' <;> rcases hn' with hn' | hn' <;> omega
    rcases this with h | h
    · have := prime_of_dvd_eq h1 Nat.prime_three h; omega
    · have := prime_of_dvd_eq h2 Nat.prime_three h; omega

/-- BP1 S1 (b): n odd, d, n - d, n + d prime ⇒ d = 2. -/
theorem BP1_S1_b (n d : ℕ) (hn : n % 2 = 1) (hd : d.Prime) (h1 : (n - d).Prime) (h2 : (n + d).Prime) :
    d = 2 := by
  have hlt : d < n := by
    by_contra h
    rw [show n - d = 0 by omega] at h1
    exact Nat.not_prime_zero h1
  have hd2 := hd.two_le
  have h12 := h1.two_le
  by_contra hne
  have hodd : ¬ 2 ∣ d := fun h => hne (prime_of_dvd_eq hd Nat.prime_two h)
  have := prime_of_dvd_eq h2 Nat.prime_two (by omega)
  omega

/-- combined set form: for 3 ∤ n the admissible set is contained in {3, n - 3}. -/
theorem BP1_S1_set (n : ℕ) (h3 : ¬ 3 ∣ n) :
    (Finset.range n).filter (fun d => d.Prime ∧ (n - d).Prime ∧ (n + d).Prime) ⊆ {3, n - 3} := by
  intro d hd
  simp only [Finset.mem_filter, Finset.mem_range] at hd
  rcases BP1_S1_a n d h3 hd.2.1 hd.2.2.1 hd.2.2.2 with h | h <;> simp [h]

/-- the hypothesis "d prime" cannot be dropped: n = 4, d = 1. -/
example : ¬ 3 ∣ 4 ∧ (4 - 1).Prime ∧ (4 + 1).Prime ∧ ¬ (1 = 3 ∨ 1 = 4 - 3 + 2) := by norm_num



end LB2_BP1_S1


end V22_LB2_BP1_S1
