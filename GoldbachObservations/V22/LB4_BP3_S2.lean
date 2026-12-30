import Mathlib

namespace V22_LB4_BP3_S2

/-! LB-4 (Lean bench): BP3 S2 in its general form (Omega(N-p) ≥ k ⇒ N - p ≥ l(N)^k, every k), with
l(N) = least odd prime not dividing N defined concretely, plus the necessity example (p | N: N = 30, p = 3).
LB-2's LB2.E1_7_lemma1 is the case k = 3 with an arbitrary threshold l; this file is the k-general form.
Not for circulation: J.S. decides. -/

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace LB4S2

/-- general k, arbitrary threshold l: every odd prime below l divides N -/
theorem S2_general (p N l k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p < N) (hndvd : ¬ p ∣ N)
    (hN : N % 2 = 0) (hl : ∀ q, q.Prime → q ≠ 2 → q < l → q ∣ N) (hΩ : k ≤ Ω (N - p)) :
    l ^ k ≤ N - p := by
  have hpo : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h' | h'
    · exact absurd ((hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h')).resolve_left
        (by norm_num)).symm hp2
    · exact h'
  set m := N - p with hm
  have hm0 : m ≠ 0 := by omega
  have hmo : m % 2 = 1 := by omega
  have hge : ∀ q ∈ m.primeFactorsList, l ≤ q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    have hqm := Nat.dvd_of_mem_primeFactorsList hq
    by_contra hlt
    push Not at hlt
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact absurd (Nat.mod_eq_zero_of_dvd hqm) (by omega)
    have hqN := hl q hqp hq2 hlt
    have hqp' : q ∣ p := by
      have : p = N - m := by omega
      rw [this]; exact Nat.dvd_sub hqN hqm
    have := (Nat.prime_dvd_prime_iff_eq hqp hp).1 hqp'
    subst this
    exact hndvd hqN
  have hprod : l ^ m.primeFactorsList.length ≤ m := by
    have := List.pow_length_le_prod m.primeFactorsList l hge
    rwa [Nat.prod_primeFactorsList hm0] at this
  rw [← cardFactors_apply] at hprod
  rcases Nat.eq_zero_or_pos l with hl0 | hl0
  · subst hl0
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp; omega
    · rw [zero_pow (by omega)]; exact Nat.zero_le _
  · exact le_trans (Nat.pow_le_pow_right hl0 hΩ) hprod

/-- there is an odd prime not dividing N (N ≠ 0) -/
lemma exists_l (N : ℕ) (hN : N ≠ 0) : ∃ q, q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ N := by
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (N + 3)
  refine ⟨q, hq, by omega, fun h => ?_⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h
  omega

open Classical in
/-- l(N) = least odd prime not dividing N -/
noncomputable def lN (N : ℕ) (hN : N ≠ 0) : ℕ := Nat.find (exists_l N hN)

/-- **BP3 S2 (general form).** N even, N ≠ 0, p odd prime, p < N, p ∤ N, Ω(N-p) ≥ k ⇒ N - p ≥ l(N)^k. -/
theorem S2 (p N k : ℕ) (hN0 : N ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p < N) (hndvd : ¬ p ∣ N)
    (hN : N % 2 = 0) (hΩ : k ≤ Ω (N - p)) : lN N hN0 ^ k ≤ N - p := by
  classical
  apply S2_general p N (lN N hN0) k hp hp2 hpN hndvd hN _ hΩ
  intro q hq hq2 hlt
  by_contra hd
  exact Nat.find_min (exists_l N hN0) hlt ⟨hq, hq2, hd⟩

/-- BP3 S2 as stated (k = 3) -/
theorem S2_k3 (p N : ℕ) (hN0 : N ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p < N) (hndvd : ¬ p ∣ N)
    (hN : N % 2 = 0) (hΩ : 3 ≤ Ω (N - p)) : lN N hN0 ^ 3 ≤ N - p := S2 p N 3 hN0 hp hp2 hpN hndvd hN hΩ

lemma l30 : lN 30 (by norm_num) = 7 := by
  classical
  unfold lN
  rw [Nat.find_eq_iff]
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, fun n hn ⟨h1, h2, h3⟩ => ?_⟩
  interval_cases n <;> simp_all <;> norm_num at *

/-- the hypothesis p ∤ N is necessary: N = 30, p = 3, N - p = 27 = 3³, Ω = 3, but 27 < l(30)³ = 343 -/
theorem S2_necessity : Ω (30 - 3) = 3 ∧ ¬ (lN 30 (by norm_num) ^ 3 ≤ 30 - 3) := by
  refine ⟨?_, by rw [l30]; norm_num⟩
  rw [show 30 - 3 = 3 ^ 3 by norm_num, cardFactors_apply_prime_pow Nat.prime_three]

end LB4S2



end V22_LB4_BP3_S2
