import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! LB-14, v22 run15h_1229. Not for circulation: J.S. decides.
QH6 THEOREM RM-SHAPE as a general Lean theorem.
P' is any number such that every prime q > P has q ≥ P' (e.g. the next prime after P).
For 3 ≤ N < 2 P'^2: N has a prime p with N/2 < p < N and gcd(N - p, P#) = 1
iff N - 1 is prime or N = q + p with primes P < q < p. -/

namespace LB14

/-- A prime q divides P# iff q ≤ P. -/
theorem prime_dvd_primorial_iff {q P : ℕ} (hq : q.Prime) : q ∣ primorial P ↔ q ≤ P := by
  constructor
  · intro h
    have hm : q ∈ (primorial P).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, h, primorial_ne_zero P⟩
    rw [primeFactors_primorial] at hm
    exact (Nat.mem_primesLE.mp hm).1
  · intro h
    rw [primorial_eq_prod_primesLE]
    exact Finset.dvd_prod_of_mem (fun p => p) (Nat.mem_primesLE.mpr ⟨h, hq⟩)

/-- Core of RM-SHAPE: 0 < m < P'^2 and gcd(m, P#) = 1 force m = 1 or m prime. -/
theorem rm_core {P P' m : ℕ} (hP' : ∀ q, q.Prime → P < q → P' ≤ q) (hm0 : 0 < m)
    (hm : m < P' ^ 2) (hc : Nat.Coprime m (primorial P)) : m = 1 ∨ m.Prime := by
  by_cases h1 : m = 1
  · exact Or.inl h1
  right
  by_contra hnp
  have hq : (Nat.minFac m).Prime := Nat.minFac_prime h1
  have hqP : P < Nat.minFac m := by
    by_contra hle
    push_neg at hle
    have h2 : Nat.minFac m ∣ primorial P := (prime_dvd_primorial_iff hq).mpr hle
    have h3 : Nat.minFac m ∣ Nat.gcd m (primorial P) := Nat.dvd_gcd (Nat.minFac_dvd m) h2
    rw [hc.gcd_eq_one] at h3
    exact hq.one_lt.ne' (Nat.dvd_one.mp h3)
  have h4 := hP' _ hq hqP
  have h5 := Nat.minFac_sq_le_self hm0 hnp
  have h6 : P' ^ 2 ≤ Nat.minFac m ^ 2 := Nat.pow_le_pow_left h4 2
  omega

/-- QH6 THEOREM RM-SHAPE (general P, any N with 3 ≤ N < 2 P'^2). -/
theorem rm_shape {P P' N : ℕ} (hP' : ∀ q, q.Prime → P < q → P' ≤ q) (h3 : 3 ≤ N)
    (hN : N < 2 * P' ^ 2) :
    (∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) (primorial P)) ↔
      ((N - 1).Prime ∨ ∃ q p, q.Prime ∧ p.Prime ∧ q + p = N ∧ q < p ∧ P < q) := by
  constructor
  · rintro ⟨p, hp, h2p, hpN, hc⟩
    have hlt : N - p < P' ^ 2 := by
      generalize P' ^ 2 = S at hN ⊢
      omega
    rcases rm_core hP' (by omega) hlt hc with h | h
    · left
      have e : N - 1 = p := by omega
      rw [e]; exact hp
    · right
      refine ⟨N - p, p, h, hp, by omega, by omega, ?_⟩
      by_contra hle
      push_neg at hle
      exact ((Nat.Prime.coprime_iff_not_dvd h).mp hc) ((prime_dvd_primorial_iff h).mpr hle)
  · rintro (h | ⟨q, p, hq, hp, hqp, hlt, hPq⟩)
    · refine ⟨N - 1, h, by omega, by omega, ?_⟩
      have e : N - (N - 1) = 1 := by omega
      rw [e]; exact Nat.coprime_one_left _
    · have hq2 := hq.two_le
      refine ⟨p, hp, by omega, by omega, ?_⟩
      have e : N - p = q := by omega
      rw [e]
      exact (Nat.Prime.coprime_iff_not_dvd hq).mpr
        (fun hd => by have := (prime_dvd_primorial_iff hq).mp hd; omega)

/-- Instance P = 53, P' = 59 (E1-19's modulus 53#): for 3 ≤ N < 6962. -/
theorem rm_shape_53 {N : ℕ} (h3 : 3 ≤ N) (hN : N < 6962) :
    (∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) (primorial 53)) ↔
      ((N - 1).Prime ∨ ∃ q p, q.Prime ∧ p.Prime ∧ q + p = N ∧ q < p ∧ 53 < q) := by
  have hP' : ∀ q, q.Prime → 53 < q → 59 ≤ q := by
    intro q hq h
    by_contra h'
    push_neg at h'
    interval_cases q <;> norm_num at hq
  exact rm_shape hP' h3 (by norm_num; omega)

end LB14

#print axioms LB14.rm_core
#print axioms LB14.rm_shape
#print axioms LB14.rm_shape_53
