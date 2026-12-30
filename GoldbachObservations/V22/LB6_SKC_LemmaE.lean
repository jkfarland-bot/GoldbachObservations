import Mathlib

namespace V22_LB6_SKC_LemmaE


/-!
LB-6, v22 run15h_1229. SK-C Lemma E (skunk/SK-C/BLIND_REQUEST.md, Statement 1), general form.
V = {phi(x) : x >= 1}. For m >= 1 and a prime l > m + 1:
  m l in V  iff  some divisor j of m has m / j in V and j l + 1 prime.
Not for circulation: J.S. decides.
-/

namespace LB6SKC

/-- the set of totient values (x >= 1) -/
def V (v : ℕ) : Prop := ∃ x, 1 ≤ x ∧ Nat.totient x = v

theorem lemmaE (m l : ℕ) (hm : 1 ≤ m) (hl : l.Prime) (hlm : m + 1 < l) :
    V (m * l) ↔ ∃ j, j ∣ m ∧ V (m / j) ∧ (j * l + 1).Prime := by
  constructor
  · rintro ⟨x, hx1, hx⟩
    have hx0 : x ≠ 0 := by omega
    -- Step A: l does not divide x
    have hA : ¬ l ∣ x := by
      intro hd
      have h1 : Nat.totient l ∣ Nat.totient x := Nat.totient_dvd_of_dvd hd
      rw [Nat.totient_prime hl, hx] at h1
      have hcop : Nat.Coprime (l - 1) l := by
        have : l - 1 + 1 = l := by have := hl.two_le; omega
        have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (l - 1))
        rwa [this] at h
      have h2 : l - 1 ∣ m := hcop.dvd_of_dvd_mul_right h1
      have := Nat.le_of_dvd (by omega) h2
      omega
    -- Step B: some prime P | x with l | P - 1
    have hB : ∃ P, P.Prime ∧ P ∣ x ∧ l ∣ P - 1 := by
      have hdv : l ∣ Nat.totient x := by rw [hx]; exact dvd_mul_left l m
      rw [Nat.totient_eq_prod_factorization hx0, Finsupp.prod] at hdv
      obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff hl.prime _).mp hdv
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      rcases (Nat.Prime.dvd_mul hl).mp hpd with h | h
      · have hlp : l ∣ p := hl.dvd_of_dvd_pow h
        have : l = p := (Nat.prime_dvd_prime_iff_eq hl hp.1).mp hlp
        exact absurd (this ▸ hp.2.1) hA
      · exact ⟨p, hp.1, hp.2.1, h⟩
    obtain ⟨P, hP, hPx, hlP⟩ := hB
    obtain ⟨j, hj⟩ := hlP
    have hP2 := hP.two_le
    have hPj : P = j * l + 1 := by rw [mul_comm]; omega
    have hj0 : j ≠ 0 := by intro h0; rw [h0] at hPj; omega
    -- Step C: j | m
    have hC : j * l ∣ m * l := by
      have h1 : Nat.totient P ∣ Nat.totient x := Nat.totient_dvd_of_dvd hPx
      rw [Nat.totient_prime hP, hx, hj, mul_comm] at h1
      exact h1
    have hjm : j ∣ m := Nat.dvd_of_mul_dvd_mul_right hl.pos hC
    -- Step D: P^2 does not divide x
    have hD : ¬ P ^ 2 ∣ x := by
      intro hd
      have h1 : Nat.totient (P ^ 2) ∣ Nat.totient x := Nat.totient_dvd_of_dvd hd
      rw [Nat.totient_prime_pow hP (by norm_num), hx] at h1
      have h2 : P ∣ m * l := dvd_trans (by simp) h1
      have hlj : l ≤ j * l := Nat.le_mul_of_pos_left l (Nat.pos_of_ne_zero hj0)
      rcases (Nat.Prime.dvd_mul hP).mp h2 with h | h
      · have := Nat.le_of_dvd (by omega) h; omega
      · have := Nat.le_of_dvd hl.pos h; omega
    -- Step E: x = P * y with P not dividing y
    obtain ⟨y, rfl⟩ := hPx
    have hPy : ¬ P ∣ y := by
      intro h; obtain ⟨z, rfl⟩ := h; exact hD ⟨z, by ring⟩
    have hcop : Nat.Coprime P y := (Nat.Prime.coprime_iff_not_dvd hP).mpr hPy
    rw [Nat.totient_mul hcop, Nat.totient_prime hP, hj] at hx
    have hy0 : y ≠ 0 := by rintro rfl; simp at hx0
    have hjy : j * Nat.totient y = m := by
      have : l * (j * Nat.totient y) = l * m := by linarith [hx]
      exact Nat.eq_of_mul_eq_mul_left hl.pos this
    refine ⟨j, hjm, ⟨y, Nat.one_le_iff_ne_zero.mpr hy0, ?_⟩, hPj ▸ hP⟩
    rw [← hjy, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hj0)]
  · rintro ⟨j, hjm, ⟨y, hy1, hy⟩, hP⟩
    have hj0 : j ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hjm; omega
    have hmj : j * (m / j) = m := Nat.mul_div_cancel' hjm
    have hmj1 : 1 ≤ m / j := by
      rcases Nat.eq_zero_or_pos (m / j) with h | h
      · rw [h] at hmj; omega
      · exact h
    have hmjle : m / j ≤ m := Nat.div_le_self m j
    have hlj : l ≤ j * l := Nat.le_mul_of_pos_left l (Nat.pos_of_ne_zero hj0)
    -- P = j l + 1 does not divide y
    have hPy : ¬ (j * l + 1) ∣ y := by
      intro hd
      have h1 := Nat.totient_dvd_of_dvd hd
      rw [Nat.totient_prime hP, hy] at h1
      have := Nat.le_of_dvd (by omega) h1
      simp at this
      omega
    have hcop : Nat.Coprime (j * l + 1) y := (Nat.Prime.coprime_iff_not_dvd hP).mpr hPy
    refine ⟨(j * l + 1) * y, by nlinarith, ?_⟩
    rw [Nat.totient_mul hcop, Nat.totient_prime hP, hy, Nat.add_sub_cancel]
    calc j * l * (m / j) = (j * (m / j)) * l := by ring
      _ = m * l := by rw [hmj]

end LB6SKC



end V22_LB6_SKC_LemmaE
