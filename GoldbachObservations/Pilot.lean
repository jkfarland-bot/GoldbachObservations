import Mathlib

/-! V19 pilot: elementary identities and congruence facts about "pp cells"
(a, b) with a - b and a + b both prime.  No sieve, no false primes. -/

namespace V19

/-- (1a) Farey link identity. -/
theorem farey_link (a b a' b' : ℤ) :
    (a ^ 2 - b ^ 2) * (a' ^ 2 - b' ^ 2) = (a * a' - b * b') ^ 2 - (a * b' - a' * b) ^ 2 := by
  ring

/-- (1b) Farey determinant in the (p, q) = (a - b, a + b) coordinates. -/
theorem farey_det (a b a' b' : ℤ) :
    (a - b) * (a' + b') - (a' - b') * (a + b) = 2 * (a * b' - a' * b) := by
  ring

/-- (2a) Two odd primes sum to twice their (integer) midpoint. -/
theorem odd_primes_sum (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    p + q = 2 * ((p + q) / 2) := by
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  omega

/-- (2b) Diamond / closure rule. -/
theorem diamond (a b c d : ℕ) (_hab : b < a) (hle : a - b ≤ c + d)
    (h1 : (a - b).Prime) (h4 : (c + d).Prime) (h1' : a - b ≠ 2) (h4' : c + d ≠ 2) :
    ∃ A B : ℕ, B ≤ A ∧ A - B = a - b ∧ A + B = c + d ∧ 2 * A = (a - b) + (c + d) ∧
      (A - B).Prime ∧ (A + B).Prime := by
  have e1 := h1.eq_two_or_odd
  have e4 := h4.eq_two_or_odd
  refine ⟨((a - b) + (c + d)) / 2, ((c + d) - (a - b)) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · have : ((a - b) + (c + d)) / 2 - ((c + d) - (a - b)) / 2 = a - b := by omega
    rw [this]; exact h1
  · have : ((a - b) + (c + d)) / 2 + ((c + d) - (a - b)) / 2 = c + d := by omega
    rw [this]; exact h4

/-- (3) Parity of a pp cell. -/
theorem parity (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (_hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≤ q) (ha : p + q = 2 * a) (hb : q - p = 2 * b) :
    a + b = q ∧ a - b = p ∧ a % 2 ≠ b % 2 := by
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  omega

theorem not_dvd_of_lt {k n : ℕ} (hk : k.Prime) (hn : n.Prime) (h : k < n) : ¬ k ∣ n := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq hk hn).mp hd
  omega

theorem prime_gt_three_mod {p : ℕ} (hp : p.Prime) (h : 3 < p) : p % 2 = 1 ∧ p % 3 ≠ 0 := by
  have h2 : ¬ 2 ∣ p := not_dvd_of_lt Nat.prime_two hp (by omega)
  have h3 : ¬ 3 ∣ p := not_dvd_of_lt Nat.prime_three hp h
  omega

theorem prime_gt_five_mod {p : ℕ} (hp : p.Prime) (h : 5 < p) :
    p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 := by
  have h2 : ¬ 2 ∣ p := not_dvd_of_lt Nat.prime_two hp (by omega)
  have h3 : ¬ 3 ∣ p := not_dvd_of_lt Nat.prime_three hp (by omega)
  have h5 : ¬ 5 ∣ p := not_dvd_of_lt Nat.prime_five hp h
  omega

/-- (4) Mod 3 rule. -/
theorem mod_three (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp3 : 3 < p) (hq3 : 3 < q)
    (h : ¬ 3 ∣ p + q) : p % 3 = q % 3 ∧ p % 3 = (2 * (p + q)) % 3 := by
  have m1 := prime_gt_three_mod hp hp3
  have m2 := prime_gt_three_mod hq hq3
  have c1 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have c2 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> omega

theorem sq_mod_24 (p : ℕ) (hp : p.Prime) (h : 3 < p) : p ^ 2 % 24 = 1 := by
  have := prime_gt_three_mod hp h
  have h24 : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨
      p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
  rw [Nat.pow_mod]
  rcases h24 with h | h | h | h | h | h | h | h <;> rw [h]

/-- (5a) 24 ∣ p² − 1 for primes p > 3. -/
theorem dvd_sq_sub_one (p : ℕ) (hp : p.Prime) (h : 3 < p) : 24 ∣ p ^ 2 - 1 := by
  have := sq_mod_24 p hp h
  omega

/-- (5b) 24 ∣ q² − p² for primes p, q > 3 (natural subtraction; trivially true if q < p). -/
theorem dvd_sq_sub_sq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp3 : 3 < p) (hq3 : 3 < q) :
    24 ∣ q ^ 2 - p ^ 2 := by
  have := sq_mod_24 p hp hp3
  have := sq_mod_24 q hq hq3
  omega

/-- (5c) Integer form: 24 ∣ q² − p² in ℤ. -/
theorem dvd_sq_sub_sq_int (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp3 : 3 < p) (hq3 : 3 < q) :
    (24 : ℤ) ∣ (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
  have h1 := sq_mod_24 p hp hp3
  have h2 := sq_mod_24 q hq hq3
  have h1' : ((p : ℤ) ^ 2) % 24 = 1 := by exact_mod_cast h1
  have h2' : ((q : ℤ) ^ 2) % 24 = 1 := by exact_mod_cast h2
  omega

theorem three_aux (a b : ℕ) (hab : b < a) (h1 : (a - b) % 3 ≠ 0) (h2 : (a + b) % 3 ≠ 0) :
    3 ∣ a ∨ 3 ∣ b := by
  have ca3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have cb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ca3 with h | h | h <;> rcases cb3 with h' | h' | h' <;> omega

set_option maxHeartbeats 4000000 in
theorem five_aux (a b : ℕ) (hab : b < a) (h1 : (a - b) % 5 ≠ 0) (h2 : (a + b) % 5 ≠ 0)
    (h3 : (2 * a - b) % 5 ≠ 0) (h4 : (2 * a + b) % 5 ≠ 0) : 5 ∣ a ∨ 5 ∣ b := by
  obtain ⟨k, rfl⟩ : ∃ k, a = b + k := ⟨a - b, by omega⟩
  have e1 : b + k - b = k := by omega
  have e3 : 2 * (b + k) - b = b + 2 * k := by omega
  rw [e1] at h1
  rw [e3] at h3
  clear e1 e3 hab
  have ca5 : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  have cb5 : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases ca5 with h | h | h | h <;> rcases cb5 with h' | h' | h' | h' | h' <;> omega

/-- (6) Dilation lemma, smallest case. -/
theorem dilation (a b : ℕ) (hab : b < a)
    (h1 : (a - b).Prime) (h2 : (a + b).Prime) (h3 : (2 * a - b).Prime) (h4 : (2 * a + b).Prime)
    (h5 : 5 < a - b) : 2 ∣ a ∧ 3 ∣ a * b ∧ 5 ∣ a * b ∧ 30 ∣ a * b := by
  have m1 := prime_gt_five_mod h1 h5
  have m2 := prime_gt_five_mod h2 (by omega)
  have m3 := prime_gt_five_mod h3 (by omega)
  have m4 := prime_gt_five_mod h4 (by omega)
  have e2 : 2 ∣ a := by omega
  have e3 : 3 ∣ a ∨ 3 ∣ b := three_aux a b hab m1.2.1 m2.2.1
  have e5 : 5 ∣ a ∨ 5 ∣ b := five_aux a b hab m1.2.2 m2.2.2 m3.2.2 m4.2.2
  have d3 : 3 ∣ a * b := e3.elim (fun h => h.mul_right b) (fun h => h.mul_left a)
  have d5 : 5 ∣ a * b := e5.elim (fun h => h.mul_right b) (fun h => h.mul_left a)
  have d2 : 2 ∣ a * b := e2.mul_right b
  refine ⟨e2, d3, d5, ?_⟩
  omega

end V19

#print axioms V19.farey_link
#print axioms V19.farey_det
#print axioms V19.odd_primes_sum
#print axioms V19.diamond
#print axioms V19.parity
#print axioms V19.mod_three
#print axioms V19.dvd_sq_sub_one
#print axioms V19.dvd_sq_sub_sq
#print axioms V19.dvd_sq_sub_sq_int
#print axioms V19.dilation
