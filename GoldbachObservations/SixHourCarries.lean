import Mathlib

/-!
# Six-hour v19.2 run: binary carries of Goldbach pairs (U4, D4, B11, B13)

`carries2 p q` is the number of carries when `p` and `q` are added in base 2. We define it as the
2-adic valuation of `(p + q).choose p` and record Kummer's theorem (in Mathlib) that this is the
carry count.

* **D4 L1.** For odd `p, q`: `carries2 p q = v2(p + q) + carries2 (p - 1) (q - 1)`.
* **U4 R1.** Hence `carries2 p q ≥ v2(p + q)`, with equality iff `(p + q - 2).choose (p - 1)` is odd.
* **D4.** `carries2 u (2^j - u) = j - v2(u)` for `0 < u ≤ 2^j`.
-/

namespace GoldbachObservations.SixHourCarries

open Finset

/-- Number of carries when adding `p` and `q` in base 2 (via Kummer: the 2-adic valuation of the
binomial coefficient). -/
noncomputable def carries2 (p q : ℕ) : ℕ := multiplicity 2 ((p + q).choose p)

/-- **Kummer's theorem** (Mathlib `multiplicity_choose'`): `carries2 p q` counts the positions `i`
at which a carry occurs, i.e. `2^i ≤ p mod 2^i + q mod 2^i`. -/
theorem carries2_eq_card (p q b : ℕ) (hb : Nat.log 2 (p + q) < b) :
    carries2 p q = #{i ∈ Ico 1 b | 2 ^ i ≤ p % 2 ^ i + q % 2 ^ i} := by
  unfold carries2
  have h := multiplicity_choose' (p := 2) (n := q) (k := p) (b := b) (by rwa [add_comm])
  rw [add_comm q p] at h
  rw [h]

/-- The binomial identity behind D4 L1. -/
theorem choose_identity (a b : ℕ) :
    (a + b + 2).choose (a + 1) * ((a + 1) * (b + 1)) = (a + b + 2) * (a + b + 1) * (a + b).choose a := by
  have h1 := Nat.choose_mul_succ_eq (a + b) a
  have h2 := Nat.add_one_mul_choose_eq (a + b + 1) a
  have e : a + b + 1 - a = b + 1 := by omega
  rw [e] at h1
  have h2' : (a + b + 2) * (a + b + 1).choose a = (a + b + 2).choose (a + 1) * (a + 1) := by
    simpa [add_assoc] using h2
  have : ((a + b + 2).choose (a + 1) : ℤ) * ((a + 1) * (b + 1)) =
      (a + b + 2) * (a + b + 1) * (a + b).choose a := by
    have h1z : ((a + b).choose a : ℤ) * (a + b + 1) = (a + b + 1).choose a * (b + 1) := by
      exact_mod_cast h1
    have h2z : ((a + b + 2 : ℕ) : ℤ) * (a + b + 1).choose a = (a + b + 2).choose (a + 1) * (a + 1) := by
      exact_mod_cast h2'
    push_cast at h2z
    linear_combination (-(b + 1 : ℤ)) * h2z - (a + b + 2 : ℤ) * h1z
  exact_mod_cast this

theorem mult_odd {n : ℕ} (h : n % 2 = 1) : multiplicity 2 n = 0 :=
  multiplicity_eq_zero_of_not_dvd (by omega)

/-- **D4 L1.** For odd `p = a + 1`, `q = b + 1`:
`carries2 p q = v2(p + q) + carries2 (p - 1) (q - 1)`. -/
theorem carries2_odd (a b : ℕ) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    carries2 (a + 1) (b + 1) = multiplicity 2 (a + b + 2) + carries2 a b := by
  unfold carries2
  have hid := choose_identity a b
  have e : a + 1 + (b + 1) = a + b + 2 := by omega
  rw [e]
  have hc1 : (a + b + 2).choose (a + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hc0 : (a + b).choose a ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have := congrArg (multiplicity 2) hid
  rw [Nat.multiplicity_mul hc1 (by positivity), Nat.multiplicity_mul (by positivity) (by positivity),
    Nat.multiplicity_mul (by positivity) hc0, Nat.multiplicity_mul (by positivity) (by positivity),
    mult_odd (n := a + 1) (by omega), mult_odd (n := b + 1) (by omega),
    mult_odd (n := a + b + 1) (by omega)] at this
  omega

/-- **U4 R1.** For odd `p, q`, `carries2 p q ≥ v2(p + q)`, with equality iff
`(p + q - 2).choose (p - 1)` is odd. -/
theorem carries2_odd_ge (a b : ℕ) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    multiplicity 2 (a + b + 2) ≤ carries2 (a + 1) (b + 1) ∧
      (carries2 (a + 1) (b + 1) = multiplicity 2 (a + b + 2) ↔ ¬ 2 ∣ (a + b).choose a) := by
  rw [carries2_odd a b ha hb]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hc0 : (a + b).choose a ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [carries2, ← multiplicity_eq_zero (Nat.finiteMultiplicity_iff.2 ⟨by norm_num, Nat.pos_of_ne_zero hc0⟩)]
  omega

/-- **D4.** `carries2 u (2^j - u) = j - v2(u)` for `0 < u ≤ 2^j`. -/
theorem carries2_pow (j u : ℕ) (hu0 : u ≠ 0) (hu : u ≤ 2 ^ j) :
    carries2 u (2 ^ j - u) = j - multiplicity 2 u := by
  unfold carries2
  have e : u + (2 ^ j - u) = 2 ^ j := by omega
  rw [e]
  have h := Nat.Prime.emultiplicity_choose_prime_pow Nat.prime_two hu hu0
  rw [(Nat.finiteMultiplicity_iff.2 ⟨by norm_num, Nat.choose_pos hu⟩).emultiplicity_eq_multiplicity]
    at h
  exact_mod_cast h

end GoldbachObservations.SixHourCarries
