import Mathlib

namespace V22_LB8_Erratum


/-! Rickards-Stange erratum (skunk/SK-B/ERRATUM.md s.2): the finite facts the counterexamples rest on. LB-8, v22 run15h_1229.
Numerator of g = (a b; c d) at (x, y): a x + b y; denominator: c x + d y. Gamma_1(4)^(>=0): entries >= 0, det 1,
a = d = 1 mod 4, c = 0 mod 4. A row of a det-1 matrix is coprime (coprime_of_det), so a lattice point with gcd > 1 is no row. -/

namespace LB8Erratum

set_option maxRecDepth 100000

theorem coprime_of_det {a b c d : ℕ} (h : a * d = b * c + 1) : Nat.Coprime a b ∧ Nat.Coprime c d := by
  constructor
  · have h1 : Nat.gcd a b ∣ a * d := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) d
    have h2 : Nat.gcd a b ∣ b * c := dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) c
    rw [h] at h1
    exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)
  · have h1 : Nat.gcd c d ∣ a * d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right c d) a
    have h2 : Nat.gcd c d ∣ b * c := dvd_mul_of_dvd_right (Nat.gcd_dvd_left c d) b
    rw [h] at h1
    exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)

/-! ## Numerators: n = a x + b y, a = 1 mod 4 -/

/-- N1, (x,y) = (16,3), n = 441 = 21^2 >= 8xy = 384: the only solutions are (9,99), (21,35). -/
theorem N1_solutions (a b : ℕ) (h : 16 * a + 3 * b = 441) (ha : a % 4 = 1) :
    (a = 9 ∧ b = 99) ∨ (a = 21 ∧ b = 35) := by
  have key : ∀ a < 28, a % 4 = 1 → (441 - 16 * a) % 3 = 0 → a = 9 ∨ a = 21 := by decide
  rcases key a (by omega) ha (by omega) with rfl | rfl <;> omega

theorem N1 : ¬ ∃ a b : ℕ, 16 * a + 3 * b = 441 ∧ a % 4 = 1 ∧ Nat.Coprime a b := by
  rintro ⟨a, b, h, ha, hg⟩
  rcases N1_solutions a b h ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hg <;> decide

theorem N1_hyp : 441 = 21 ^ 2 ∧ 8 * 16 * 3 ≤ 441 ∧ 3 % 4 = 3 ∧ jacobiSym 16 3 = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; norm_num

/-- N1 in matrix form: 441 is not the numerator of any det-1 matrix with entries >= 0 and a = 1 mod 4 at (16, 3). -/
theorem N1_matrix : ¬ ∃ a b c d : ℕ, a * d = b * c + 1 ∧ a % 4 = 1 ∧ a * 16 + b * 3 = 441 := by
  rintro ⟨a, b, c, d, hdet, ha, h⟩
  exact N1 ⟨a, b, by linarith, ha, (coprime_of_det hdet).1⟩

/-- N2, (x,y) = (2,25), n = 441 >= 400. -/
theorem N2 : ¬ ∃ a b : ℕ, 2 * a + 25 * b = 441 ∧ a % 4 = 1 ∧ Nat.Coprime a b := by
  rintro ⟨a, b, h, ha, hg⟩
  have key : ∀ a < 221, a % 4 = 1 → (441 - 2 * a) % 25 = 0 → ¬ Nat.Coprime a ((441 - 2 * a) / 25) := by decide
  exact key a (by omega) ha (by omega) (by rwa [show (441 - 2 * a) / 25 = b by omega])

theorem N2_hyp : 441 = 21 ^ 2 ∧ 8 * 2 * 25 ≤ 441 ∧ 25 % 4 = 1 ∧ jacobiSym 2 25 = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; norm_num

/-- N3, (x,y) = (10,13), n = 1225 = 35^2 >= 1040. -/
theorem N3 : ¬ ∃ a b : ℕ, 10 * a + 13 * b = 1225 ∧ a % 4 = 1 ∧ Nat.Coprime a b := by
  rintro ⟨a, b, h, ha, hg⟩
  have key : ∀ a < 123, a % 4 = 1 → (1225 - 10 * a) % 13 = 0 → ¬ Nat.Coprime a ((1225 - 10 * a) / 13) := by decide
  exact key a (by omega) ha (by omega) (by rwa [show (1225 - 10 * a) / 13 = b by omega])

theorem N3_hyp : 1225 = 35 ^ 2 ∧ 8 * 10 * 13 ≤ 1225 ∧ 13 % 4 = 1 ∧ jacobiSym 10 13 = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; norm_num

/-- N4, (x,y) = (7,26), n = 2025 = 45^2 >= 1456: the coprime solutions with a = 1 mod 4 are exactly (137,41), (241,13),
and both have Jacobi symbol (a/b) = -1 (b odd, so the Kronecker symbol is the Jacobi symbol). -/
theorem N4_coprime (a b : ℕ) (h : 7 * a + 26 * b = 2025) (ha : a % 4 = 1) (hg : Nat.Coprime a b) :
    (a = 137 ∧ b = 41) ∨ (a = 241 ∧ b = 13) := by
  have key : ∀ a < 290, a % 4 = 1 → (2025 - 7 * a) % 26 = 0 → Nat.Coprime a ((2025 - 7 * a) / 26) →
      a = 137 ∨ a = 241 := by decide
  rcases key a (by omega) ha (by omega) (by rwa [show (2025 - 7 * a) / 26 = b by omega]) with rfl | rfl <;> omega

theorem N4 : ∀ a b : ℕ, 7 * a + 26 * b = 2025 → a % 4 = 1 → Nat.Coprime a b → jacobiSym a b = -1 := by
  intro a b h ha hg
  rcases N4_coprime a b h ha hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num
  · norm_num

/-- N4 in matrix form (with Prop. psicharacterization: g in Psi iff g in Gamma_1(4)^(>=0) and (a/b) = 1). -/
theorem N4_matrix : ¬ ∃ a b c d : ℕ, a * d = b * c + 1 ∧ a % 4 = 1 ∧ a * 7 + b * 26 = 2025 ∧ jacobiSym a b = 1 := by
  rintro ⟨a, b, c, d, hdet, ha, h, hj⟩
  rw [N4 a b (by linarith) ha (coprime_of_det hdet).1] at hj
  norm_num at hj

theorem N4_hyp : 2025 = 45 ^ 2 ∧ 8 * 7 * 26 ≤ 2025 ∧ 26 % 4 = 2 ∧ 2025 % 2 = 7 % 2 := by norm_num

/-! ## Denominators: n = c x + d y, c = 0 mod 4, d = 1 mod 4 -/

/-- D1, (x,y) = (4,37), n = 1225 = 35^2 = 1 mod 4, >= 8xy = 1184: only (112,21), (260,5). -/
theorem D1_solutions (c d : ℕ) (h : 4 * c + 37 * d = 1225) (hc : c % 4 = 0) (hd : d % 4 = 1) :
    (c = 112 ∧ d = 21) ∨ (c = 260 ∧ d = 5) := by
  have key : ∀ d < 34, d % 4 = 1 → (1225 - 37 * d) % 4 = 0 → ((1225 - 37 * d) / 4) % 4 = 0 → d = 21 ∨ d = 5 := by
    decide
  rcases key d (by omega) hd (by omega) (by rwa [show (1225 - 37 * d) / 4 = c by omega]) with rfl | rfl <;> omega

theorem D1 : ¬ ∃ c d : ℕ, 4 * c + 37 * d = 1225 ∧ c % 4 = 0 ∧ d % 4 = 1 ∧ Nat.Coprime c d := by
  rintro ⟨c, d, h, hc, hd, hg⟩
  rcases D1_solutions c d h hc hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hg <;> decide

theorem D1_hyp : 1225 = 35 ^ 2 ∧ 8 * 4 * 37 ≤ 1225 ∧ 1225 % 4 = 37 % 4 ∧ jacobiSym 4 37 = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; norm_num

theorem D1_matrix : ¬ ∃ a b c d : ℕ, a * d = b * c + 1 ∧ c % 4 = 0 ∧ d % 4 = 1 ∧ c * 4 + d * 37 = 1225 := by
  rintro ⟨a, b, c, d, hdet, hc, hd, h⟩
  exact D1 ⟨c, d, by linarith, hc, hd, (coprime_of_det hdet).2⟩

/-- D2, (x,y) = (13,40), n = 4900 = 70^2 >= 4160. -/
theorem D2 : ¬ ∃ c d : ℕ, 13 * c + 40 * d = 4900 ∧ c % 4 = 0 ∧ d % 4 = 1 ∧ Nat.Coprime c d := by
  rintro ⟨c, d, h, hc, hd, hg⟩
  have key : ∀ c < 377, c % 4 = 0 → (4900 - 13 * c) % 40 = 0 → ((4900 - 13 * c) / 40) % 4 = 1 →
      ¬ Nat.Coprime c ((4900 - 13 * c) / 40) := by decide
  have hb : (4900 - 13 * c) / 40 = d := by omega
  exact key c (by omega) hc (by omega) (by rw [hb]; exact hd) (by rwa [hb])

theorem D2_hyp : 4900 = 70 ^ 2 ∧ 8 * 13 * 40 ≤ 4900 ∧ 4900 % 4 = 40 % 4 := by norm_num

/-- D3, (x,y) = (27,28), n = 6084 = 78^2 >= 6048 (no coprime solution; the solutions are (104,117), (216,9)). -/
theorem D3 : ¬ ∃ c d : ℕ, 27 * c + 28 * d = 6084 ∧ c % 4 = 0 ∧ d % 4 = 1 ∧ Nat.Coprime c d := by
  rintro ⟨c, d, h, hc, hd, hg⟩
  have key : ∀ c < 226, c % 4 = 0 → (6084 - 27 * c) % 28 = 0 → ((6084 - 27 * c) / 28) % 4 = 1 →
      ¬ Nat.Coprime c ((6084 - 27 * c) / 28) := by decide
  have hb : (6084 - 27 * c) / 28 = d := by omega
  exact key c (by omega) hc (by omega) (by rw [hb]; exact hd) (by rwa [hb])

theorem D3_hyp : 6084 = 78 ^ 2 ∧ 8 * 27 * 28 ≤ 6084 ∧ 6084 % 4 = 28 % 4 := by norm_num

end LB8Erratum



end V22_LB8_Erratum
