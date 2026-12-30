import Mathlib

namespace V22_LB6_E2_8


/-!
LB-6, v22 run15h_1229. E2-8 (lanes/E2/E2-8/OBS.md s.2), general forms.
THEOREM IP-ROW, THEOREM CC, THEOREM E, THEOREM F, plus their finite parts / exact exception lists.
Not for circulation: J.S. decides.
-/

namespace LB6E28

local notation "π" => Nat.primeCounting

/-- prime indicator -/
def I (m : ℕ) : ℕ := if m.Prime then 1 else 0

lemma pcs (m : ℕ) : π (m + 1) = π m + I (m + 1) := by
  simp [I, Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

lemma I_le (m : ℕ) : I m ≤ 1 := by unfold I; split_ifs <;> omega

lemma not_prime_of_dvd {q m : ℕ} (hd : q ∣ m) (hq : 2 ≤ q) (hm : q < m) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hd with h | h <;> omega

lemma I_zero {m : ℕ} (h : ¬ m.Prime) : I m = 0 := by simp [I, h]

lemma I_even (m : ℕ) (h2 : m % 2 = 0) (h4 : 4 ≤ m) : I m = 0 :=
  I_zero (not_prime_of_dvd (q := 2) (Nat.dvd_of_mod_eq_zero h2) (by norm_num) (by omega))

/-- multiples of 2, 3 or 5 that are >= 6 are not prime -/
lemma np235 {m : ℕ} (hm : 6 ≤ m) (h : m % 2 = 0 ∨ m % 3 = 0 ∨ m % 5 = 0) : ¬ m.Prime := by
  rcases h with h | h | h
  · exact not_prime_of_dvd (q := 2) (Nat.dvd_of_mod_eq_zero h) (by norm_num) (by omega)
  · exact not_prime_of_dvd (q := 3) (Nat.dvd_of_mod_eq_zero h) (by norm_num) (by omega)
  · exact not_prime_of_dvd (q := 5) (Nat.dvd_of_mod_eq_zero h) (by norm_num) (by omega)

lemma I_mod (m : ℕ) (hm : 6 ≤ m) (h : m % 3 = 0 ∨ m % 5 = 0) : I m = 0 :=
  I_zero (np235 hm (Or.inr h))

/-! ## THEOREM IP-ROW -/

def S7 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19}

/-- THEOREM IP-ROW: for every even h >= 2 the values pi(h+p) - pi(p), p in {3,...,19}, take both parities. -/
theorem ip_row (h : ℕ) (h2 : 2 ≤ h) (he : h % 2 = 0) :
    ∃ p ∈ S7, ∃ p' ∈ S7, (π (h + p) - π p) % 2 ≠ (π (h + p') - π p') % 2 := by
  by_contra hc
  push Not at hc
  have e5 := hc 5 (by simp [S7]) 3 (by simp [S7])
  have e7 := hc 7 (by simp [S7]) 3 (by simp [S7])
  have e11 := hc 11 (by simp [S7]) 3 (by simp [S7])
  have e13 := hc 13 (by simp [S7]) 3 (by simp [S7])
  have e17 := hc 17 (by simp [S7]) 3 (by simp [S7])
  have e19 := hc 19 (by simp [S7]) 3 (by simp [S7])
  have p3 : π 3 = 2 := by decide
  have p5 : π 5 = 3 := by decide
  have p7 : π 7 = 4 := by decide
  have p11 : π 11 = 5 := by decide
  have p13 : π 13 = 6 := by decide
  have p17 : π 17 = 7 := by decide
  have p19 : π 19 = 8 := by decide
  rw [p3] at e5 e7 e11 e13 e17 e19
  rw [p5] at e5; rw [p7] at e7; rw [p11] at e11; rw [p13] at e13; rw [p17] at e17; rw [p19] at e19
  have q4 : π (h + 4) = π (h + 3) + I (h + 4) := pcs (h + 3)
  have q5 : π (h + 5) = π (h + 4) + I (h + 5) := pcs (h + 4)
  have q6 : π (h + 6) = π (h + 5) + I (h + 6) := pcs (h + 5)
  have q7 : π (h + 7) = π (h + 6) + I (h + 7) := pcs (h + 6)
  have q8 : π (h + 8) = π (h + 7) + I (h + 8) := pcs (h + 7)
  have q9 : π (h + 9) = π (h + 8) + I (h + 9) := pcs (h + 8)
  have q10 : π (h + 10) = π (h + 9) + I (h + 10) := pcs (h + 9)
  have q11 : π (h + 11) = π (h + 10) + I (h + 11) := pcs (h + 10)
  have q12 : π (h + 12) = π (h + 11) + I (h + 12) := pcs (h + 11)
  have q13 : π (h + 13) = π (h + 12) + I (h + 13) := pcs (h + 12)
  have q14 : π (h + 14) = π (h + 13) + I (h + 14) := pcs (h + 13)
  have q15 : π (h + 15) = π (h + 14) + I (h + 15) := pcs (h + 14)
  have q16 : π (h + 16) = π (h + 15) + I (h + 16) := pcs (h + 15)
  have q17 : π (h + 17) = π (h + 16) + I (h + 17) := pcs (h + 16)
  have q18 : π (h + 18) = π (h + 17) + I (h + 18) := pcs (h + 17)
  have q19 : π (h + 19) = π (h + 18) + I (h + 19) := pcs (h + 18)
  have z4 := I_even (h + 4) (by omega) (by omega)
  have z6 := I_even (h + 6) (by omega) (by omega)
  have z8 := I_even (h + 8) (by omega) (by omega)
  have z10 := I_even (h + 10) (by omega) (by omega)
  have z12 := I_even (h + 12) (by omega) (by omega)
  have z14 := I_even (h + 14) (by omega) (by omega)
  have z16 := I_even (h + 16) (by omega) (by omega)
  have z18 := I_even (h + 18) (by omega) (by omega)
  have l5 := I_le (h + 5); have l7 := I_le (h + 7); have l9 := I_le (h + 9); have l11 := I_le (h + 11)
  have l13 := I_le (h + 13); have l15 := I_le (h + 15); have l17 := I_le (h + 17); have l19 := I_le (h + 19)
  have m3' : π 3 ≤ π (h + 3) := Nat.monotone_primeCounting (by omega)
  have m5' : π 5 ≤ π (h + 5) := Nat.monotone_primeCounting (by omega)
  have m7' : π 7 ≤ π (h + 7) := Nat.monotone_primeCounting (by omega)
  have m11' : π 11 ≤ π (h + 11) := Nat.monotone_primeCounting (by omega)
  have m13' : π 13 ≤ π (h + 13) := Nat.monotone_primeCounting (by omega)
  have m17' : π 17 ≤ π (h + 17) := Nat.monotone_primeCounting (by omega)
  have m19' : π 19 ≤ π (h + 19) := Nat.monotone_primeCounting (by omega)
  rw [p3] at m3'; rw [p5] at m5'; rw [p7] at m7'; rw [p11] at m11'; rw [p13] at m13'; rw [p17] at m17'
  rw [p19] at m19'
  clear hc p3 p5 p7 p11 p13 p17 p19
  generalize π (h + 3) = A3 at *; generalize π (h + 4) = A4 at *; generalize π (h + 5) = A5 at *
  generalize π (h + 6) = A6 at *; generalize π (h + 7) = A7 at *; generalize π (h + 8) = A8 at *
  generalize π (h + 9) = A9 at *; generalize π (h + 10) = A10 at *; generalize π (h + 11) = A11 at *
  generalize π (h + 12) = A12 at *; generalize π (h + 13) = A13 at *; generalize π (h + 14) = A14 at *
  generalize π (h + 15) = A15 at *; generalize π (h + 16) = A16 at *; generalize π (h + 17) = A17 at *
  generalize π (h + 18) = A18 at *; generalize π (h + 19) = A19 at *
  -- one parity forces: h+5, h+7, h+13, h+19 prime; exactly one of h+9, h+11; exactly one of h+15, h+17
  have i5 : I (h + 5) = 1 := by omega
  have i7 : I (h + 7) = 1 := by omega
  have i13 : I (h + 13) = 1 := by omega
  have i19 : I (h + 19) = 1 := by omega
  have i911 : I (h + 9) + I (h + 11) = 1 := by omega
  have i1517 : I (h + 15) + I (h + 17) = 1 := by omega
  clear e5 e7 e11 e13 e17 e19 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 m3' m5' m7' m11' m13' m17' m19'
  -- mod 3
  have m3 : h % 3 = 0 := by
    rcases (by omega : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2) with c | c | c
    · exact c
    · have := I_mod (h + 5) (by omega) (Or.inl (by omega)); omega
    · have := I_mod (h + 7) (by omega) (Or.inl (by omega)); omega
  have i9 := I_mod (h + 9) (by omega) (Or.inl (by omega))
  have i15 := I_mod (h + 15) (by omega) (Or.inl (by omega))
  -- mod 5: h+5, h+7, h+11, h+13, h+17, h+19 cover all classes
  rcases (by omega : h % 5 = 0 ∨ h % 5 = 1 ∨ h % 5 = 2 ∨ h % 5 = 3 ∨ h % 5 = 4) with c | c | c | c | c
  · have := I_mod (h + 5) (by omega) (Or.inr (by omega)); omega
  · have := I_mod (h + 19) (by omega) (Or.inr (by omega)); omega
  · have := I_mod (h + 13) (by omega) (Or.inr (by omega)); omega
  · have := I_mod (h + 7) (by omega) (Or.inr (by omega)); omega
  · have := I_mod (h + 11) (by omega) (Or.inr (by omega)); omega

/-! ## covering by 2, 3, 5 -/

/-- divisible by 2, 3 or 5 -/
def D (m : ℕ) : Prop := m % 2 = 0 ∨ m % 3 = 0 ∨ m % 5 = 0
instance (m : ℕ) : Decidable (D m) := by unfold D; infer_instance

/-! ## THEOREM CC -/

def SCe : Finset ℕ := {1, 3, 5, 7, 11, 13}
def SCo : Finset ℕ := {2, 4, 6, 8, 10, 14}

lemma covCe : ∀ r < 30, r % 2 = 0 → ∃ b ∈ SCe, D (r + 30 - b) ∧ D (r + b) := by decide +kernel
lemma covCo : ∀ r < 30, r % 2 = 1 → ∃ b ∈ SCo, D (r + 30 - b) ∧ D (r + b) := by decide +kernel

/-- THEOREM CC, even part: every even a >= 20 has a row b in {1,3,5,7,11,13} with a-b, a+b both not prime -/
theorem CC_even (a : ℕ) (ha : 20 ≤ a) (he : a % 2 = 0) :
    ∃ b ∈ SCe, b < a - 1 ∧ ¬ (a - b).Prime ∧ ¬ (a + b).Prime := by
  obtain ⟨b, hb, h1, h2⟩ := covCe (a % 30) (Nat.mod_lt _ (by norm_num)) (by omega)
  have hb' : b ≤ 13 := by simp [SCe] at hb; omega
  unfold D at h1 h2
  exact ⟨b, hb, by omega, np235 (by omega) (by omega), np235 (by omega) (by omega)⟩

/-- THEOREM CC, odd part: every odd a >= 21 has a row b in {2,4,6,8,10,14} with a-b, a+b both not prime -/
theorem CC_odd (a : ℕ) (ha : 21 ≤ a) (ho : a % 2 = 1) :
    ∃ b ∈ SCo, b < a - 1 ∧ ¬ (a - b).Prime ∧ ¬ (a + b).Prime := by
  obtain ⟨b, hb, h1, h2⟩ := covCo (a % 30) (Nat.mod_lt _ (by norm_num)) (by omega)
  have hb' : b ≤ 14 := by simp [SCo] at hb; omega
  unfold D at h1 h2
  exact ⟨b, hb, by omega, np235 (by omega) (by omega), np235 (by omega) (by omega)⟩

/-- finite part as requested: a in [2,19] has a row b, 1 <= b < a-1, a+b odd, with a-b and a+b not prime
    iff a not in {2,...,11,13,14,16,19} -/
theorem CC_small : ∀ a < 20, 2 ≤ a →
    ((∃ b < a - 1, 1 ≤ b ∧ (a + b) % 2 = 1 ∧ ¬ (a - b).Prime ∧ ¬ (a + b).Prime) ↔
      a ∉ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 19} : Finset ℕ)) := by
  decide +kernel

/-- exact form with the fixed row sets: even a >= 2 -/
theorem CC_even_exact (a : ℕ) (ha : 2 ≤ a) (he : a % 2 = 0) :
    (∃ b ∈ SCe, b < a - 1 ∧ ¬ (a - b).Prime ∧ ¬ (a + b).Prime) ↔
      a ∉ ({2, 4, 6, 8, 10, 14, 16} : Finset ℕ) := by
  by_cases h : 20 ≤ a
  · exact ⟨fun _ => by simp; omega, fun _ => CC_even a h he⟩
  · have key : ∀ a < 20, a % 2 = 0 → ((∃ b ∈ SCe, b < a - 1 ∧ ¬ (a - b).Prime ∧ ¬ (a + b).Prime) ↔
        a ∉ ({2, 4, 6, 8, 10, 14, 16} : Finset ℕ)) ∨ a < 2 := by decide +kernel
    rcases key a (by omega) he with k | k
    · exact k
    · omega

theorem CC_odd_exact (a : ℕ) (ha : 3 ≤ a) (ho : a % 2 = 1) :
    (∃ b ∈ SCo, b < a - 1 ∧ ¬ (a - b).Prime ∧ ¬ (a + b).Prime) ↔
      a ∉ ({3, 5, 7, 9, 11, 13, 19} : Finset ℕ) := by
  by_cases h : 21 ≤ a
  · exact ⟨fun _ => by simp; omega, fun _ => CC_odd a h ho⟩
  · have key : ∀ a < 21, a % 2 = 1 → ((∃ b ∈ SCo, b < a - 1 ∧ ¬ (a - b).Prime ∧ ¬ (a + b).Prime) ↔
        a ∉ ({3, 5, 7, 9, 11, 13, 19} : Finset ℕ)) ∨ a < 3 := by decide +kernel
    rcases key a (by omega) ho with k | k
    · exact k
    · omega

/-! ## THEOREM E -/

def SE : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}

lemma covE : ∀ r < 30, r % 2 = 0 → ∃ p ∈ SE, D (r + 60 - p) ∧ D (r + 62 - p) := by decide +kernel

theorem E_ge38 (N : ℕ) (hN : 38 ≤ N) (he : N % 2 = 0) :
    ∃ p ∈ SE, p < N ∧ ¬ (N - p).Prime ∧ ¬ (N + 2 - p).Prime := by
  obtain ⟨p, hp, h1, h2⟩ := covE (N % 30) (Nat.mod_lt _ (by norm_num)) (by omega)
  have hp' : 3 ≤ p ∧ p ≤ 31 := by simp [SE] at hp; omega
  unfold D at h1 h2
  exact ⟨p, hp, by omega, np235 (by omega) (by omega), np235 (by omega) (by omega)⟩

/-- small N, O11 reading (p <= N/2): the exceptions in [8, 37] are 8..26 and 34 -/
theorem E_small_half : ∀ N < 38, 8 ≤ N → N % 2 = 0 →
    ((∃ p ∈ SE, p ≤ N / 2 ∧ ¬ (N - p).Prime ∧ ¬ (N + 2 - p).Prime) ↔
      N ∉ ({8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 34} : Finset ℕ)) := by
  decide +kernel

/-- small N with p < N: same exceptions -/
theorem E_small : ∀ N < 38, 8 ≤ N → N % 2 = 0 →
    ((∃ p ∈ SE, p < N ∧ ¬ (N - p).Prime ∧ ¬ (N + 2 - p).Prime) ↔
      N ∉ ({8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 34} : Finset ℕ)) := by
  decide +kernel

/-- THEOREM E: every even N >= 36 -/
theorem theoremE (N : ℕ) (hN : 36 ≤ N) (he : N % 2 = 0) :
    ∃ p ∈ SE, p < N ∧ ¬ (N - p).Prime ∧ ¬ (N + 2 - p).Prime := by
  by_cases h : 38 ≤ N
  · exact E_ge38 N h he
  · exact (E_small N (by omega) (by omega) he).2 (by simp; omega)

theorem E_exact (N : ℕ) (hN : 8 ≤ N) (he : N % 2 = 0) :
    (∃ p ∈ SE, p < N ∧ ¬ (N - p).Prime ∧ ¬ (N + 2 - p).Prime) ↔
      N ∉ ({8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 34} : Finset ℕ) := by
  by_cases h : 36 ≤ N
  · exact ⟨fun _ => by simp; omega, fun _ => theoremE N h he⟩
  · exact E_small N (by omega) hN he

/-! ## THEOREM F -/

def SF : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}

lemma covF : ∀ r < 30, r % 2 = 0 → ∃ p ∈ SF, D (r + 60 - p) ∧ D (2 * r + 60 - p) := by decide +kernel

/-- THEOREM F: every even N >= 30 -/
theorem theoremF (N : ℕ) (hN : 30 ≤ N) (he : N % 2 = 0) :
    ∃ p ∈ SF, p < N ∧ ¬ (N - p).Prime ∧ ¬ (2 * N - p).Prime := by
  obtain ⟨p, hp, h1, h2⟩ := covF (N % 30) (Nat.mod_lt _ (by norm_num)) (by omega)
  have hp' : 3 ≤ p ∧ p ≤ 23 := by simp [SF] at hp; omega
  unfold D at h1 h2
  exact ⟨p, hp, by omega, np235 (by omega) (by omega), np235 (by omega) (by omega)⟩

theorem F_exact (N : ℕ) (hN : 4 ≤ N) (he : N % 2 = 0) :
    (∃ p ∈ SF, p < N ∧ ¬ (N - p).Prime ∧ ¬ (2 * N - p).Prime) ↔
      N ∉ ({4, 6, 10, 22} : Finset ℕ) := by
  by_cases h : 30 ≤ N
  · exact ⟨fun _ => by simp; omega, fun _ => theoremF N h he⟩
  · have key : ∀ N < 30, 4 ≤ N → N % 2 = 0 →
        ((∃ p ∈ SF, p < N ∧ ¬ (N - p).Prime ∧ ¬ (2 * N - p).Prime) ↔
          N ∉ ({4, 6, 10, 22} : Finset ℕ)) := by decide +kernel
    exact key N (by omega) hN he

end LB6E28



end V22_LB6_E2_8
