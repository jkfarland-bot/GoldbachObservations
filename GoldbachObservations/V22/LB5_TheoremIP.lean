import Mathlib

namespace V22_LB5_TheoremIP


/-!
LB-5, v22 run15h_1229. E2-6 THEOREM IP (lanes/E2/E2-6/OBS.md s.2), general form.
c X p := #{primes q : p < q <= X - p}. For every even X >= 24 the values c X p over odd primes p <= X/2
take both parities. On even X in [6, 22] the statement fails exactly at X in {6, 8, 10, 16, 22}.
Not for circulation: J.S. decides.
-/

namespace LB5IP

/-- number of primes in (p, X - p] -/
def c (X p : ℕ) : ℕ := ((Finset.Ioc p (X - p)).filter Nat.Prime).card

/-- the statement of Theorem IP at X -/
def BothPar (X : ℕ) : Prop :=
  (∃ p, p.Prime ∧ p ≠ 2 ∧ p ≤ X / 2 ∧ c X p % 2 = 0) ∧
  (∃ p, p.Prime ∧ p ≠ 2 ∧ p ≤ X / 2 ∧ c X p % 2 = 1)

lemma pc_succ (n : ℕ) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + if (n + 1).Prime then 1 else 0 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

lemma card_Ioc_prime {a b : ℕ} (h : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card + Nat.primeCounting a = Nat.primeCounting b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs : Finset.Ioc a (n + 1) = insert (n + 1) (Finset.Ioc a n) := by
      ext x; simp; omega
    have hnm : n + 1 ∉ Finset.Ioc a n := by simp
    rw [hs, Finset.filter_insert, pc_succ]
    by_cases hp : (n + 1).Prime
    · simp only [hp, ite_true]
      rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · simp only [hp, ite_false]
      omega

/-- bridge: c X p = pi(X - p) - pi(p) when p <= X - p -/
lemma c_eq {X p : ℕ} (h : p ≤ X - p) :
    c X p + Nat.primeCounting p = Nat.primeCounting (X - p) := card_Ioc_prime h

lemma not_prime_of_dvd {q m : ℕ} (hd : q ∣ m) (hq : 2 ≤ q) (hm : q < m) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hd with h | h <;> omega

lemma ind (m : ℕ) : (if m.Prime then 1 else 0) ≤ 1 := by split_ifs <;> omega

theorem ip_ge38 (X : ℕ) (hX : 38 ≤ X) (he : Even X) : BothPar X := by
  obtain ⟨k, hk⟩ := he
  by_contra hcon
  -- if not both parities, all c X p (odd prime p <= X/2) have one parity e
  have hall : ∃ e, ∀ p, p.Prime → p ≠ 2 → p ≤ X / 2 → c X p % 2 = e := by
    unfold BothPar at hcon
    by_cases h0 : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ≤ X / 2 ∧ c X p % 2 = 0
    · refine ⟨0, fun p hp h2 hle => ?_⟩
      by_contra hne
      exact hcon ⟨h0, p, hp, h2, hle, by omega⟩
    · refine ⟨1, fun p hp h2 hle => ?_⟩
      by_contra hne
      exact h0 ⟨p, hp, h2, hle, by omega⟩
  obtain ⟨e, he⟩ := hall
  have e3 := he 3 (by norm_num) (by norm_num) (by omega)
  have e5 := he 5 (by norm_num) (by norm_num) (by omega)
  have e7 := he 7 (by norm_num) (by norm_num) (by omega)
  have e11 := he 11 (by norm_num) (by norm_num) (by omega)
  have e13 := he 13 (by norm_num) (by norm_num) (by omega)
  have e17 := he 17 (by norm_num) (by norm_num) (by omega)
  have e19 := he 19 (by norm_num) (by norm_num) (by omega)
  have b3 := c_eq (X := X) (p := 3) (by omega)
  have b5 := c_eq (X := X) (p := 5) (by omega)
  have b7 := c_eq (X := X) (p := 7) (by omega)
  have b11 := c_eq (X := X) (p := 11) (by omega)
  have b13 := c_eq (X := X) (p := 13) (by omega)
  have b17 := c_eq (X := X) (p := 17) (by omega)
  have b19 := c_eq (X := X) (p := 19) (by omega)
  have p3 : Nat.primeCounting 3 = 2 := by decide
  have p5 : Nat.primeCounting 5 = 3 := by decide
  have p7 : Nat.primeCounting 7 = 4 := by decide
  have p11 : Nat.primeCounting 11 = 5 := by decide
  have p13 : Nat.primeCounting 13 = 6 := by decide
  have p17 : Nat.primeCounting 17 = 7 := by decide
  have p19 : Nat.primeCounting 19 = 8 := by decide
  -- X - j = n + (19 - j), n = X - 19 odd
  set n := X - 19 with hn
  have hX3 : X - 3 = n + 16 := by omega
  have hX5 : X - 5 = n + 14 := by omega
  have hX7 : X - 7 = n + 12 := by omega
  have hX11 : X - 11 = n + 8 := by omega
  have hX13 : X - 13 = n + 6 := by omega
  have hX17 : X - 17 = n + 2 := by omega
  have hX19 : X - 19 = n := by omega
  -- even values n + 1, n + 3, ..., n + 15 are not prime
  have ev : ∀ j, j ≤ 7 → ¬ (n + (2 * j + 1)).Prime := fun j hj =>
    not_prime_of_dvd (q := 2) (by omega) (by norm_num) (by omega)
  have s : ∀ m, Nat.primeCounting (m + 1) = Nat.primeCounting m + if (m + 1).Prime then 1 else 0 :=
    pc_succ
  have n1 := ev 0 (by norm_num); have n3 := ev 1 (by norm_num); have n5 := ev 2 (by norm_num)
  have n7 := ev 3 (by norm_num); have n9 := ev 4 (by norm_num); have n11 := ev 5 (by norm_num)
  have n13 := ev 6 (by norm_num); have n15 := ev 7 (by norm_num)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add] at n1 n3 n5 n7 n9 n11 n13 n15
  have q1 : Nat.primeCounting (n + 1) = Nat.primeCounting n + (if (n + 1).Prime then 1 else 0) := s n
  have q2 : Nat.primeCounting (n + 2) = Nat.primeCounting (n + 1) + (if (n + 2).Prime then 1 else 0) := s (n + 1)
  have q3 : Nat.primeCounting (n + 3) = Nat.primeCounting (n + 2) + (if (n + 3).Prime then 1 else 0) := s (n + 2)
  have q4 : Nat.primeCounting (n + 4) = Nat.primeCounting (n + 3) + (if (n + 4).Prime then 1 else 0) := s (n + 3)
  have q5 : Nat.primeCounting (n + 5) = Nat.primeCounting (n + 4) + (if (n + 5).Prime then 1 else 0) := s (n + 4)
  have q6 : Nat.primeCounting (n + 6) = Nat.primeCounting (n + 5) + (if (n + 6).Prime then 1 else 0) := s (n + 5)
  have q7 : Nat.primeCounting (n + 7) = Nat.primeCounting (n + 6) + (if (n + 7).Prime then 1 else 0) := s (n + 6)
  have q8 : Nat.primeCounting (n + 8) = Nat.primeCounting (n + 7) + (if (n + 8).Prime then 1 else 0) := s (n + 7)
  have q9 : Nat.primeCounting (n + 9) = Nat.primeCounting (n + 8) + (if (n + 9).Prime then 1 else 0) := s (n + 8)
  have q10 : Nat.primeCounting (n + 10) = Nat.primeCounting (n + 9) + (if (n + 10).Prime then 1 else 0) := s (n + 9)
  have q11 : Nat.primeCounting (n + 11) = Nat.primeCounting (n + 10) + (if (n + 11).Prime then 1 else 0) := s (n + 10)
  have q12 : Nat.primeCounting (n + 12) = Nat.primeCounting (n + 11) + (if (n + 12).Prime then 1 else 0) := s (n + 11)
  have q13 : Nat.primeCounting (n + 13) = Nat.primeCounting (n + 12) + (if (n + 13).Prime then 1 else 0) := s (n + 12)
  have q14 : Nat.primeCounting (n + 14) = Nat.primeCounting (n + 13) + (if (n + 14).Prime then 1 else 0) := s (n + 13)
  have q15 : Nat.primeCounting (n + 15) = Nat.primeCounting (n + 14) + (if (n + 15).Prime then 1 else 0) := s (n + 14)
  have q16 : Nat.primeCounting (n + 16) = Nat.primeCounting (n + 15) + (if (n + 16).Prime then 1 else 0) := s (n + 15)
  rw [if_neg n1, Nat.add_zero] at q1
  rw [if_neg n3, Nat.add_zero] at q3
  rw [if_neg n5, Nat.add_zero] at q5
  rw [if_neg n7, Nat.add_zero] at q7
  rw [if_neg n9, Nat.add_zero] at q9
  rw [if_neg n11, Nat.add_zero] at q11
  rw [if_neg n13, Nat.add_zero] at q13
  rw [if_neg n15, Nat.add_zero] at q15
  rw [hX3] at b3; rw [hX5] at b5; rw [hX7] at b7; rw [hX11] at b11; rw [hX13] at b13
  rw [hX17] at b17
  have i2 := ind (n + 2); have i4 := ind (n + 4); have i6 := ind (n + 6); have i8 := ind (n + 8)
  have i10 := ind (n + 10); have i12 := ind (n + 12); have i14 := ind (n + 14); have i16 := ind (n + 16)
  rw [p3] at b3; rw [p5] at b5; rw [p7] at b7; rw [p11] at b11; rw [p13] at b13; rw [p17] at b17; rw [p19] at b19
  clear_value n
  clear he s ev hcon
  generalize c X 3 = C3 at *; generalize c X 5 = C5 at *; generalize c X 7 = C7 at *; generalize c X 11 = C11 at *
  generalize c X 13 = C13 at *; generalize c X 17 = C17 at *; generalize c X 19 = C19 at *
  generalize Nat.primeCounting (n + 16) = A16 at *
  generalize Nat.primeCounting (n + 15) = A15 at *
  generalize Nat.primeCounting (n + 14) = A14 at *
  generalize Nat.primeCounting (n + 13) = A13 at *
  generalize Nat.primeCounting (n + 12) = A12 at *
  generalize Nat.primeCounting (n + 11) = A11 at *
  generalize Nat.primeCounting (n + 10) = A10 at *
  generalize Nat.primeCounting (n + 9) = A9 at *
  generalize Nat.primeCounting (n + 8) = A8 at *
  generalize Nat.primeCounting (n + 7) = A7 at *
  generalize Nat.primeCounting (n + 6) = A6 at *
  generalize Nat.primeCounting (n + 5) = A5 at *
  generalize Nat.primeCounting (n + 4) = A4 at *
  generalize Nat.primeCounting (n + 3) = A3 at *
  generalize Nat.primeCounting (n + 2) = A2 at *
  generalize Nat.primeCounting (n + 1) = A1 at *
  generalize Nat.primeCounting n = A0 at *
  -- parity forcing: X-3, X-5, X-11, X-17 prime; exactly one of X-7, X-9 and of X-13, X-15
  have P16 : (n + 16).Prime := by
    by_contra h; rw [if_neg h] at q16; omega
  have P14 : (n + 14).Prime := by
    by_contra h; rw [if_neg h] at q14; omega
  have P8 : (n + 8).Prime := by
    by_contra h; rw [if_neg h] at q8; omega
  have P2 : (n + 2).Prime := by
    by_contra h; rw [if_neg h] at q2; omega
  -- mod 3: X = 1 mod 3
  have m3 : X % 3 = 1 := by
    rcases (by omega : X % 3 = 0 ∨ X % 3 = 1 ∨ X % 3 = 2) with h | h | h
    · exact absurd P16 (not_prime_of_dvd (q := 3) (by omega) (by norm_num) (by omega))
    · exact h
    · exact absurd P14 (not_prime_of_dvd (q := 3) (by omega) (by norm_num) (by omega))
  have N12 : ¬ (n + 12).Prime := not_prime_of_dvd (q := 3) (by omega) (by norm_num) (by omega)
  have N6 : ¬ (n + 6).Prime := not_prime_of_dvd (q := 3) (by omega) (by norm_num) (by omega)
  rw [if_neg N12] at q12; rw [if_neg N6] at q6
  have P10 : (n + 10).Prime := by
    by_contra h; rw [if_neg h] at q10; omega
  have P4 : (n + 4).Prime := by
    by_contra h; rw [if_neg h] at q4; omega
  -- mod 5: one of X-3, X-5, X-9, X-11, X-15, X-17 is a multiple of 5 above 5
  rcases (by omega : X % 5 = 0 ∨ X % 5 = 1 ∨ X % 5 = 2 ∨ X % 5 = 3 ∨ X % 5 = 4) with h | h | h | h | h
  · exact not_prime_of_dvd (q := 5) (by omega) (by norm_num) (by omega) P14
  · exact not_prime_of_dvd (q := 5) (by omega) (by norm_num) (by omega) P8
  · exact not_prime_of_dvd (q := 5) (by omega) (by norm_num) (by omega) P2
  · exact not_prime_of_dvd (q := 5) (by omega) (by norm_num) (by omega) P16
  · exact not_prime_of_dvd (q := 5) (by omega) (by norm_num) (by omega) P10

/-- bounded (decidable) form of BothPar -/
def BothParB (X : ℕ) : Prop :=
  (∃ p < X / 2 + 1, p.Prime ∧ p ≠ 2 ∧ c X p % 2 = 0) ∧
  (∃ p < X / 2 + 1, p.Prime ∧ p ≠ 2 ∧ c X p % 2 = 1)

instance (X : ℕ) : Decidable (BothParB X) := by unfold BothParB; infer_instance

lemma bp_iff (X : ℕ) : BothPar X ↔ BothParB X := by
  unfold BothPar BothParB
  constructor
  · rintro ⟨⟨p, h1, h2, h3, h4⟩, ⟨q, g1, g2, g3, g4⟩⟩
    exact ⟨⟨p, by omega, h1, h2, h4⟩, ⟨q, by omega, g1, g2, g4⟩⟩
  · rintro ⟨⟨p, h3, h1, h2, h4⟩, ⟨q, g3, g1, g2, g4⟩⟩
    exact ⟨⟨p, h1, h2, by omega, h4⟩, ⟨q, g1, g2, by omega, g4⟩⟩

/-- the finite part: even X in [6, 36] -/
theorem small_check : ∀ X, X < 37 → 6 ≤ X → X % 2 = 0 →
    (BothParB X ↔ X ∉ ({6, 8, 10, 16, 22} : Finset ℕ)) := by
  decide +kernel

/-- THEOREM IP (E2-6), general form: every even X >= 24 -/
theorem theoremIP (X : ℕ) (hX : 24 ≤ X) (he : Even X) : BothPar X := by
  by_cases h : 38 ≤ X
  · exact ip_ge38 X h he
  · obtain ⟨k, hk⟩ := he
    rw [bp_iff]
    exact (small_check X (by omega) (by omega) (by omega)).2 (by simp; omega)

/-- exact exception set on all even X >= 6 -/
theorem theoremIP_exact (X : ℕ) (h6 : 6 ≤ X) (he : Even X) :
    BothPar X ↔ X ∉ ({6, 8, 10, 16, 22} : Finset ℕ) := by
  by_cases h : 24 ≤ X
  · exact ⟨fun _ => by simp; omega, fun _ => theoremIP X h he⟩
  · obtain ⟨k, hk⟩ := he
    rw [bp_iff]
    exact small_check X (by omega) h6 (by omega)

/-- which parity fails at the exceptions: no odd c at 6, 10, 16, 22; no even c at 8 -/
theorem exceptions_detail :
    (∀ X ∈ ({6, 10, 16, 22} : Finset ℕ), ∀ p < X / 2 + 1, p.Prime → p ≠ 2 → c X p % 2 = 0) ∧
    (∀ p < 8 / 2 + 1, p.Prime → p ≠ 2 → c 8 p % 2 = 1) := by
  decide +kernel

/-- the requested finite core E2-6 (R1), pi form: every even X in [38, 4000] -/
theorem E2_6_R1 (X : ℕ) (h1 : 38 ≤ X) (he : Even X) :
    (∃ p, p.Prime ∧ p ≠ 2 ∧ p ≤ X / 2 ∧ (Nat.primeCounting (X - p) - Nat.primeCounting p) % 2 = 0) ∧
    (∃ p, p.Prime ∧ p ≠ 2 ∧ p ≤ X / 2 ∧ (Nat.primeCounting (X - p) - Nat.primeCounting p) % 2 = 1) := by
  obtain ⟨⟨p, h1, h2, h3, h4⟩, ⟨q, g1, g2, g3, g4⟩⟩ := theoremIP X (by omega) he
  have hp := c_eq (X := X) (p := p) (by omega)
  have hq := c_eq (X := X) (p := q) (by omega)
  exact ⟨⟨p, h1, h2, h3, by omega⟩, ⟨q, g1, g2, g3, by omega⟩⟩

end LB5IP



end V22_LB5_TheoremIP
