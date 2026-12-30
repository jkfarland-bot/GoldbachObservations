import Mathlib

namespace V22_LB8_E1_14_E4_2


/-! E1-14 (R2) and E4-2 (R1), (R3) (lean/REQUESTS.md). LB-8, v22 run15h_1229. Templates: LB-6 E1_12.lean (ptest bridge,
Bool checker, decide +kernel) and LB-6 E2_8.lean (residue cover transported by omega). Not for circulation: J.S. decides. -/

namespace LB8E114

set_option maxRecDepth 100000

def ptest (n : ℕ) : Bool :=
  2 ≤ n && (List.range 78).all (fun j => n < (j + 2) * (j + 2) || n % (j + 2) != 0)

theorem ptest_iff (n : ℕ) (h : n < 6400) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    have h80 : m < 80 := by nlinarith
    have hm : m - 2 + 2 = m := by omega
    rcases hall (m - 2) (by omega) with h' | h'
    · rw [hm] at h'; omega
    · rw [hm] at h'; exact h' (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun j _ => ?_⟩
    by_cases hlt : n < (j + 2) * (j + 2)
    · exact Or.inl hlt
    · right
      intro hmod
      exact hall (j + 2) (by omega) (Nat.le_sqrt.mpr (by omega)) (Nat.dvd_of_mod_eq_zero hmod)

/-! ## E1-14 (R2): R_41# finite part -/

def E41 : List ℕ := [10, 16, 22, 26, 28, 34, 36, 40, 46, 50, 52, 56, 58, 64, 66, 70, 76, 78, 82, 86, 88, 92, 94]

def exB (N : ℕ) : Bool :=
  (List.range N).any (fun p => ptest p && decide (N < 2 * p) && Nat.gcd (N - p) 304250263527210 == 1)

theorem chk41 : (List.range 2001).all (fun N => N % 2 == 1 || N < 4 || (exB N == !(E41.contains N))) = true := by
  decide +kernel

/-- E1-14 (R2): for even N in [4, 2000]: some prime p, N < 2p, p < N, gcd(N - p, 41#) = 1 iff N is not in E41. -/
theorem R41 (N : ℕ) (h4 : 4 ≤ N) (h2 : N ≤ 2000) (he : N % 2 = 0) :
    (∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 304250263527210) ↔ N ∉ E41 := by
  have hc := List.all_eq_true.1 chk41 N (List.mem_range.2 (by omega))
  simp only [show (N % 2 == 1) = false by simp; omega, show decide (N < 4) = false by simp; omega,
    Bool.false_or, beq_iff_eq] at hc
  have hx : (∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 304250263527210) ↔ exB N = true := by
    unfold exB
    rw [List.any_eq_true]
    constructor
    · rintro ⟨p, hp, h1, h3, hcop⟩
      refine ⟨p, List.mem_range.2 h3, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨(ptest_iff p (by omega)).2 hp, h1⟩, hcop⟩
    · rintro ⟨p, hp, hb⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      exact ⟨p, (ptest_iff p (by have := List.mem_range.1 hp; omega)).1 hb.1.1, hb.1.2,
        List.mem_range.1 hp, hb.2⟩
  rw [hx, hc, ← List.contains_iff_mem]
  cases E41.contains N <;> simp

end LB8E114

namespace LB8E42

open LB8E114

theorem not_prime_of_mod3 (x : ℕ) (h : x % 3 = 0) (h7 : 7 ≤ x) : ¬ x.Prime := fun hp => by
  have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h)); omega

theorem not_prime_of_mod5 (x : ℕ) (h : x % 5 = 0) (h7 : 7 ≤ x) : ¬ x.Prime := fun hp => by
  have := (Nat.Prime.eq_one_or_self_of_dvd hp 5 (Nat.dvd_of_mod_eq_zero h)); omega

def D : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

/-- K2 cover mod 30 (integers read as r + 60 - d etc. to stay in N). -/
theorem cover : ∀ r < 30, r % 2 = 0 → ∃ d ∈ D,
    ((r + 60 - d) % 3 = 0 ∨ (r + 60 - d) % 5 = 0) ∧ ((r + d) % 3 = 0 ∨ (r + d) % 5 = 0) ∧
    ((2 * r + 60 - d) % 3 = 0 ∨ (2 * r + 60 - d) % 5 = 0) := by decide

theorem D_prime : ∀ d ∈ D, d.Prime ∧ d ≠ 2 ∧ d ≤ 31 := by
  simp only [D, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

def K2 (N : ℕ) : Prop := ∃ d, d.Prime ∧ d ≠ 2 ∧ d ≤ N - 4 ∧ ¬ (N - d).Prime ∧ ¬ (N + d).Prime ∧ ¬ (2 * N - d).Prime

/-- E4-2 (R1), general: every even N >= 38 has an odd prime d <= 31 with N - d, N + d, 2N - d not prime. -/
theorem K2_large (N : ℕ) (he : N % 2 = 0) (h : 38 ≤ N) : ∃ d ∈ D, K2 N ∧ (d ≤ 31) := by
  obtain ⟨d, hd, h1, h2, h3⟩ := cover (N % 30) (Nat.mod_lt _ (by norm_num)) (by omega)
  obtain ⟨hp, h2', h31⟩ := D_prime d hd
  have hd3 := hp.two_le
  refine ⟨d, hd, ⟨d, hp, h2', by omega, ?_, ?_, ?_⟩, h31⟩
  · rcases h1 with h1 | h1
    · exact not_prime_of_mod3 _ (by omega) (by omega)
    · exact not_prime_of_mod5 _ (by omega) (by omega)
  · rcases h2 with h2 | h2
    · exact not_prime_of_mod3 _ (by omega) (by omega)
    · exact not_prime_of_mod5 _ (by omega) (by omega)
  · rcases h3 with h3 | h3
    · exact not_prime_of_mod3 _ (by omega) (by omega)
    · exact not_prime_of_mod5 _ (by omega) (by omega)

def L7 : List ℕ := [8, 10, 14, 16, 22, 26, 34]

def k2B (N : ℕ) : Bool := (List.range N).any (fun d => ptest d && d != 2 && decide (d ≤ N - 4) &&
  !ptest (N - d) && !ptest (N + d) && !ptest (2 * N - d))

theorem chkK2 : (List.range 38).all (fun N => N % 2 == 1 || N < 8 || (k2B N == !(L7.contains N))) = true := by
  decide +kernel

/-- E4-2 (R1), exact: for even N >= 8, K2 N iff N is not in {8, 10, 14, 16, 22, 26, 34}. -/
theorem K2_exact (N : ℕ) (he : N % 2 = 0) (h8 : 8 ≤ N) : K2 N ↔ N ∉ L7 := by
  by_cases hN : 38 ≤ N
  · obtain ⟨d, -, hK, -⟩ := K2_large N he hN
    have : N ∉ L7 := fun hm => by simp [L7] at hm; omega
    simp [hK, this]
  · have hc := List.all_eq_true.1 chkK2 N (List.mem_range.2 (by omega))
    simp only [show (N % 2 == 1) = false by simp; omega, show decide (N < 8) = false by simp; omega,
      Bool.false_or, beq_iff_eq] at hc
    have hx : K2 N ↔ k2B N = true := by
      unfold K2 k2B
      rw [List.any_eq_true]
      constructor
      · rintro ⟨d, hp, h2, hd, ha, hb, hc⟩
        refine ⟨d, List.mem_range.2 (by omega), ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true']
        refine ⟨⟨⟨⟨⟨(ptest_iff d (by omega)).2 hp, h2⟩, hd⟩, ?_⟩, ?_⟩, ?_⟩
        · cases hq : ptest (N - d)
          · rfl
          · exact absurd ((ptest_iff _ (by omega)).1 hq) ha
        · cases hq : ptest (N + d)
          · rfl
          · exact absurd ((ptest_iff _ (by omega)).1 hq) hb
        · cases hq : ptest (2 * N - d)
          · rfl
          · exact absurd ((ptest_iff _ (by omega)).1 hq) hc
      · rintro ⟨d, hdm, hb⟩
        have hdN := List.mem_range.1 hdm
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hb
        obtain ⟨⟨⟨⟨⟨hp, h2⟩, hd⟩, ha⟩, hb'⟩, hc'⟩ := hb
        refine ⟨d, (ptest_iff d (by omega)).1 hp, h2, hd, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
        · rw [(ptest_iff _ (by omega)).2 hq] at ha; exact absurd ha (by simp)
        · rw [(ptest_iff _ (by omega)).2 hq] at hb'; exact absurd hb' (by simp)
        · rw [(ptest_iff _ (by omega)).2 hq] at hc'; exact absurd hc' (by simp)
    rw [hx, hc, ← List.contains_iff_mem]
    cases L7.contains N <;> simp

/-- E4-2 (R3), the mod-5 core: for even X >= 64, not all of X-5, X-7, X-13, X-19, X-31 are prime. -/
theorem K3_core (X : ℕ) (h : 64 ≤ X) :
    ¬ ((X - 5).Prime ∧ (X - 7).Prime ∧ (X - 13).Prime ∧ (X - 19).Prime ∧ (X - 31).Prime) := by
  rintro ⟨h1, h2, h3, h4, h5⟩
  have : X % 5 = 0 ∨ X % 5 = 1 ∨ X % 5 = 2 ∨ X % 5 = 3 ∨ X % 5 = 4 := by omega
  rcases this with h0 | h0 | h0 | h0 | h0
  · exact not_prime_of_mod5 _ (by omega) (by omega) h1
  · exact not_prime_of_mod5 _ (by omega) (by omega) h5
  · exact not_prime_of_mod5 _ (by omega) (by omega) h2
  · exact not_prime_of_mod5 _ (by omega) (by omega) h3
  · exact not_prime_of_mod5 _ (by omega) (by omega) h4

end LB8E42



end V22_LB8_E1_14_E4_2
