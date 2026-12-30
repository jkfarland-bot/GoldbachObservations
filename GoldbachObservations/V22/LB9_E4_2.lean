import Mathlib

namespace V22_LB9_E4_2


/-! E4-2 requests (lean/REQUESTS.md; lanes/E4/E4-2/LAB.md K3, K4). LB-9, v22 run15h_1229. Not for circulation: J.S. decides.
Definitions P, c as in lean/LB-7/P6A.lean (LB-7). L'(N) is taken inside P: {p in P : 2p <= N, N - p prime}
(the LAB definition {p <= N/2 : p, N - p prime} restricted to odd p; only P \ S, a subset of P, is compared with it). -/

namespace LB9E42

/-- P = {p prime : 3 <= p <= N - 3}. -/
def P (N : ℕ) : Finset ℕ := (Finset.range (N - 2)).filter (fun p => 3 ≤ p ∧ p.Prime)

/-- class count c_d(S; N) = #{s in S : s = N mod d}. -/
def c (d N : ℕ) (S : Finset ℕ) : ℕ := (S.filter (fun s => s % d = N % d)).card

/-- L'(N): lower members of the Goldbach partitions of N (odd). -/
def L' (N : ℕ) : Finset ℕ := (P N).filter (fun p => 2 * p ≤ N ∧ (N - p).Prime)

lemma mem_P {N s : ℕ} : s ∈ P N ↔ s < N - 2 ∧ 3 ≤ s ∧ s.Prime := by
  simp [P]

/-- K4 (U), "if": deleting only lower partition members keeps every class count at N for odd 3 <= d < N/2. -/
theorem U_if (N : ℕ) (S : Finset ℕ) (hSP : S ⊆ P N) (hL : P N \ S ⊆ L' N) (d : ℕ) (hd : 3 ≤ d) (hdN : 2 * d < N) :
    c d N S = c d N (P N) := by
  unfold c
  congr 1
  apply Finset.Subset.antisymm (Finset.monotone_filter_left _ hSP)
  intro s hs
  rw [Finset.mem_filter] at hs ⊢
  refine ⟨?_, hs.2⟩
  by_contra hns
  have hl := hL (Finset.mem_sdiff.2 ⟨hs.1, hns⟩)
  simp only [L', Finset.mem_filter, mem_P] at hl
  obtain ⟨⟨h1, _, _⟩, h2, h3⟩ := hl
  have hdv : d ∣ N - s := (Nat.modEq_iff_dvd' (by omega)).1 hs.2
  rcases h3.eq_one_or_self_of_dvd d hdv with h' | h' <;> omega

/-- the strict-count step: an element of P \ S in the class N mod d lowers c_d. -/
lemma lt_of_missing (N d : ℕ) (S : Finset ℕ) (hSP : S ⊆ P N) (s : ℕ) (hs : s ∈ P N) (hns : s ∉ S)
    (hdv : d ∣ N - s) (hsN : s ≤ N) : c d N S < c d N (P N) := by
  unfold c
  apply Finset.card_lt_card
  refine ⟨Finset.monotone_filter_left _ hSP, fun hsub => ?_⟩
  have hmem : s ∈ (P N).filter (fun t => t % d = N % d) :=
    Finset.mem_filter.2 ⟨hs, ((Nat.modEq_iff_dvd' hsN).2 hdv)⟩
  exact hns (Finset.mem_filter.1 (hsub hmem)).1

/-- K4 (U), "only if": keeping every class count at N for odd 3 <= d < N/2 forces P \ S ⊆ L'(N). -/
theorem U_onlyif (N : ℕ) (hN : N % 2 = 0) (S : Finset ℕ) (hSP : S ⊆ P N)
    (hc : ∀ d, 3 ≤ d → 2 * d < N → d % 2 = 1 → c d N S = c d N (P N)) : P N \ S ⊆ L' N := by
  intro s hs
  obtain ⟨hsP, hns⟩ := Finset.mem_sdiff.1 hs
  obtain ⟨hs1, hs2, hs3⟩ := mem_P.1 hsP
  have hodd : s % 2 = 1 := Nat.odd_iff.1 (hs3.odd_of_ne_two (by omega))
  by_contra hnL
  have hnL' : ¬ (2 * s ≤ N ∧ (N - s).Prime) := fun h => hnL (Finset.mem_filter.2 ⟨hsP, h⟩)
  -- find an odd d, 3 <= d, 2d < N, d | N - s
  obtain ⟨d, hd3, hdN, hdodd, hdv⟩ : ∃ d, 3 ≤ d ∧ 2 * d < N ∧ d % 2 = 1 ∧ d ∣ N - s := by
    by_cases hpr : (N - s).Prime
    · refine ⟨N - s, by omega, ?_, by omega, dvd_refl _⟩
      have : ¬ 2 * s ≤ N := fun h => hnL' ⟨h, hpr⟩
      omega
    · set m := N - s with hm
      have hm1 : m ≠ 1 := by omega
      have hmp := Nat.minFac_prime hm1
      have hsq := Nat.minFac_sq_le_self (by omega) hpr
      have hmd := Nat.minFac_dvd m
      have hm2 : m.minFac ≠ 2 := by
        intro h2
        rw [h2] at hmd
        omega
      have hmodd : m.minFac % 2 = 1 := Nat.odd_iff.1 (hmp.odd_of_ne_two hm2)
      have hm3 : 3 ≤ m.minFac := by have := hmp.two_le; omega
      refine ⟨m.minFac, hm3, ?_, hmodd, hmd⟩
      have : 3 * m.minFac ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm3
      omega
  have := lt_of_missing N d S hSP s hsP hns hdv (by omega)
  have := hc d hd3 hdN hdodd
  omega

/-- K4 (U): for S ⊆ P(N), N even: c_d(S) = c_d(P) for all odd 3 <= d < N/2  iff  P \ S ⊆ L'(N). -/
theorem U (N : ℕ) (hN : N % 2 = 0) (S : Finset ℕ) (hSP : S ⊆ P N) :
    (∀ d, 3 ≤ d → 2 * d < N → d % 2 = 1 → c d N S = c d N (P N)) ↔ P N \ S ⊆ L' N :=
  ⟨U_onlyif N hN S hSP, fun hL d hd hdN _ => U_if N S hSP hL d hd hdN⟩

/-- K4 uniqueness (request R2): with r_S(N) = 0 in addition, S = P \ L'(N) (= LB-7's DELLO'). -/
theorem U_unique (N : ℕ) (hN : N % 2 = 0) (S : Finset ℕ) (hSP : S ⊆ P N)
    (hc : ∀ d, 3 ≤ d → 2 * d < N → d % 2 = 1 → c d N S = c d N (P N))
    (hr : ∀ s ∈ S, ∀ t ∈ S, s + t ≠ N) : S = P N \ L' N := by
  have hL := U_onlyif N hN S hSP hc
  ext s
  constructor
  · intro hs
    refine Finset.mem_sdiff.2 ⟨hSP hs, fun hsL => ?_⟩
    simp only [L', Finset.mem_filter, mem_P] at hsL
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hsL
    have hqP : N - s ∈ P N := mem_P.2 ⟨by omega, by have := h5.two_le; omega, h5⟩
    by_cases heq : 2 * s = N
    · exact hr s hs s hs (by omega)
    · have hqS : N - s ∈ S := by
        by_contra hq
        have := hL (Finset.mem_sdiff.2 ⟨hqP, hq⟩)
        simp only [L', Finset.mem_filter] at this
        omega
      exact hr s hs (N - s) hqS (by omega)
  · intro hs
    obtain ⟨hsP, hsL⟩ := Finset.mem_sdiff.1 hs
    by_contra hns
    exact hsL (hL (Finset.mem_sdiff.2 ⟨hsP, hns⟩))

/-! K3 (iii) for the covers BOTH and UP' (request R3 beyond the mod-5 core). c_S(X, p) = #{q in S : p < q <= X - p}. -/

/-- BOTH(X) = P minus both members of every partition. -/
def BOTH (X q : ℕ) : Prop := q.Prime ∧ 3 ≤ q ∧ q + 3 ≤ X ∧ ¬ (X - q).Prime
/-- UP'(X) = P minus the upper members N - p, p in L'. -/
def UP (X q : ℕ) : Prop := q.Prime ∧ 3 ≤ q ∧ q + 3 ≤ X ∧ ¬ (X ≤ 2 * q ∧ (X - q).Prime)

instance (X q : ℕ) : Decidable (BOTH X q) := by unfold BOTH; infer_instance
instance (X q : ℕ) : Decidable (UP X q) := by unfold UP; infer_instance

def cB (X p : ℕ) : ℕ := ∑ q ∈ Finset.Ioc p (X - p), if BOTH X q then 1 else 0
def cU (X p : ℕ) : ℕ := ∑ q ∈ Finset.Ioc p (X - p), if UP X q then 1 else 0

/-- peel two from each end of (p, X - p]. -/
lemma peel (g : ℕ → ℕ) (p X : ℕ) (h : 2 * p + 4 ≤ X) :
    ∑ q ∈ Finset.Ioc p (X - p), g q =
      ∑ q ∈ Finset.Ioc (p + 2) (X - (p + 2)), g q + g (p + 1) + g (p + 2) + g (X - p - 1) + g (X - p) := by
  have e1 := Finset.sum_Ioc_consecutive g (show p ≤ p + 2 by omega) (show p + 2 ≤ X - p by omega)
  have e2 := Finset.sum_Ioc_consecutive g (show p + 2 ≤ X - (p + 2) by omega) (show X - (p + 2) ≤ X - p by omega)
  have e3 : ∑ q ∈ Finset.Ioc p (p + 2), g q = g (p + 1) + g (p + 2) := by
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]; simp
  have e4 : ∑ q ∈ Finset.Ioc (X - (p + 2)) (X - p), g q = g (X - p - 1) + g (X - p) := by
    have : X - p = X - (p + 2) + 1 + 1 := by omega
    rw [this, Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
    simp only [Finset.Ioc_self, Finset.sum_empty, zero_add]
    congr 2
  omega

lemma even_not_prime (n : ℕ) (h4 : 4 ≤ n) (he : n % 2 = 0) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega

/-- twin step for BOTH: c_BOTH(X, p) = c_BOTH(X, p + 2) + [X - (p + 2) not prime]. -/
theorem stepB (X p : ℕ) (hX : X % 2 = 0) (hp : p.Prime) (hp2 : (p + 2).Prime) (hp3 : 3 ≤ p) (h : 2 * p + 4 ≤ X) :
    cB X p = cB X (p + 2) + (if (X - (p + 2)).Prime then 0 else 1) := by
  have hpo : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  unfold cB
  rw [peel _ p X h]
  have g1 : ¬ BOTH X (p + 1) := fun hb => even_not_prime (p + 1) (by omega) (by omega) hb.1
  have g3 : ¬ BOTH X (X - p - 1) := fun hb => even_not_prime (X - p - 1) (by omega) (by omega) hb.1
  have g4 : ¬ BOTH X (X - p) := fun hb => hb.2.2.2 (by rw [show X - (X - p) = p by omega]; exact hp)
  have g2 : BOTH X (p + 2) ↔ ¬ (X - (p + 2)).Prime := ⟨fun hb => hb.2.2.2, fun hn => ⟨hp2, by omega, by omega, hn⟩⟩
  simp only [g1, g3, g4, ite_false, add_zero]
  by_cases hq : (X - (p + 2)).Prime
  · simp [g2, hq]
  · simp [g2, hq]

/-- K3 (iii) BOTH, general: for every even X >= 64 both parities of c_BOTH(X, p) occur among the primes p <= 31. -/
theorem K3_BOTH (X : ℕ) (hX : X % 2 = 0) (h64 : 64 ≤ X) :
    ∃ p p', p.Prime ∧ p'.Prime ∧ 3 ≤ p ∧ 3 ≤ p' ∧ p ≤ 31 ∧ p' ≤ 31 ∧ cB X p % 2 ≠ cB X p' % 2 := by
  by_contra hc'
  have hc : ∀ p p', p.Prime → p'.Prime → 3 ≤ p → 3 ≤ p' → p ≤ 31 → p' ≤ 31 → cB X p % 2 = cB X p' % 2 := by
    intro p p' h1 h2 h3 h4 h5 h6
    by_contra h7
    exact hc' ⟨p, p', h1, h2, h3, h4, h5, h6, h7⟩
  have key : ∀ p, p.Prime → (p + 2).Prime → 3 ≤ p → p + 2 ≤ 31 → (X - (p + 2)).Prime := by
    intro p hp hp2 hp3 hp31
    have hs := stepB X p hX hp hp2 hp3 (by omega)
    have := hc p (p + 2) hp hp2 hp3 (by omega) (by omega) hp31
    by_contra hq
    simp only [hq, ite_false] at hs
    omega
  have a5 := key 3 (by norm_num) (by norm_num) le_rfl (by norm_num)
  have a7 := key 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a13 := key 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a19 := key 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a31 := key 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f : ∀ k, k ≤ 31 → (X - k).Prime → (X - k) % 5 ≠ 0 := by
    intro k hk hpr h0
    rcases hpr.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have b5 : (X - 5) % 5 ≠ 0 := f 5 (by norm_num) a5
  have b7 : (X - 7) % 5 ≠ 0 := f 7 (by norm_num) a7
  have b13 : (X - 13) % 5 ≠ 0 := f 13 (by norm_num) a13
  have b19 : (X - 19) % 5 ≠ 0 := f 19 (by norm_num) a19
  have b31 : (X - 31) % 5 ≠ 0 := f 31 (by norm_num) a31
  have hr : X % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases hx : X % 5 <;> omega

/-- K3 (iii) UP', general: for every even X >= 12, c_UP'(X, 3) = c_UP'(X, 5) + 1. -/
theorem K3_UP (X : ℕ) (hX : X % 2 = 0) (h12 : 12 ≤ X) : cU X 3 = cU X 5 + 1 := by
  unfold cU
  rw [peel _ 3 X (by omega)]
  have g1 : ¬ UP X 4 := fun hb => even_not_prime 4 le_rfl rfl hb.1
  have g2 : UP X 5 := ⟨by norm_num, by norm_num, by omega, fun h => by omega⟩
  have g3 : ¬ UP X (X - 3 - 1) := fun hb => even_not_prime (X - 3 - 1) (by omega) (by omega) hb.1
  have g4 : ¬ UP X (X - 3) := fun hb => hb.2.2.2 ⟨by omega, by rw [show X - (X - 3) = 3 by omega]; norm_num⟩
  simp only [show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl, g1, g2, g3, g4, ite_false, ite_true, add_zero]

/-- corollary: the UP' word has both parities (at p = 3, 5) for every even X >= 12. -/
theorem K3_UP_both (X : ℕ) (hX : X % 2 = 0) (h12 : 12 ≤ X) : cU X 3 % 2 ≠ cU X 5 % 2 := by
  rw [K3_UP X hX h12]; omega

/-! Exact forms over all even X >= 8 (exception lists as in LAB.md K3 (iii)). -/

def ptest (n : ℕ) : Bool :=
  2 ≤ n && (List.range 78).all (fun j => n < (j + 2) * (j + 2) || n % (j + 2) != 0)

/-- LB-6's bridge (lean/LB-6/E1_12.lean), copied. -/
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

def cBb (X p : ℕ) : ℕ := ∑ q ∈ Finset.Ioc p (X - p),
  if (ptest q && decide (3 ≤ q) && decide (q + 3 ≤ X) && !ptest (X - q)) = true then 1 else 0

lemma cB_eq (X p : ℕ) (hX : X < 6400) : cB X p = cBb X p := by
  unfold cB cBb
  apply Finset.sum_congr rfl
  intro q hq
  have hqX : q ≤ X := by have := (Finset.mem_Ioc.1 hq).2; omega
  have e : BOTH X q ↔ (ptest q && decide (3 ≤ q) && decide (q + 3 ≤ X) && !ptest (X - q)) = true := by
    simp only [BOTH, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← ptest_iff q (by omega),
      ← ptest_iff (X - q) (by omega), Bool.not_eq_true, and_assoc]
  simp only [e]

/-- IP for the cover S at X: two odd primes p, p' < X/2 with different parities of c_S(X, .). -/
def IPB (X : ℕ) : Prop := ∃ p p', p.Prime ∧ p'.Prime ∧ 3 ≤ p ∧ 3 ≤ p' ∧ 2 * p < X ∧ 2 * p' < X ∧ cB X p % 2 ≠ cB X p' % 2
def IPU (X : ℕ) : Prop := ∃ p p', p.Prime ∧ p'.Prime ∧ 3 ≤ p ∧ 3 ≤ p' ∧ 2 * p < X ∧ 2 * p' < X ∧ cU X p % 2 ≠ cU X p' % 2

def ipbB (X : ℕ) : Bool := (List.range 32).any (fun p => (List.range 32).any (fun p' =>
  ptest p && ptest p' && decide (3 ≤ p) && decide (3 ≤ p') && decide (2 * p < X) && decide (2 * p' < X) &&
  (cBb X p % 2 != cBb X p' % 2)))

lemma IPB_iff_small (X : ℕ) (hX : X < 64) : IPB X ↔ ipbB X = true := by
  simp only [IPB, ipbB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨p, p', h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨p, by omega, p', by omega, ⟨⟨⟨⟨⟨⟨(ptest_iff p (by omega)).2 h1, (ptest_iff p' (by omega)).2 h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ?_⟩⟩
    rwa [← cB_eq X p (by omega), ← cB_eq X p' (by omega)]
  · rintro ⟨p, hp, p', hp', ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩
    refine ⟨p, p', (ptest_iff p (by omega)).1 h1, (ptest_iff p' (by omega)).1 h2, h3, h4, h5, h6, ?_⟩
    rwa [cB_eq X p (by omega), cB_eq X p' (by omega)]

set_option maxHeartbeats 0 in
theorem small_BOTH : (List.range 64).all (fun X => X % 2 != 0 || X < 8 ||
    (ipbB X == !([8, 10, 12, 18, 24].contains X))) = true := by decide +kernel

/-- K3 (iii) BOTH, exact: for even X >= 8, both parities of c_BOTH(X, p) occur among odd primes p < X/2 iff
X not in {8, 10, 12, 18, 24}. -/
theorem K3_BOTH_exact (X : ℕ) (hX : X % 2 = 0) (h8 : 8 ≤ X) : IPB X ↔ X ∉ [8, 10, 12, 18, 24] := by
  rcases lt_or_ge X 64 with hl | hl
  · rw [IPB_iff_small X hl]
    have := List.all_eq_true.1 small_BOTH X (List.mem_range.2 hl)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with (h | h) | h
    · omega
    · omega
    · rw [h]; simp
  · obtain ⟨p, p', h1, h2, h3, h4, h5, h6, h7⟩ := K3_BOTH X hX hl
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun _ => by omega, fun _ => ⟨p, p', h1, h2, h3, h4, by omega, by omega, h7⟩⟩

/-- K3 (iii) UP', exact: for even X >= 8, IP holds for UP' iff X not in {8, 10}. -/
theorem K3_UP_exact (X : ℕ) (hX : X % 2 = 0) (h8 : 8 ≤ X) : IPU X ↔ X ∉ [8, 10] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨p, p', h1, h2, h3, h4, h5, h6, h7⟩ hx
    have e : ∀ r, r.Prime → 3 ≤ r → 2 * r < X → r = 3 := by
      intro r hr h3 h5
      have : r = 3 ∨ r = 4 := by omega
      rcases this with h | h
      · exact h
      · subst h; exact absurd hr (by norm_num)
    exact h7 (by rw [e p h1 h3 h5, e p' h2 h4 h6])
  · intro hx
    exact ⟨3, 5, by norm_num, by norm_num, le_rfl, by norm_num, by omega, by omega, K3_UP_both X hX (by omega)⟩

end LB9E42



end V22_LB9_E4_2
