import Mathlib

namespace V22_LB2_E1_7

/-! LB-2 (Lean bench): request E1-7 (X46), source lanes/E1/E1-7/NOTE.md s.2.
O3(N) = #{odd primes p < N : N - p composite and Ω(N - p) odd}.
(i) finite claim: for every even N with 4 ≤ N ≤ 2400, O3(N) = 0 iff N is in the 28-element list.
(ii) general Lemma 1: p odd prime, p < N, p ∤ N, N even, every odd prime < l divides N, Ω(N - p) ≥ 3 ⇒ N - p ≥ l^3.
Method: a computable Ω (`om`, trial division with fuel) proved EQUAL to Mathlib's `ArithmeticFunction.cardFactors`
for every n, then one Bool certificate checked by `decide +kernel`.  No native_decide.
Not for circulation: J.S. decides. -/

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace LB2

/-- trial division: least d' ≥ d with d' ∣ n, or n if d'^2 > n first. -/
def sfa (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | f + 1, d => if n < d * d then n else if n % d = 0 then d else sfa n f (d + 1)

def sf (n : ℕ) : ℕ := sfa n n 2

theorem sfa_eq (n : ℕ) (hn : 2 ≤ n) : ∀ f d, 2 ≤ d → n < d + f →
    (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) → sfa n f d = n.minFac := by
  intro f
  induction f with
  | zero =>
    intro d _ hdf hinv
    exact absurd (dvd_refl n) (hinv n hn (by omega))
  | succ f ih =>
    intro d hd hdf hinv
    have hmf2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmfd : n.minFac ∣ n := Nat.minFac_dvd n
    have hge : d ≤ n.minFac := by
      by_contra h
      exact hinv _ hmf2 (by omega) hmfd
    simp only [sfa]
    by_cases h1 : n < d * d
    · rw [if_pos h1]
      by_cases hp : n.Prime
      · exact (Nat.Prime.minFac_eq hp).symm
      · have := Nat.minFac_sq_le_self (by omega) hp
        have : d * d ≤ n.minFac ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hge hge
        omega
    · rw [if_neg h1]
      by_cases h2 : n % d = 0
      · rw [if_pos h2]
        exact le_antisymm hge (Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero h2)) |>.symm
          |> fun e => e.symm
      · rw [if_neg h2]
        apply ih (d + 1) (by omega) (by omega)
        intro k hk2 hk
        by_cases hkd : k = d
        · subst hkd; intro hdv; exact h2 (Nat.mod_eq_zero_of_dvd hdv)
        · exact hinv k hk2 (by omega)

theorem sf_eq (n : ℕ) (hn : 2 ≤ n) : sf n = n.minFac :=
  sfa_eq n hn n 2 le_rfl (by omega) (fun k hk1 hk2 => by omega)

/-- computable Ω with fuel -/
def om : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n ≤ 1 then 0 else 1 + om f (n / sf n)

theorem om_eq : ∀ f n, n ≤ f → om f n = Ω n := by
  intro f
  induction f with
  | zero => intro n hn; rw [show n = 0 by omega]; simp [om]
  | succ f ih =>
    intro n hn
    simp only [om]
    by_cases h1 : n ≤ 1
    · rw [if_pos h1]
      interval_cases n <;> simp
    · rw [if_neg h1, sf_eq n (by omega)]
      have hq := Nat.minFac_prime (show n ≠ 1 by omega)
      have hq2 := hq.two_le
      have hdvd := Nat.minFac_dvd n
      have hlt : n / n.minFac < n := Nat.div_lt_self (by omega) (by omega)
      have hne : n / n.minFac ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega : 0 < n.minFac); omega
      rw [ih _ (by omega)]
      conv_rhs => rw [← Nat.mul_div_cancel' hdvd]
      rw [cardFactors_mul hq.ne_zero hne, cardFactors_apply_prime hq]

theorem om_self (n : ℕ) : om n n = Ω n := om_eq n n le_rfl

/-- the witness condition (as in the request) -/
def Wit (N p : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ ¬ (N - p).Prime ∧ 1 < N - p ∧ Odd (Ω (N - p))

noncomputable def O3 (N : ℕ) : ℕ := by
  classical exact ((Finset.range N).filter (fun p => Wit N p)).card

/-- Bool version -/
def witb (N p : ℕ) : Bool :=
  p != 2 && om p p == 1 && (om (N - p) (N - p) % 2 == 1 && om (N - p) (N - p) != 1)

theorem witb_iff (N p : ℕ) : witb N p = true ↔ Wit N p := by
  simp only [witb, om_self, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Wit,
    cardFactors_eq_one_iff_prime]
  constructor
  · rintro ⟨⟨h2, hp⟩, ho, h1⟩
    refine ⟨hp, h2, h1, ?_, Nat.odd_iff.2 ho⟩
    by_contra hle
    interval_cases h : N - p <;> simp_all
  · rintro ⟨hp, h2, hnp, _, ho⟩
    exact ⟨⟨h2, hp⟩, Nat.odd_iff.1 ho, hnp⟩

def Zl : List ℕ := [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 36, 42, 54, 60, 72, 84, 90, 96,
  114, 126, 240, 270, 300, 420, 1260]

def chk : Bool :=
  (List.range 2401).all (fun N => N < 4 || N % 2 == 1 ||
    (if Zl.contains N then (List.range N).all (fun p => !witb N p)
     else (List.range N).any (fun p => witb N p)))

set_option maxRecDepth 100000 in
theorem chk_true : chk = true := by decide +kernel

theorem O3_eq_zero_iff (N : ℕ) : O3 N = 0 ↔ ∀ p < N, ¬ Wit N p := by
  classical
  unfold O3
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_range]

/-- E1-7 (X46), finite claim: for every even N in [4, 2400], O3(N) = 0 iff N ∈ Zl
(Zl = all even N in [4,28], 36, 42, 54, 60, 72, 84, 90, 96, 114, 126, 240, 270, 300, 420, 1260). -/
theorem E1_7_main (N : ℕ) (h4 : 4 ≤ N) (h2400 : N ≤ 2400) (hev : N % 2 = 0) :
    O3 N = 0 ↔ N ∈ Zl := by
  have hc := chk_true
  simp only [chk, List.all_eq_true, List.mem_range] at hc
  have hN := hc N (by omega)
  have hN' : (if Zl.contains N then (List.range N).all (fun p => !witb N p)
      else (List.range N).any (fun p => witb N p)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hN
    rcases hN with (h | h) | h
    · omega
    · omega
    · exact h
  rw [O3_eq_zero_iff]
  by_cases hz : Zl.contains N = true
  · rw [if_pos hz] at hN'
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hN'
    refine ⟨fun _ => List.contains_iff_mem.1 hz, fun _ p hp hw => ?_⟩
    have := hN' p hp
    rw [(witb_iff N p).2 hw] at this
    exact Bool.noConfusion this
  · rw [if_neg hz] at hN'
    simp only [List.any_eq_true, List.mem_range] at hN'
    obtain ⟨p, hp, hw⟩ := hN'
    refine ⟨fun h => absurd ((witb_iff N p).1 hw) (h p hp), fun hm => ?_⟩
    exact absurd (List.contains_iff_mem.2 hm) hz

/-- E1-7 Lemma 1, general. -/
theorem E1_7_lemma1 (p N l : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p < N) (hndvd : ¬ p ∣ N)
    (hN : N % 2 = 0) (hl : ∀ q, q.Prime → q ≠ 2 → q < l → q ∣ N) (hΩ : 3 ≤ Ω (N - p)) :
    l ^ 3 ≤ N - p := by
  have hpo : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |> fun h => by
    rcases Nat.mod_two_eq_zero_or_one p with h' | h'
    · exact absurd ((h (Nat.dvd_of_mod_eq_zero h')).resolve_left (by norm_num)).symm hp2
    · exact h')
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
  · subst hl0; simp
  · exact le_trans (Nat.pow_le_pow_right hl0 hΩ) hprod

end LB2



end V22_LB2_E1_7
