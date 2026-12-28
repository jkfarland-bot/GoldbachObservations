import Mathlib

/-!
# v21 run (28 Dec 2026), observer O14: the type-count identity along `N = 2n`

Split the odd `m ≤ n` by type: `m` prime and `2n - m` composite (count `A`), or `m` composite and
`2n - m` prime (count `B`). Then `A - B = π(n) + π(n - 1) - π(2n - 2) - 1` for every `n ≥ 3`: the
difference of the two mixed counts is fixed by prime counting alone, so it carries no information
about the Goldbach count `#{m : m, 2n - m both prime}` (which cancels). (Blind check: BP12.)
-/

namespace GoldbachObservations.V21O14

open Finset ArithmeticFunction

local notation "Ω" => ArithmeticFunction.cardFactors

lemma two_le_Omega_iff {k : ℕ} (hk : k ≠ 0) : 2 ≤ Ω k ↔ k ≠ 1 ∧ ¬ k.Prime := by
  have h0 := (cardFactors_eq_zero_iff_eq_zero_or_one (n := k))
  have h1 := (cardFactors_eq_one_iff_prime (n := k))
  constructor
  · intro h
    refine ⟨fun h' => by rw [h'] at h; simp at h, fun hp => by rw [h1.mpr hp] at h; omega⟩
  · rintro ⟨h1', hp⟩
    by_contra h
    rcases (by omega : Ω k = 0 ∨ Ω k = 1) with e | e
    · rcases h0.mp e with e | e <;> contradiction
    · exact hp (h1.mp e)

lemma pi_eq_card (n : ℕ) : Nat.primeCounting n = #((range (n + 1)).filter Nat.Prime) := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma card_primes_Icc (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    #((Icc a b).filter Nat.Prime) + Nat.primeCounting (a - 1) = Nat.primeCounting b := by
  rw [pi_eq_card, pi_eq_card, show a - 1 + 1 = a by omega, ← Finset.Ico_add_one_right_eq_Icc,
    range_eq_Ico, range_eq_Ico, ← Ico_union_Ico_eq_Ico (Nat.zero_le a) hab, filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive 0 a (b + 1))), add_comm]

lemma odd_of_prime_ne_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : p % 2 = 1 :=
  Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left h2)

theorem O14_ID (n : ℕ) (hn : 3 ≤ n) :
    ((#((Icc 1 n).filter (fun m => Odd m ∧ m.Prime ∧ 2 ≤ Ω (2 * n - m))) : ℤ)
      - #((Icc 1 n).filter (fun m => Odd m ∧ 2 ≤ Ω m ∧ (2 * n - m).Prime)))
      = (Nat.primeCounting n : ℤ) + Nat.primeCounting (n - 1)
        - Nat.primeCounting (2 * n - 2) - 1 := by
  set X := (Icc 1 n).filter (fun m => Odd m ∧ m.Prime) with hX
  set Y := (Icc 1 n).filter (fun m => Odd m ∧ m ≠ 1 ∧ (2 * n - m).Prime) with hY
  set Z := (Icc 1 n).filter (fun m => Odd m ∧ m.Prime ∧ (2 * n - m).Prime) with hZ
  -- A + Z = X
  have hA : #((Icc 1 n).filter (fun m => Odd m ∧ m.Prime ∧ 2 ≤ Ω (2 * n - m))) + #Z = #X := by
    rw [← card_filter_add_card_filter_not (s := X) (fun m => (2 * n - m).Prime), add_comm]
    congr 2
    · ext m; simp only [hX, hZ, mem_filter, mem_Icc]; tauto
    · ext m
      simp only [hX, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hm, ho, hp, hO⟩
        refine ⟨⟨hm, ho, hp⟩, fun hq => ?_⟩
        exact ((two_le_Omega_iff (by omega)).mp hO).2 hq
      · rintro ⟨⟨hm, ho, hp⟩, hq⟩
        exact ⟨hm, ho, hp, (two_le_Omega_iff (by omega)).mpr ⟨by omega, hq⟩⟩
  -- B + Z = Y
  have hB : #((Icc 1 n).filter (fun m => Odd m ∧ 2 ≤ Ω m ∧ (2 * n - m).Prime)) + #Z = #Y := by
    rw [← card_filter_add_card_filter_not (s := Y) (fun m => m.Prime), add_comm]
    congr 2
    · ext m; simp only [hY, hZ, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hm, ho, hp, hq⟩; exact ⟨⟨hm, ho, hp.one_lt.ne', hq⟩, hp⟩
      · rintro ⟨⟨hm, ho, _, hq⟩, hp⟩; exact ⟨hm, ho, hp, hq⟩
    · ext m
      simp only [hY, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hm, ho, hO, hq⟩
        have := (two_le_Omega_iff (by omega)).mp hO
        exact ⟨⟨hm, ho, this.1, hq⟩, this.2⟩
      · rintro ⟨⟨hm, ho, h1, hq⟩, hp⟩
        exact ⟨hm, ho, (two_le_Omega_iff (by omega)).mpr ⟨h1, hp⟩, hq⟩
  -- #X + 1 = π n
  have hXc : #X + 1 = Nat.primeCounting n := by
    have h2 : (2 : ℕ) ∈ (range (n + 1)).filter Nat.Prime := by
      simp only [mem_filter, mem_range]; exact ⟨by omega, Nat.prime_two⟩
    have : X = ((range (n + 1)).filter Nat.Prime).erase 2 := by
      ext m
      simp only [hX, mem_filter, mem_Icc, mem_erase, mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, ho, hp⟩
        refine ⟨fun e => ?_, by omega, hp⟩
        rw [e] at ho; exact (Nat.not_even_iff_odd.mpr ho) even_two
      · rintro ⟨h2, hm, hp⟩
        exact ⟨⟨hp.one_lt.le, by omega⟩, Nat.odd_iff.mpr (odd_of_prime_ne_two hp h2), hp⟩
    rw [this, card_erase_of_mem h2, pi_eq_card]
    have := card_pos.mpr ⟨2, h2⟩; omega
  -- #Y + π (n - 1) = π (2n - 2), via m ↦ 2n - m
  have hYc : #Y + Nat.primeCounting (n - 1) = Nat.primeCounting (2 * n - 2) := by
    rw [← card_primes_Icc n (2 * n - 2) (by omega) (by omega)]
    congr 1
    apply card_nbij' (fun m => 2 * n - m) (fun q => 2 * n - q)
    · intro m hm
      simp only [hY, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hm ⊢
      obtain ⟨⟨h1, h2⟩, ho, hne, hq⟩ := hm
      exact ⟨⟨by omega, by omega⟩, hq⟩
    · intro q hq
      simp only [hY, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hq ⊢
      obtain ⟨⟨h1, h2⟩, hq⟩ := hq
      have hq2 : q ≠ 2 := by omega
      have hodd := odd_of_prime_ne_two hq hq2
      have hne : q ≠ 2 * n - 2 := by
        intro e; omega
      refine ⟨⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
      rw [show 2 * n - (2 * n - q) = q by omega]; exact hq
    · intro m hm
      simp only [hY, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hm
      show 2 * n - (2 * n - m) = m; omega
    · intro q hq
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hq
      show 2 * n - (2 * n - q) = q; omega
  omega

end GoldbachObservations.V21O14
