import Mathlib

/-!
# v21 run (28 Dec 2026), skunk K1: Prop K1-B (the boundary flip) and its corollary

Two-colour the odd primes. A partition of even `N` is `N = p + q`, odd primes `p < q`; `N` is *mono*
under `c` when some partition has `c p = c q`, and `mono(c; X)` counts mono columns `6 ≤ N ≤ X`.
`χ₋₄` colours `p` by `p mod 4`. Let `X ≡ 2 (mod 4)` with `f = X - 3` prime, and reverse the colour of
`f`. Then `mono(c; X) = mono(χ₋₄; X) - [r*(X) = 1]`. Corollary: if `χ₋₄` is optimal at such `X ≥ 10`,
then `X = q + r` with primes `3 < q < r`. (Blind check: BP11. Optimality for `X > 100` is open; only
the implication is a theorem.)
-/

namespace GoldbachObservations.V21K1B

open Finset

/-- `N = p + q`, odd primes `p < q`. -/
def isPart (p q N : ℕ) : Prop := p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ p < q ∧ p + q = N

instance (p q N : ℕ) : Decidable (isPart p q N) := by unfold isPart; infer_instance

/-- `N` has a partition with both parts the same colour. -/
def Mono (c : ℕ → Bool) (N : ℕ) : Prop := ∃ p < N, isPart p (N - p) N ∧ c p = c (N - p)

instance (c : ℕ → Bool) (N : ℕ) : Decidable (Mono c N) := by unfold Mono; infer_instance

/-- Number of mono even columns `6 ≤ N ≤ X`. -/
def mono (c : ℕ → Bool) (X : ℕ) : ℕ := #((Icc 6 X).filter (fun N => Even N ∧ Mono c N))

/-- `χ₋₄` as a colouring: `true` on `1 mod 4`. -/
def chi4 (p : ℕ) : Bool := decide (p % 4 = 1)

/-- The partitions of `N` (by smaller part). -/
def partSet (N : ℕ) : Finset ℕ := (range N).filter (fun p => isPart p (N - p) N)

/-- `r*(N)`: the number of partitions of `N` into odd primes `p < q`. -/
def rstar (N : ℕ) : ℕ := #(partSet N)

lemma odd_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : p % 2 = 1 :=
  Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left h2)

lemma chi4_eq_of_part {p N : ℕ} (hN : N % 4 = 2) (h : isPart p (N - p) N) :
    chi4 p = chi4 (N - p) := by
  obtain ⟨hp, hq, h2, hlt, hs⟩ := h
  have h3 := hp.two_le
  have hp1 := odd_of_prime hp h2
  have hq1 := odd_of_prime hq (by omega)
  have : p % 4 = (N - p) % 4 := by omega
  simp [chi4, this]

lemma partSet_pos_of_mono {c : ℕ → Bool} {N : ℕ} (h : Mono c N) : 1 ≤ rstar N := by
  obtain ⟨p, hpN, hp, _⟩ := h
  exact card_pos.mpr ⟨p, by simp [partSet, hpN, hp]⟩

section flip
variable (X : ℕ) (hX : X % 4 = 2) (hf : (X - 3).Prime)

/-- The flipped colouring. -/
def cflip : ℕ → Bool := Function.update chi4 (X - 3) (!chi4 (X - 3))

include hX hf in
lemma X_ge : 6 ≤ X := by have := hf.two_le; omega

include hX in
/-- Columns below `X` do not see the flip. -/
lemma mono_below {N : ℕ} (hN : N < X) : Mono (cflip X) N ↔ Mono chi4 N := by
  have key : ∀ p < N, isPart p (N - p) N →
      cflip X p = chi4 p ∧ cflip X (N - p) = chi4 (N - p) := by
    intro p hpN hp
    obtain ⟨h1, h2, _, _, _⟩ := hp
    have := h1.two_le; have := h2.two_le
    exact ⟨Function.update_of_ne (by omega) _ _, Function.update_of_ne (by omega) _ _⟩
  constructor
  · rintro ⟨p, hpN, hp, hc⟩; obtain ⟨k1, k2⟩ := key p hpN hp
    exact ⟨p, hpN, hp, by rw [← k1, ← k2, hc]⟩
  · rintro ⟨p, hpN, hp, hc⟩; obtain ⟨k1, k2⟩ := key p hpN hp
    exact ⟨p, hpN, hp, by rw [k1, k2, hc]⟩

include hX in
lemma mono_chi4_X : Mono chi4 X ↔ 1 ≤ rstar X := by
  refine ⟨partSet_pos_of_mono, fun h => ?_⟩
  obtain ⟨p, hp⟩ := card_pos.mp h
  simp only [partSet, mem_filter, mem_range] at hp
  exact ⟨p, hp.1, hp.2, chi4_eq_of_part hX hp.2⟩

include hX hf in
lemma three_mem (h6 : 6 < X) : 3 ∈ partSet X := by
  unfold partSet
  rw [mem_filter, mem_range]
  exact ⟨by omega, Nat.prime_three, hf, by omega, by omega, by omega⟩

include hX hf in
lemma mono_flip_X (h6 : 6 < X) : Mono (cflip X) X ↔ 2 ≤ rstar X := by
  have hf3 : chi4 (X - 3) = false := by simp [chi4]; omega
  constructor
  · rintro ⟨p, hpN, hp, hc⟩
    have hp3 : p ≠ 3 := by
      rintro rfl
      have e1 : cflip X 3 = chi4 3 := Function.update_of_ne (by omega) _ _
      have e2 : cflip X (X - 3) = !chi4 (X - 3) := Function.update_self _ _ _
      rw [e1, e2, hf3] at hc; simp [chi4] at hc
    have : 1 < rstar X := one_lt_card.mpr ⟨3, three_mem X hX hf h6, p,
      by simp [partSet, hpN, hp], fun e => hp3 e.symm⟩
    omega
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < #(partSet X) by unfold rstar at h; omega)
    obtain ⟨p, hp, hp3⟩ : ∃ p ∈ partSet X, p ≠ 3 := by
      by_cases ha3 : a = 3
      · exact ⟨b, hb, fun e => hab (ha3.trans e.symm)⟩
      · exact ⟨a, ha, ha3⟩
    simp only [partSet, mem_filter, mem_range] at hp
    obtain ⟨hpX, hpart⟩ := hp
    have hpart' := hpart
    obtain ⟨h1, _, _, hlt, _⟩ := hpart'
    have := h1.two_le
    refine ⟨p, hpX, hpart, ?_⟩
    unfold cflip
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact chi4_eq_of_part hX hpart

include hX hf in
/-- **Prop K1-B.** Flipping the colour of `f = X - 3` loses exactly `[r*(X) = 1]` mono columns. -/
theorem K1B_flip : mono (cflip X) X + (if rstar X = 1 then 1 else 0) = mono chi4 X := by
  have h6 := X_ge X hX hf
  have hIcc : Icc 6 X = insert X (Icc 6 (X - 1)) := by
    ext N; simp only [mem_insert, mem_Icc]; omega
  have hnot : X ∉ Icc 6 (X - 1) := by simp only [mem_Icc]; omega
  have hEven : Even X := by rw [Nat.even_iff]; omega
  have hlow : (Icc 6 (X - 1)).filter (fun N => Even N ∧ Mono (cflip X) N) =
      (Icc 6 (X - 1)).filter (fun N => Even N ∧ Mono chi4 N) := by
    apply filter_congr
    intro N hN
    simp only [mem_Icc] at hN
    rw [mono_below X hX (by omega)]
  unfold mono
  rw [hIcc, filter_insert, filter_insert, hlow]
  rcases Nat.lt_or_ge 6 X with h6' | h6'
  · have hr := card_pos.mpr ⟨3, three_mem X hX hf h6'⟩
    have hm : Mono chi4 X := (mono_chi4_X X hX).mpr hr
    simp only [hEven, hm, true_and, ite_true]
    rw [card_insert_of_notMem (by simp [hnot])]
    by_cases h2 : 2 ≤ rstar X
    · have hc : Mono (cflip X) X := (mono_flip_X X hX hf h6').mpr h2
      simp only [hc, ite_true]
      rw [card_insert_of_notMem (by simp [hnot])]
      have : rstar X ≠ 1 := by omega
      simp [this]
    · have hc : ¬ Mono (cflip X) X := fun h => h2 ((mono_flip_X X hX hf h6').mp h)
      have hr' : 0 < rstar X := hr
      have : rstar X = 1 := by omega
      simp [hc, this]
  · have hX6 : X = 6 := by omega
    have hr : rstar X = 0 := by subst hX6; decide
    have hm : ¬ Mono chi4 X := fun h => by have := partSet_pos_of_mono h; omega
    have hc : ¬ Mono (cflip X) X := fun h => by have := partSet_pos_of_mono h; omega
    simp [hm, hc, hr]

include hX hf in
/-- **Corollary.** If `χ₋₄` is optimal at `X` (`X ≡ 2 mod 4`, `X - 3` prime, `X ≥ 10`), then
`X = q + r` with primes `3 < q < r`. -/
theorem K1B_cor (h10 : 10 ≤ X) (hopt : ∀ c, mono chi4 X ≤ mono c X) :
    ∃ q r, q.Prime ∧ r.Prime ∧ 3 < q ∧ q < r ∧ q + r = X := by
  have h1 := K1B_flip X hX hf
  have h2 := hopt (cflip X)
  have hr1 : rstar X ≠ 1 := by intro e; simp [e] at h1; omega
  have hr := card_pos.mpr ⟨3, three_mem X hX hf (by omega)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < #(partSet X) by unfold rstar at hr1; omega)
  obtain ⟨p, hp, hp3⟩ : ∃ p ∈ partSet X, p ≠ 3 := by
    by_cases ha3 : a = 3
    · exact ⟨b, hb, fun e => hab (ha3.trans e.symm)⟩
    · exact ⟨a, ha, ha3⟩
  simp only [partSet, mem_filter, mem_range] at hp
  obtain ⟨_, hpp, hq, h2', hlt, hs⟩ := hp
  have := hpp.two_le
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hpp (by decide)
  exact ⟨p, X - p, hpp, hq, by omega, hlt, hs⟩

end flip

end GoldbachObservations.V21K1B
