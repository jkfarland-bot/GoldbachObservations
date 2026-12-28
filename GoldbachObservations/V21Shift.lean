import Mathlib

/-!
# v21 run (28 Dec 2026), lane G3: the shift lemma for one-column Liouville sums

`S` a finite set of primes, `N` even, `L_S(N) = ∑_{p ∈ S, p < N} λ(N - p)` with `λ = (-1)^Ω`.
Deleting from `S` the set `Q` of larger members `q > N/2` of partitions `N = p + q` inside `S` raises
`L` by exactly `|Q|`, and `|Q| = r_S(N) - [N/2 ∈ S]` where `r_S(N)` counts unordered partitions with
the diagonal once. After deletion no partition `p + q = N` with `p ≠ q` is left in `S \ Q`.
So a single column's Liouville sum can be moved by `r - ε` while the column's Goldbach count drops to
`ε`. (Blind check: BP1.)
-/

namespace GoldbachObservations.V21Shift

open Finset

/-- Liouville's `λ(n) = (-1)^Ω(n)`. -/
def lam (n : ℕ) : ℤ := (-1) ^ (ArithmeticFunction.cardFactors n)

lemma lam_prime {p : ℕ} (hp : p.Prime) : lam p = -1 := by
  simp [lam, ArithmeticFunction.cardFactors_apply_prime hp]

/-- `L_S(N) = ∑_{p ∈ S, p < N} λ(N - p)`. -/
def L (S : Finset ℕ) (N : ℕ) : ℤ := ∑ p ∈ S.filter (· < N), lam (N - p)

/-- Larger members of partitions of `N` inside `S`. -/
def Q (S : Finset ℕ) (N : ℕ) : Finset ℕ := S.filter (fun q => N < 2 * q ∧ q < N ∧ N - q ∈ S)

/-- Unordered partitions `N = p + q`, `p ≤ q`, inside `S` (diagonal once). -/
def rS (S : Finset ℕ) (N : ℕ) : ℕ := #(S.filter (fun p => 2 * p ≤ N ∧ N - p ∈ S))

variable (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ)

include hS in
theorem shift : L (S \ Q S N) N = L S N + #(Q S N) := by
  have hsub : Q S N ⊆ S.filter (· < N) := by
    intro q hq; simp only [Q, mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.2.1⟩
  have hfil : (S \ Q S N).filter (· < N) = S.filter (· < N) \ Q S N := by
    ext x; simp only [mem_filter, mem_sdiff]; tauto
  have hQ : ∑ q ∈ Q S N, lam (N - q) = -(#(Q S N) : ℤ) := by
    rw [sum_congr rfl (g := fun _ => (-1 : ℤ))]
    · simp
    · intro q hq; simp only [Q, mem_filter] at hq; exact lam_prime (hS _ hq.2.2.2)
  unfold L
  rw [hfil, ← sum_sdiff hsub, hQ]
  ring

include hS in
theorem shift_card (hN : Even N) : #(Q S N) + (if N / 2 ∈ S then 1 else 0) = rS S N := by
  have h0 : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).pos
  unfold rS
  rw [← card_filter_add_card_filter_not (s := S.filter (fun p => 2 * p ≤ N ∧ N - p ∈ S))
    (fun p => 2 * p < N), filter_filter, filter_filter]
  congr 1
  · apply card_nbij' (fun q => N - q) (fun p => N - p)
    · intro q hq
      simp only [Q, coe_filter, Set.mem_ofPred_eq] at hq ⊢
      obtain ⟨hqS, h1, h2, h3⟩ := hq
      refine ⟨h3, ⟨by omega, ?_⟩, by omega⟩
      rw [show N - (N - q) = q by omega]; exact hqS
    · intro p hp
      simp only [Q, coe_filter, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨hpS, ⟨h1, h2⟩, h3⟩ := hp
      have := h0 p hpS
      refine ⟨h2, by omega, by omega, ?_⟩
      rw [show N - (N - p) = p by omega]; exact hpS
    · intro q hq
      simp only [Q, coe_filter, Set.mem_ofPred_eq] at hq
      show N - (N - q) = q; omega
    · intro p hp
      simp only [coe_filter, Set.mem_ofPred_eq] at hp
      show N - (N - p) = p; omega
  · obtain ⟨k, hk⟩ := hN
    have : (S.filter (fun p => (2 * p ≤ N ∧ N - p ∈ S) ∧ ¬ 2 * p < N)) =
        if N / 2 ∈ S then {N / 2} else ∅ := by
      ext x
      split_ifs with h
      · simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, ⟨h1, _⟩, h2⟩; omega
        · rintro rfl
          refine ⟨h, ⟨by omega, ?_⟩, by omega⟩
          rw [show N - N / 2 = N / 2 by omega]; exact h
      · simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨hx, ⟨h1, _⟩, h2⟩
        exact h (by rw [show N / 2 = x by omega]; exact hx)
    rw [this]; split_ifs <;> simp

include hS in
theorem shift_empty : ∀ p ∈ S \ Q S N, ∀ q ∈ S \ Q S N, p + q = N → p = q := by
  have key : ∀ p ∈ S \ Q S N, ∀ q ∈ S \ Q S N, p + q = N → p < q → False := by
    intro p hp q hq hpq hlt
    simp only [mem_sdiff, Q, mem_filter, not_and] at hp hq
    have := (hS p hp.1).pos
    exact hq.2 hq.1 (by omega) (by omega) (by rw [show N - q = p by omega]; exact hp.1)
  intro p hp q hq hpq
  rcases lt_trichotomy p q with h | h | h
  · exact (key p hp q hq hpq h).elim
  · exact h
  · exact (key q hq p hp (by omega) h).elim

include hS in
/-- With `N/2` deleted too, the column's sum rises by the full unordered count `r_S(N)`. -/
theorem shift_full (hN : Even N) : L ((S \ Q S N).erase (N / 2)) N = L S N + rS S N := by
  have h1 := shift S hS N
  have h2 := shift_card S hS N hN
  by_cases h : N / 2 ∈ S
  · simp only [h, ite_true] at h2
    have hp := hS _ h
    have hT : N / 2 ∈ S \ Q S N := by
      simp only [mem_sdiff, Q, mem_filter, not_and]; exact ⟨h, fun _ h' => by omega⟩
    have hlt : N / 2 < N := by have := hp.two_le; omega
    have hsum := add_sum_erase ((S \ Q S N).filter (· < N)) (fun p => lam (N - p))
      (mem_filter.mpr ⟨hT, hlt⟩)
    have hlam : lam (N - N / 2) = -1 := by
      obtain ⟨k, hk⟩ := hN
      rw [show N - N / 2 = N / 2 by omega]; exact lam_prime hp
    unfold L at h1 ⊢
    rw [filter_erase]
    rw [hlam] at hsum
    rw [← h2]; push_cast; linarith
  · simp only [h, ite_false, add_zero] at h2
    have hT : N / 2 ∉ S \ Q S N := fun h' => h (mem_sdiff.mp h').1
    rw [erase_eq_of_notMem hT, h1, ← h2]

end GoldbachObservations.V21Shift
