import Mathlib

/-!
# P-10: Theorem P10-A, mod-3 part (v22 run, parity/P-10/SCREEN4.md s.4 (a), (c))

`U N` = odd primes `< N`. For `N ≡ 2 (mod 3)`, `N ≥ 10` even, a set `S ⊆ U N` with
no partition of `N` and none of `N + 2` inside `S`, and with the same number of elements in the
classes `s ≡ M (mod 3)` as `U N` for `M = N` and `M = N + 2`, exists iff
`N` and `N + 2` have no partition into two primes both `≥ 7` and `N - 3` is not prime.
-/

namespace V22Q_P10A

def U (N : ℕ) : Finset ℕ := (Finset.range N).filter (fun p => p.Prime ∧ p ≠ 2)

/-- number of elements `s` of `S` with `3 ∣ M - s` -/
def c3 (S : Finset ℕ) (M : ℕ) : ℕ := (S.filter (fun s => 3 ∣ M - s)).card

/-- no two elements of `S` sum to `M` -/
def Free (S : Finset ℕ) (M : ℕ) : Prop := ∀ a ∈ S, ∀ b ∈ S, a + b ≠ M

def Matching (N : ℕ) : Prop :=
  ∃ S ⊆ U N, Free S N ∧ Free S (N + 2) ∧ c3 S N = c3 (U N) N ∧ c3 S (N + 2) = c3 (U N) (N + 2)

def NoBigPartition (N : ℕ) : Prop :=
  ∀ p q, p.Prime → q.Prime → 7 ≤ p → 7 ≤ q → p + q ≠ N ∧ p + q ≠ N + 2

lemma mod3_ne {p : ℕ} (hp : p.Prime) (h : 5 ≤ p) : p % 3 ≠ 0 := by
  intro h0
  rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

lemma small {a : ℕ} (hp : a.Prime) (h2 : a ≠ 2) (h7 : a < 7) : a = 3 ∨ a = 5 := by
  interval_cases a <;> simp_all <;> norm_num at hp

/-- every element of `U` in the class is kept -/
lemma keep {S : Finset ℕ} {N M : ℕ} (hS : S ⊆ U N) (hc : c3 S M = c3 (U N) M) :
    ∀ s ∈ U N, 3 ∣ M - s → s ∈ S := by
  have hsub : S.filter (fun s => 3 ∣ M - s) ⊆ (U N).filter (fun s => 3 ∣ M - s) :=
    Finset.filter_subset_filter _ hS
  have heq := Finset.eq_of_subset_of_card_le hsub (by unfold c3 at hc; omega)
  intro s hs hd
  have : s ∈ (U N).filter (fun s => 3 ∣ M - s) := Finset.mem_filter.mpr ⟨hs, hd⟩
  rw [← heq] at this
  exact (Finset.mem_filter.mp this).1

lemma memU {N p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hN : p < N) : p ∈ U N := by
  simp [U, hp, h2, hN]

theorem p10a (N : ℕ) (hN : 10 ≤ N) (he : N % 2 = 0) (h3 : N % 3 = 2) :
    Matching N ↔ NoBigPartition N ∧ ¬ (N - 3).Prime := by
  constructor
  · rintro ⟨S, hS, hF1, hF2, hc1, hc2⟩
    have k1 := keep hS hc1
    have k2 := keep hS hc2
    refine ⟨fun p q hp hq hp7 hq7 => ⟨fun hpq => ?_, fun hpq => ?_⟩, fun hpr => ?_⟩
    · have a := mod3_ne hp (by omega); have b := mod3_ne hq (by omega)
      have pS := k2 p (memU hp (by omega) (by omega)) (by omega)
      have qS := k2 q (memU hq (by omega) (by omega)) (by omega)
      exact hF1 p pS q qS hpq
    · have a := mod3_ne hp (by omega); have b := mod3_ne hq (by omega)
      have pS := k1 p (memU hp (by omega) (by omega)) (by omega)
      have qS := k1 q (memU hq (by omega) (by omega)) (by omega)
      exact hF2 p pS q qS hpq
    · have h5 := k1 5 (memU (by norm_num) (by norm_num) (by omega)) (by omega)
      have hq := k1 (N - 3) (memU hpr (by omega) (by omega)) (by omega)
      exact hF2 5 h5 (N - 3) hq (by omega)
  · rintro ⟨hB, hN3⟩
    let S := (U N).filter (fun s => 3 ∣ N - s ∨ 3 ∣ N + 2 - s)
    have memS : ∀ s, s ∈ S ↔ s ∈ U N ∧ (3 ∣ N - s ∨ 3 ∣ N + 2 - s) := fun s => Finset.mem_filter
    have uP : ∀ s ∈ U N, s.Prime ∧ s ≠ 2 ∧ s < N := fun s hs => by
      simp [U] at hs; exact ⟨hs.2.1, hs.2.2, hs.1⟩
    have cnt : ∀ M, (M = N ∨ M = N + 2) → c3 S M = c3 (U N) M := by
      intro M hM
      unfold c3; congr 1
      ext s; simp only [Finset.mem_filter, memS]
      constructor
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; rcases hM with rfl | rfl
        · exact ⟨⟨h, Or.inl h'⟩, h'⟩
        · exact ⟨⟨h, Or.inr h'⟩, h'⟩
    refine ⟨S, Finset.filter_subset _ _, ?_, ?_, cnt N (Or.inl rfl), cnt (N + 2) (Or.inr rfl)⟩
    · intro a ha b hb hab
      obtain ⟨hau, hac⟩ := (memS a).1 ha
      obtain ⟨hbu, hbc⟩ := (memS b).1 hb
      obtain ⟨pa, a2, aN⟩ := uP a hau
      obtain ⟨pb, b2, bN⟩ := uP b hbu
      by_cases ha7 : 7 ≤ a
      · by_cases hb7 : 7 ≤ b
        · exact (hB a b pa pb ha7 hb7).1 hab
        · rcases small pb b2 (by omega) with rfl | rfl <;> omega
      · rcases small pa a2 (by omega) with rfl | rfl <;> omega
    · intro a ha b hb hab
      obtain ⟨hau, hac⟩ := (memS a).1 ha
      obtain ⟨hbu, hbc⟩ := (memS b).1 hb
      obtain ⟨pa, a2, aN⟩ := uP a hau
      obtain ⟨pb, b2, bN⟩ := uP b hbu
      by_cases ha7 : 7 ≤ a
      · by_cases hb7 : 7 ≤ b
        · exact (hB a b pa pb ha7 hb7).2 hab
        · rcases small pb b2 (by omega) with rfl | rfl
          · omega
          · exact hN3 (by have : a = N - 3 := by omega
                          rw [← this]; exact pa)
      · rcases small pa a2 (by omega) with rfl | rfl
        · omega
        · exact hN3 (by have : b = N - 3 := by omega
                        rw [← this]; exact pb)

end V22Q_P10A

#print axioms V22Q_P10A.p10a
