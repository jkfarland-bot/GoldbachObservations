import Mathlib

namespace V22_LB7_P6A


/-! P-6 request P6-A (lean/REQUESTS.md, parity/P-6/NOTE_P-6.md s.4). LB-7, v22 run15h_1229. -/

namespace LB7P6

/-- P = {p prime : 3 <= p <= N - 3}. -/
def P (N : ℕ) : Finset ℕ := (Finset.range (N - 2)).filter (fun p => 3 ≤ p ∧ p.Prime)

/-- DELLO = P minus {p in P : 2p < N and N - p prime} (lower member of every partition deleted). -/
def DELLO (N : ℕ) : Finset ℕ := (P N).filter (fun p => ¬ (2 * p < N ∧ (N - p).Prime))

/-- variant deleting also p = N/2 (2p <= N). -/
def DELLO' (N : ℕ) : Finset ℕ := (P N).filter (fun p => ¬ (2 * p ≤ N ∧ (N - p).Prime))

/-- class count c_d(S) = #{s in S : s = N mod d}. -/
def c (d N : ℕ) (S : Finset ℕ) : ℕ := (S.filter (fun s => s % d = N % d)).card

lemma mem_P {N s : ℕ} : s ∈ P N ↔ s < N - 2 ∧ 3 ≤ s ∧ s.Prime := by
  simp [P]

/-- (A) as written is FALSE when N/2 is prime: N = 6. -/
theorem A_false_at_6 : 3 ∈ DELLO 6 ∧ 6 - 3 ∈ DELLO 6 := by decide

/-- (A), exact form: the only possible pair is s = N - s = N/2. -/
theorem A_exact (N s : ℕ) (hs : s ∈ DELLO N) (ht : N - s ∈ DELLO N) : 2 * s = N := by
  simp only [DELLO, Finset.mem_filter, mem_P] at hs ht
  obtain ⟨⟨hs1, hs2, hs3⟩, hs4⟩ := hs
  obtain ⟨⟨ht1, ht2, ht3⟩, ht4⟩ := ht
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hs4 ⟨h, ht3⟩
  · have e : N - (N - s) = s := by omega
    exact ht4 ⟨by omega, by rw [e]; exact hs3⟩

/-- (A) r_DELLO(N) = 0 whenever N/2 is not prime (in particular N = 2^k, k >= 3, every N = 0 mod 4 >= 8). -/
theorem A (N : ℕ) (hN : ¬ (N / 2).Prime) :
    ∀ s ∈ DELLO N, N - s ∉ DELLO N := by
  intro s hs ht
  have h := A_exact N s hs ht
  have hp : s.Prime := (mem_P.1 (Finset.mem_filter.1 hs).1).2.2
  exact hN (by rw [← h]; simpa using hp)

/-- (A') with the deletion 2p <= N, r = 0 for every N. -/
theorem A' (N : ℕ) : ∀ s ∈ DELLO' N, N - s ∉ DELLO' N := by
  intro s hs ht
  simp only [DELLO', Finset.mem_filter, mem_P] at hs ht
  obtain ⟨⟨hs1, hs2, hs3⟩, hs4⟩ := hs
  obtain ⟨⟨ht1, ht2, ht3⟩, ht4⟩ := ht
  by_cases h : 2 * s ≤ N
  · exact hs4 ⟨h, ht3⟩
  · have e : N - (N - s) = s := by omega
    exact ht4 ⟨by omega, by rw [e]; exact hs3⟩

/-- key step of (B): a deleted element is in no class s = N mod d, 3 <= d, 2d <= N. -/
lemma not_class {N d s : ℕ} (hd : 3 ≤ d) (hdN : 2 * d ≤ N) (hsN : s ≤ N)
    (hcl : s % d = N % d) (h2 : 2 * s < N) (hpr : (N - s).Prime) : False := by
  have hdv : d ∣ N - s := (Nat.modEq_iff_dvd' hsN).1 hcl
  rcases hpr.eq_one_or_self_of_dvd d hdv with h | h <;> omega

/-- (B) for every d with 3 <= d <= N/2 (oddness not needed): c_d(DELLO) = c_d(P). -/
theorem B (N d : ℕ) (hd : 3 ≤ d) (hdN : 2 * d ≤ N) : c d N (DELLO N) = c d N (P N) := by
  unfold c DELLO
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro s hs
  have hsN : s ≤ N := by have := (mem_P.1 hs).1; omega
  constructor
  · exact fun h => h.2
  · intro hcl
    exact ⟨fun h => not_class hd hdN hsN hcl h.1 h.2, hcl⟩

/-- (B') same for DELLO' when 2d < N. -/
theorem B' (N d : ℕ) (hd : 3 ≤ d) (hdN : 2 * d < N) : c d N (DELLO' N) = c d N (P N) := by
  unfold c DELLO'
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro s hs
  have hsN : s ≤ N := by have := (mem_P.1 hs).1; omega
  constructor
  · exact fun h => h.2
  · intro hcl
    refine ⟨fun h => ?_, hcl⟩
    have hdv : d ∣ N - s := (Nat.modEq_iff_dvd' hsN).1 hcl
    rcases h.2.eq_one_or_self_of_dvd d hdv with h' | h' <;> omega

/-- (C) N even, S ⊆ P, c_d S = c_d P for every odd d in [3, N - 3] forces S = P. -/
theorem C (N : ℕ) (hN : N % 2 = 0) (S : Finset ℕ) (hSP : S ⊆ P N)
    (hc : ∀ d, 3 ≤ d → d ≤ N - 3 → d % 2 = 1 → c d N S = c d N (P N)) : S = P N := by
  apply Finset.Subset.antisymm hSP
  intro s hs
  by_contra hns
  obtain ⟨hs1, hs2, hs3⟩ := mem_P.1 hs
  have hodd : s % 2 = 1 := Nat.odd_iff.1 (hs3.odd_of_ne_two (by omega))
  have hlt : c (N - s) N S < c (N - s) N (P N) := by
    unfold c
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_left _ hSP, fun hsub => ?_⟩
    have hmem : s ∈ (P N).filter (fun t => t % (N - s) = N % (N - s)) := by
      refine Finset.mem_filter.2 ⟨hs, ?_⟩
      obtain ⟨d, hd⟩ : ∃ d, N - s = d := ⟨_, rfl⟩
      have e : N = s + d := by omega
      rw [hd, e, Nat.add_mod_right]
    exact hns (Finset.mem_filter.1 (hsub hmem)).1
  have := hc (N - s) (by omega) (by omega) (by omega)
  omega

/-- DELUP = P minus {p in P : 2p > N and N - p prime} (upper member deleted; NOTE s.4 (b)). -/
def DELUP (N : ℕ) : Finset ℕ := (P N).filter (fun p => ¬ (N < 2 * p ∧ (N - p).Prime))

/-- (b) mirror: for every d with N < 2d: c_d(DELUP) = c_d(P). -/
theorem B_up (N d : ℕ) (hdN : N < 2 * d) : c d N (DELUP N) = c d N (P N) := by
  unfold c DELUP
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro s hs
  have hsN : s ≤ N := by have := (mem_P.1 hs).1; omega
  constructor
  · exact fun h => h.2
  · intro hcl
    refine ⟨fun h => ?_, hcl⟩
    have hdv : d ∣ N - s := (Nat.modEq_iff_dvd' hsN).1 hcl
    have hpos : 0 < N - s := h.2.pos
    have := Nat.le_of_dvd hpos hdv
    omega

/-- r_DELUP: the only possible pair is s = N/2. -/
theorem A_up_exact (N s : ℕ) (hs : s ∈ DELUP N) (ht : N - s ∈ DELUP N) : 2 * s = N := by
  simp only [DELUP, Finset.mem_filter, mem_P] at hs ht
  obtain ⟨⟨hs1, hs2, hs3⟩, hs4⟩ := hs
  obtain ⟨⟨ht1, ht2, ht3⟩, ht4⟩ := ht
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have e : N - (N - s) = s := by omega
    exact ht4 ⟨by omega, by rw [e]; exact hs3⟩
  · exact hs4 ⟨h, ht3⟩

end LB7P6



end V22_LB7_P6A
