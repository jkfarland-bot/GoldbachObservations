import Mathlib

namespace V22_LB4_TheoremA_4mod6

/-! LB-4 (Lean bench): two-column cover number, GENERAL proof for N ≡ 4 (mod 6), N ≥ 16.
tau(N,2) = r(N+2) + I⁺(N)   (BP3 PROOFS.md S1-B "Theorem B"; E4-1 Theorem A, 4 mod 6 case).
Definitions copied verbatim from LB-3/TheoremA_1000.lean (IsCover, tau2, r, Ip), so this theorem extends
LB3T.theoremA_finite (8 ≤ N ≤ 1000) to all N in this class.
Proof (no component enumeration needed):
 upper: C = g(P(N+2)) ∪ Q(N), g a = class-5 end of the (N+2)-edge at a, except g 5 = N-3; Q(N) = upper-isolated p.
 lower: the (N+2)-edges and the upper-isolated N-edges are pairwise vertex-disjoint; any cover meets each one.
Not for circulation: J.S. decides. -/

namespace LB4

def IsCover (N : ℕ) (C : Finset ℕ) : Prop :=
  ∀ M, (M = N ∨ M = N + 2) → ∀ p, p ≤ M / 2 → p.Prime → (M - p).Prime → p ∈ C ∨ M - p ∈ C

noncomputable def tau2 (N : ℕ) : ℕ := sInf {k | ∃ C, IsCover N C ∧ C.card = k}

def r (M : ℕ) : ℕ := ((Finset.range (M / 2 + 1)).filter (fun p => p.Prime ∧ (M - p).Prime)).card
def Ip (M : ℕ) : ℕ := ((Finset.range (M / 2 + 1)).filter
  (fun p => 5 ≤ p ∧ p.Prime ∧ (M - p).Prime ∧ ¬ (p + 2).Prime ∧ ¬ (M - p + 2).Prime)).card

/-- partitions of M, indexed by the smaller part -/
def P (M : ℕ) : Finset ℕ := (Finset.range (M / 2 + 1)).filter (fun p => p.Prime ∧ (M - p).Prime)
/-- upper-isolated partitions of N with both parts ≥ 5 -/
def Q (M : ℕ) : Finset ℕ := (Finset.range (M / 2 + 1)).filter
  (fun p => 5 ≤ p ∧ p.Prime ∧ (M - p).Prime ∧ ¬ (p + 2).Prime ∧ ¬ (M - p + 2).Prime)

lemma r_eq (M : ℕ) : r M = (P M).card := rfl
lemma Ip_eq (M : ℕ) : Ip M = (Q M).card := rfl

lemma mem_P {M a : ℕ} : a ∈ P M ↔ a ≤ M / 2 ∧ a.Prime ∧ (M - a).Prime := by
  simp [P]

lemma mem_Q {M a : ℕ} : a ∈ Q M ↔
    a ≤ M / 2 ∧ 5 ≤ a ∧ a.Prime ∧ (M - a).Prime ∧ ¬ (a + 2).Prime ∧ ¬ (M - a + 2).Prime := by
  simp [Q]

lemma not_prime_of_dvd {n d : ℕ} (hd : d ∣ n) (h1 : d ≠ 1) (hn : d < n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega

lemma prime_mod6 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => not_prime_of_dvd h (by norm_num) (by omega) hp
  have h3 : ¬ 3 ∣ p := fun h => not_prime_of_dvd h (by norm_num) (by omega) hp
  omega

/-- any cover is at least as large as a family of pairwise disjoint edges it meets -/
lemma card_le_of_disjoint {ι : Type*} (S : Finset ι) (e : ι → Finset ℕ) (C : Finset ℕ)
    (hmeet : ∀ i ∈ S, (e i ∩ C).Nonempty)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (e i) (e j)) : S.card ≤ C.card := by
  classical
  let f : ι → ℕ := fun i => if h : (e i ∩ C).Nonempty then h.choose else 0
  have hf : ∀ i ∈ S, f i ∈ e i ∩ C := by
    intro i hi
    simp only [f, dif_pos (hmeet i hi)]
    exact (hmeet i hi).choose_spec
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    exact (Finset.mem_inter.mp (hf i hi)).2
  · intro i hi j hj hij
    by_contra hne
    have h1 := (Finset.mem_inter.mp (hf i hi)).1
    have h2 := (Finset.mem_inter.mp (hf j hj)).1
    rw [hij] at h1
    exact Finset.disjoint_left.mp (hdisj i hi j hj hne) h1 h2

section main
variable (N : ℕ)

/-- chosen end of the (N+2)-edge at a -/
def g (a : ℕ) : ℕ := if a = 5 then N - 3 else if a % 6 = 5 then a else N + 2 - a

def cover : Finset ℕ := (P (N + 2)).image (g N) ∪ Q N

lemma g_mem (h16 : 16 ≤ N) (a : ℕ) : g N a = a ∨ g N a = N + 2 - a := by
  unfold g
  split_ifs with h1 h2
  · right; omega
  · left; rfl
  · right; rfl

lemma cover_isCover (h6 : N % 6 = 4) (h16 : 16 ≤ N) : IsCover N (cover N) := by
  have hgP : ∀ a ∈ P (N + 2), g N a ∈ cover N := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  intro M hM p hpM hp hq
  rcases hM with rfl | rfl
  · -- an N-edge
    by_cases h5 : 5 ≤ p
    · have hq5 : 5 ≤ M - p := by omega
      have hpc : p % 6 = 5 := by
        rcases prime_mod6 hp h5 with h | h
        · exfalso
          exact not_prime_of_dvd (show 3 ∣ M - p by omega) (by norm_num) (by omega) hq
        · exact h
      by_cases hA : (M - p + 2).Prime
      · by_cases hp5 : p = 5
        · -- the edge {5, N-5}: covered by g 7 = N - 5
          right
          subst hp5
          have h7 : 7 ∈ P (M + 2) := mem_P.mpr ⟨by omega, by norm_num,
            by rw [show M + 2 - 7 = M - 5 by omega]; exact hq⟩
          have := hgP 7 h7
          rwa [show g M 7 = M - 5 by unfold g; simp] at this
        · left
          have hP : p ∈ P (M + 2) := mem_P.mpr ⟨by omega, hp,
            by rw [show M + 2 - p = M - p + 2 by omega]; exact hA⟩
          have := hgP p hP
          rwa [show g M p = p by unfold g; simp [hp5, hpc]] at this
      · by_cases hB : (p + 2).Prime
        · right
          have hle : p + 2 ≤ (M + 2) / 2 := by
            by_contra hc
            have he : M - p + 2 = p + 2 := by omega
            exact hA (he ▸ hB)
          have hP : p + 2 ∈ P (M + 2) := mem_P.mpr ⟨hle, hB,
            by rw [show M + 2 - (p + 2) = M - p by omega]; exact hq⟩
          have := hgP (p + 2) hP
          rwa [show g M (p + 2) = M - p by
            unfold g; rw [if_neg (by omega), if_neg (by omega)]; omega] at this
        · left
          exact Finset.mem_union_right _ (mem_Q.mpr ⟨hpM, h5, hp, hq, hB, hA⟩)
    · have hp2 := hp.two_le
      have : p = 2 ∨ p = 3 := by
        rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · subst h; exact absurd hp (by norm_num)
      rcases this with rfl | rfl
      · exact absurd hq (not_prime_of_dvd (show 2 ∣ M - 2 by omega) (by norm_num) (by omega))
      · -- the edge {3, N-3}: covered by g 5 = N - 3
        right
        have h5' : 5 ∈ P (M + 2) := mem_P.mpr ⟨by omega, by norm_num,
          by rw [show M + 2 - 5 = M - 3 by omega]; exact hq⟩
        have := hgP 5 h5'
        rwa [show g M 5 = M - 3 by unfold g; simp] at this
  · -- an (N+2)-edge
    have := hgP p (mem_P.mpr ⟨hpM, hp, hq⟩)
    rcases g_mem N h16 p with h | h <;> rw [h] at this
    · exact Or.inl this
    · exact Or.inr this

lemma cover_card : (cover N).card ≤ r (N + 2) + Ip N := by
  unfold cover
  calc ((P (N + 2)).image (g N) ∪ Q N).card ≤ ((P (N + 2)).image (g N)).card + (Q N).card :=
        Finset.card_union_le _ _
    _ ≤ (P (N + 2)).card + (Q N).card := Nat.add_le_add_right (Finset.card_image_le (s := P (N + 2)) (f := g N)) _
    _ = r (N + 2) + Ip N := rfl

lemma mixed_disj {a p : ℕ} (hi : a ∈ P (N + 2)) (hj : p ∈ Q N) :
    Disjoint ({a, N + 2 - a} : Finset ℕ) ({p, N - p} : Finset ℕ) := by
  obtain ⟨h1, h2, h3⟩ := mem_P.mp hi
  obtain ⟨k1, -, -, -, k5, k6⟩ := mem_Q.mp hj
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  have key : (N - p + 2 = N + 2 - a ∨ p + 2 = N + 2 - a) ∨ (N - p + 2 = a ∨ p + 2 = a) := by omega
  rcases key with (h | h) | (h | h)
  · exact k6 (h ▸ h3)
  · exact k5 (h ▸ h3)
  · exact k6 (h ▸ h2)
  · exact k5 (h ▸ h2)

lemma lower (C : Finset ℕ) (hC : IsCover N C) : r (N + 2) + Ip N ≤ C.card := by
  classical
  let e : ℕ ⊕ ℕ → Finset ℕ := fun x => match x with
    | Sum.inl a => ({a, N + 2 - a} : Finset ℕ)
    | Sum.inr p => ({p, N - p} : Finset ℕ)
  have hS : ((P (N + 2)).disjSum (Q N)).card = r (N + 2) + Ip N := by
    rw [Finset.card_disjSum]; rfl
  rw [← hS]
  apply card_le_of_disjoint _ e C
  · rintro (a | p) hi
    · rw [Finset.inl_mem_disjSum] at hi
      obtain ⟨h1, h2, h3⟩ := mem_P.mp hi
      rcases hC (N + 2) (Or.inr rfl) a h1 h2 h3 with h | h
      · exact ⟨a, by simp [e, h]⟩
      · exact ⟨N + 2 - a, by simp [e, h]⟩
    · rw [Finset.inr_mem_disjSum] at hi
      obtain ⟨h1, -, h2, h3, -, -⟩ := mem_Q.mp hi
      rcases hC N (Or.inl rfl) p h1 h2 h3 with h | h
      · exact ⟨p, by simp [e, h]⟩
      · exact ⟨N - p, by simp [e, h]⟩
  · rintro (a | p) hi (a' | p') hj hne
    · rw [Finset.inl_mem_disjSum] at hi hj
      have h1 := (mem_P.mp hi).1; have h2 := (mem_P.mp hj).1
      have : a ≠ a' := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx hx'
      omega
    · rw [Finset.inl_mem_disjSum] at hi
      rw [Finset.inr_mem_disjSum] at hj
      exact mixed_disj N hi hj
    · rw [Finset.inr_mem_disjSum] at hi
      rw [Finset.inl_mem_disjSum] at hj
      exact (mixed_disj N hj hi).symm
    · rw [Finset.inr_mem_disjSum] at hi hj
      have h1 := (mem_Q.mp hi).1; have h2 := (mem_Q.mp hj).1
      have : p ≠ p' := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx hx'
      omega

/-- **Theorem (general).** For every N ≡ 4 (mod 6) with N ≥ 16: tau(N,2) = r(N+2) + I⁺(N). -/
theorem theoremA_4mod6 (h6 : N % 6 = 4) (h16 : 16 ≤ N) : tau2 N = r (N + 2) + Ip N := by
  have hmem : (cover N).card ∈ {k | ∃ C, IsCover N C ∧ C.card = k} :=
    ⟨cover N, cover_isCover N h6 h16, rfl⟩
  unfold tau2
  apply le_antisymm
  · exact (Nat.sInf_le hmem).trans (cover_card N)
  · apply le_csInf ⟨_, hmem⟩
    rintro k ⟨C, hC, rfl⟩
    exact lower N C hC

/-- the lower bound needs no hypothesis on N: for EVERY N, every cover has ≥ r(N+2) + I⁺(N) elements -/
theorem lower_all (C : Finset ℕ) (hC : IsCover N C) : r (N + 2) + Ip N ≤ C.card := lower N C hC

end main
end LB4



end V22_LB4_TheoremA_4mod6
