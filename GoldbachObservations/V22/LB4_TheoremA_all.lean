import Mathlib

namespace V22_LB4_TheoremA_all

/-! LB-4 (Lean bench): E4-1 / BP3 Theorem A, two-column cover number tau(N,2), GENERAL proof at every residue mod 6.
Definitions copied verbatim from LB-3/TheoremA_1000.lean (IsCover, tau2, r, Im, Ip, f).
  N ≡ 4 (6), N ≥ 16: tau(N,2) = r(N+2) + I⁺(N)
  N ≡ 0 (6), N ≥ 12: tau(N,2) = r(N) + [N-1 prime] + I⁻_{≥5}(N+2)   (= r(N) + I⁻(N+2), BP3 corrected form)
  N ≡ 2 (6), N ≥ 8 : tau(N,2) = r(N) + r(N+2) - [N-3 prime]          (Lemma 13.1 form)
Combined: every even N ≥ 8, N ≠ 10: tau2 N = f N (LB-3 checked this for N ≤ 1000 by kernel computation).
Method per class: an explicit cover (upper bound) and an explicit family of pairwise vertex-disjoint edges that
every cover must meet (lower bound). No component enumeration, no computation.
Not for circulation: J.S. decides. -/

namespace LB4A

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

/-! ### shared helpers -/

def Im (M : ℕ) : ℕ := ((Finset.range (M / 2 + 1)).filter
  (fun p => 5 ≤ p ∧ p.Prime ∧ (M - p).Prime ∧ ¬ (p - 2).Prime ∧ ¬ (M - p - 2).Prime)).card

def f (N : ℕ) : ℕ :=
  if N % 6 = 2 then r N + r (N + 2) - (if (N - 3).Prime then 1 else 0)
  else if N % 6 = 0 then r N + (if (N - 1).Prime then 1 else 0) + Im (N + 2)
  else r (N + 2) + Ip N

/-- lower-isolated partitions of M with both parts ≥ 5 -/
def R (M : ℕ) : Finset ℕ := (Finset.range (M / 2 + 1)).filter
  (fun p => 5 ≤ p ∧ p.Prime ∧ (M - p).Prime ∧ ¬ (p - 2).Prime ∧ ¬ (M - p - 2).Prime)

lemma Im_eq (M : ℕ) : Im M = (R M).card := rfl

lemma mem_R {M a : ℕ} : a ∈ R M ↔
    a ≤ M / 2 ∧ 5 ≤ a ∧ a.Prime ∧ (M - a).Prime ∧ ¬ (a - 2).Prime ∧ ¬ (M - a - 2).Prime := by
  simp [R]

lemma eq3 {n : ℕ} (hn : n.Prime) (h : 3 ∣ n) : n = 3 :=
  ((hn.eq_one_or_self_of_dvd 3 h).resolve_left (by norm_num)).symm

lemma eq2 {n : ℕ} (hn : n.Prime) (h : 2 ∣ n) : n = 2 :=
  ((hn.eq_one_or_self_of_dvd 2 h).resolve_left (by norm_num)).symm

lemma tau2_eq (N v : ℕ) (C : Finset ℕ) (hC : IsCover N C) (hcard : C.card ≤ v)
    (hlow : ∀ C', IsCover N C' → v ≤ C'.card) : tau2 N = v := by
  have hmem : C.card ∈ {k | ∃ C, IsCover N C ∧ C.card = k} := ⟨C, hC, rfl⟩
  unfold tau2
  apply le_antisymm
  · exact (Nat.sInf_le hmem).trans hcard
  · apply le_csInf ⟨_, hmem⟩
    rintro k ⟨C', hC', rfl⟩
    exact hlow C' hC'

/-! ### N ≡ 0 (mod 6) -/
section zero
variable (N : ℕ)

def T3 : Finset ℕ := if (N - 1).Prime then {3} else ∅

lemma mem_T3 {t : ℕ} : t ∈ T3 N ↔ t = 3 ∧ (N - 1).Prime := by
  unfold T3; split_ifs with h <;> simp [h]

lemma card_T3 : (T3 N).card = if (N - 1).Prime then 1 else 0 := by
  unfold T3; split_ifs <;> simp

def h0 (a : ℕ) : ℕ := if a % 6 = 1 then a else N - a

def cover0 : Finset ℕ := (P N).image (h0 N) ∪ T3 N ∪ R (N + 2)

lemma cover0_isCover (h6 : N % 6 = 0) (h12 : 12 ≤ N) : IsCover N (cover0 N) := by
  have hP : ∀ a ∈ P N, h0 N a ∈ cover0 N := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
  intro M hM p hpM hp hq
  rcases hM with rfl | rfl
  · have := hP p (mem_P.mpr ⟨hpM, hp, hq⟩)
    unfold h0 at this
    split_ifs at this
    · exact Or.inl this
    · exact Or.inr this
  · by_cases h5 : 5 ≤ p
    · have hpc : p % 6 = 1 := by
        rcases prime_mod6 hp h5 with h | h
        · exact h
        · exfalso
          have := eq3 hq (by omega)
          omega
      by_cases hA : (p - 2).Prime
      · right
        have ha : p - 2 ∈ P N := mem_P.mpr ⟨by omega, hA,
          by rw [show N - (p - 2) = N + 2 - p by omega]; exact hq⟩
        have := hP _ ha
        rwa [show h0 N (p - 2) = N + 2 - p by unfold h0; rw [if_neg (by omega)]; omega] at this
      · by_cases hB : (N + 2 - p - 2).Prime
        · left
          have hle : p ≤ N / 2 := by
            by_contra hc
            have he : N + 2 - p - 2 = p - 2 := by omega
            exact hA (he ▸ hB)
          have ha : p ∈ P N := mem_P.mpr ⟨hle, hp,
            by rw [show N - p = N + 2 - p - 2 by omega]; exact hB⟩
          have := hP _ ha
          rwa [show h0 N p = p by unfold h0; rw [if_pos hpc]] at this
        · left
          exact Finset.mem_union_right _ (mem_R.mpr ⟨hpM, h5, hp, hq, hA, hB⟩)
    · have hp2 := hp.two_le
      rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl | rfl | rfl
      · exact absurd (eq2 hq (by omega)) (by omega)
      · left
        exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_T3 N).mpr
          ⟨rfl, by rw [show N - 1 = N + 2 - 3 by omega]; exact hq⟩))
      · exact absurd hp (by norm_num)

lemma cover0_card : (cover0 N).card ≤ r N + (if (N - 1).Prime then 1 else 0) + Im (N + 2) := by
  unfold cover0
  calc ((P N).image (h0 N) ∪ T3 N ∪ R (N + 2)).card
        ≤ ((P N).image (h0 N) ∪ T3 N).card + (R (N + 2)).card := Finset.card_union_le _ _
    _ ≤ ((P N).image (h0 N)).card + (T3 N).card + (R (N + 2)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (P N).card + (T3 N).card + (R (N + 2)).card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_image_le (s := P N) (f := h0 N)) _) _
    _ = _ := by rw [card_T3]; rfl

lemma disj_PR {a p : ℕ} (hi : a ∈ P N) (hj : p ∈ R (N + 2)) :
    Disjoint ({a, N - a} : Finset ℕ) ({p, N + 2 - p} : Finset ℕ) := by
  obtain ⟨h1, h2, h3⟩ := mem_P.mp hi
  obtain ⟨k1, k0, -, -, k5, k6⟩ := mem_R.mp hj
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  have key : (N + 2 - p - 2 = N - a ∨ p - 2 = N - a) ∨ (N + 2 - p - 2 = a ∨ p - 2 = a) := by omega
  rcases key with (h | h) | (h | h)
  · exact k6 (h ▸ h3)
  · exact k5 (h ▸ h3)
  · exact k6 (h ▸ h2)
  · exact k5 (h ▸ h2)

lemma disj_PT (h12 : 12 ≤ N) (h6 : N % 6 = 0) {a : ℕ} (hi : a ∈ P N) :
    Disjoint ({a, N - a} : Finset ℕ) ({3, N - 1} : Finset ℕ) := by
  obtain ⟨h1, h2, h3⟩ := mem_P.mp hi
  have ha2 := h2.two_le
  have ha3 : a ≠ 3 := by
    rintro rfl
    have := eq3 h3 (by omega)
    omega
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  omega

lemma disj_TR (h12 : 12 ≤ N) {p : ℕ} (hj : p ∈ R (N + 2)) :
    Disjoint ({3, N - 1} : Finset ℕ) ({p, N + 2 - p} : Finset ℕ) := by
  obtain ⟨k1, k0, -, -, -, -⟩ := mem_R.mp hj
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  omega

lemma lower0 (h6 : N % 6 = 0) (h12 : 12 ≤ N) (C : Finset ℕ) (hC : IsCover N C) :
    r N + (if (N - 1).Prime then 1 else 0) + Im (N + 2) ≤ C.card := by
  classical
  let e : ℕ ⊕ (ℕ ⊕ ℕ) → Finset ℕ := fun x => match x with
    | Sum.inl a => ({a, N - a} : Finset ℕ)
    | Sum.inr (Sum.inl _) => ({3, N - 1} : Finset ℕ)
    | Sum.inr (Sum.inr p) => ({p, N + 2 - p} : Finset ℕ)
  have hS : ((P N).disjSum ((T3 N).disjSum (R (N + 2)))).card =
      r N + (if (N - 1).Prime then 1 else 0) + Im (N + 2) := by
    rw [Finset.card_disjSum, Finset.card_disjSum, card_T3, r_eq, Im_eq]; ring
  rw [← hS]
  apply card_le_of_disjoint _ e C
  · rintro (a | t | p) hi
    · rw [Finset.inl_mem_disjSum] at hi
      obtain ⟨h1, h2, h3⟩ := mem_P.mp hi
      rcases hC N (Or.inl rfl) a h1 h2 h3 with h | h
      · exact ⟨a, by simp [e, h]⟩
      · exact ⟨N - a, by simp [e, h]⟩
    · rw [Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, mem_T3] at hi
      obtain ⟨-, h3⟩ := hi
      rcases hC (N + 2) (Or.inr rfl) 3 (by omega) Nat.prime_three
          (by rw [show N + 2 - 3 = N - 1 by omega]; exact h3) with h | h
      · exact ⟨3, by simp [e, h]⟩
      · exact ⟨N - 1, by simp [e]; rw [show N + 2 - 3 = N - 1 by omega] at h; exact h⟩
    · rw [Finset.inr_mem_disjSum, Finset.inr_mem_disjSum] at hi
      obtain ⟨h1, -, h2, h3, -, -⟩ := mem_R.mp hi
      rcases hC (N + 2) (Or.inr rfl) p h1 h2 h3 with h | h
      · exact ⟨p, by simp [e, h]⟩
      · exact ⟨N + 2 - p, by simp [e, h]⟩
  · rintro (a | t | p) hi (a' | t' | p') hj hne
    · rw [Finset.inl_mem_disjSum] at hi hj
      have h1 := (mem_P.mp hi).1; have h2 := (mem_P.mp hj).1
      have : a ≠ a' := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx hx'
      omega
    · rw [Finset.inl_mem_disjSum] at hi
      exact disj_PT N h12 h6 hi
    · rw [Finset.inl_mem_disjSum] at hi
      rw [Finset.inr_mem_disjSum, Finset.inr_mem_disjSum] at hj
      exact disj_PR N hi hj
    · rw [Finset.inl_mem_disjSum] at hj
      exact (disj_PT N h12 h6 hj).symm
    · rw [Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, mem_T3] at hi hj
      exact absurd (by rw [hi.1, hj.1]) hne
    · rw [Finset.inr_mem_disjSum, Finset.inr_mem_disjSum] at hj
      exact disj_TR N h12 hj
    · rw [Finset.inl_mem_disjSum] at hj
      rw [Finset.inr_mem_disjSum, Finset.inr_mem_disjSum] at hi
      exact (disj_PR N hj hi).symm
    · rw [Finset.inr_mem_disjSum, Finset.inr_mem_disjSum] at hi
      exact (disj_TR N h12 hi).symm
    · rw [Finset.inr_mem_disjSum, Finset.inr_mem_disjSum] at hi hj
      have h1 := (mem_R.mp hi).1; have h2 := (mem_R.mp hj).1
      have : p ≠ p' := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx hx'
      omega

/-- **Theorem (general), N ≡ 0 (mod 6), N ≥ 12.** tau(N,2) = r(N) + [N-1 prime] + I⁻_{≥5}(N+2). -/
theorem theoremA_0mod6 (h6 : N % 6 = 0) (h12 : 12 ≤ N) :
    tau2 N = r N + (if (N - 1).Prime then 1 else 0) + Im (N + 2) :=
  tau2_eq N _ (cover0 N) (cover0_isCover N h6 h12) (cover0_card N) (lower0 N h6 h12)

end zero

/-! ### N ≡ 2 (mod 6) -/
section two
variable (N : ℕ)

def T5 : Finset ℕ := if (N - 3).Prime then {3} else ∅

lemma mem_T5 {t : ℕ} : t ∈ T5 N ↔ t = 3 ∧ (N - 3).Prime := by
  unfold T5; split_ifs with h <;> simp [h]

lemma card_T5 : (T5 N).card = if (N - 3).Prime then 1 else 0 := by
  unfold T5; split_ifs <;> simp

/-- a vertex on an N-edge and on an (N+2)-edge is 3, N-3 or N-1 -/
lemma shared (h6 : N % 6 = 2) {x : ℕ} (hxN : x ≤ N) (hx : x.Prime) (h1 : (N - x).Prime)
    (h2 : (N + 2 - x).Prime) : x = 3 ∨ x = N - 3 ∨ x = N - 1 := by
  have hx2 := hx.two_le
  by_cases h5 : 5 ≤ x
  · rcases prime_mod6 hx h5 with h | h
    · have := eq3 h2 (by omega); omega
    · have := eq3 h1 (by omega); omega
  · rcases (show x = 2 ∨ x = 3 ∨ x = 4 by omega) with rfl | rfl | rfl
    · have := eq2 h1 (by omega)
      have := eq2 h2 (by omega)
      omega
    · left; rfl
    · exact absurd hx (by norm_num)

def cover2 : Finset ℕ := if (N - 3).Prime then ((P N).erase 3 ∪ (P (N + 2)).erase 5 ∪ {N - 3})
  else P N ∪ P (N + 2)

lemma cover2_isCover (h8 : 8 ≤ N) : IsCover N (cover2 N) := by
  intro M hM p hpM hp hq
  unfold cover2
  split_ifs with h3
  · rcases hM with rfl | rfl
    · by_cases hp3 : p = 3
      · subst hp3; right; simp
      · left; simp [hp3, mem_P.mpr ⟨hpM, hp, hq⟩]
    · by_cases hp5 : p = 5
      · subst hp5; right; simp
      · left; simp [hp5, mem_P.mpr ⟨hpM, hp, hq⟩]
  · left
    rcases hM with rfl | rfl
    · exact Finset.mem_union_left _ (mem_P.mpr ⟨hpM, hp, hq⟩)
    · exact Finset.mem_union_right _ (mem_P.mpr ⟨hpM, hp, hq⟩)

lemma cover2_card (h8 : 8 ≤ N) :
    (cover2 N).card ≤ r N + r (N + 2) - (if (N - 3).Prime then 1 else 0) := by
  unfold cover2
  split_ifs with h3
  · have m3 : 3 ∈ P N := mem_P.mpr ⟨by omega, Nat.prime_three, h3⟩
    have m5 : 5 ∈ P (N + 2) := mem_P.mpr ⟨by omega, by norm_num,
      by rw [show N + 2 - 5 = N - 3 by omega]; exact h3⟩
    have c1 := Finset.card_erase_of_mem m3
    have c2 := Finset.card_erase_of_mem m5
    have p1 := Finset.card_pos.mpr ⟨_, m3⟩
    have p2 := Finset.card_pos.mpr ⟨_, m5⟩
    have u1 := Finset.card_union_le ((P N).erase 3 ∪ (P (N + 2)).erase 5) {N - 3}
    have u2 := Finset.card_union_le ((P N).erase 3) ((P (N + 2)).erase 5)
    simp only [Finset.card_singleton] at u1
    rw [r_eq, r_eq]
    omega
  · simpa [r_eq] using Finset.card_union_le (P N) (P (N + 2))

lemma disj2 (h6 : N % 6 = 2) (h8 : 8 ≤ N) {a b : ℕ} (hi : a ∈ P N) (hT : a ∉ T5 N) (hj : b ∈ P (N + 2)) :
    Disjoint ({a, N - a} : Finset ℕ) ({b, N + 2 - b} : Finset ℕ) := by
  obtain ⟨h1, h2, h3⟩ := mem_P.mp hi
  obtain ⟨k1, k2, k3⟩ := mem_P.mp hj
  have ha2 := h2.two_le
  have ha3 : a ≠ 3 := fun h => hT ((mem_T5 N).mpr ⟨h, h ▸ h3⟩)
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  have hxN : x ≤ N := by omega
  have hxp : x.Prime := by rcases hx with rfl | rfl <;> assumption
  have hx1 : (N - x).Prime := by
    rcases hx with rfl | rfl
    · exact h3
    · rwa [show N - (N - a) = a by omega]
  have hx2 : (N + 2 - x).Prime := by
    rcases hx' with rfl | rfl
    · exact k3
    · rwa [show N + 2 - (N + 2 - b) = b by omega]
  rcases shared N h6 hxN hxp hx1 hx2 with h | h | h <;> omega

lemma lower2 (h6 : N % 6 = 2) (h8 : 8 ≤ N) (C : Finset ℕ) (hC : IsCover N C) :
    r N + r (N + 2) - (if (N - 3).Prime then 1 else 0) ≤ C.card := by
  classical
  let e : ℕ ⊕ ℕ → Finset ℕ := fun x => match x with
    | Sum.inl a => ({a, N - a} : Finset ℕ)
    | Sum.inr b => ({b, N + 2 - b} : Finset ℕ)
  have hsub : T5 N ⊆ P N := by
    intro t ht
    obtain ⟨rfl, h3⟩ := (mem_T5 N).mp ht
    exact mem_P.mpr ⟨by omega, Nat.prime_three, h3⟩
  have hS : ((P N \ T5 N).disjSum (P (N + 2))).card =
      r N + r (N + 2) - (if (N - 3).Prime then 1 else 0) := by
    rw [Finset.card_disjSum, Finset.card_sdiff_of_subset hsub, card_T5, r_eq, r_eq]
    have : (if (N - 3).Prime then 1 else 0) ≤ (P N).card := by
      rw [← card_T5]; exact Finset.card_le_card hsub
    omega
  rw [← hS]
  apply card_le_of_disjoint _ e C
  · rintro (a | b) hi
    · rw [Finset.inl_mem_disjSum, Finset.mem_sdiff] at hi
      obtain ⟨h1, h2, h3⟩ := mem_P.mp hi.1
      rcases hC N (Or.inl rfl) a h1 h2 h3 with h | h
      · exact ⟨a, by simp [e, h]⟩
      · exact ⟨N - a, by simp [e, h]⟩
    · rw [Finset.inr_mem_disjSum] at hi
      obtain ⟨h1, h2, h3⟩ := mem_P.mp hi
      rcases hC (N + 2) (Or.inr rfl) b h1 h2 h3 with h | h
      · exact ⟨b, by simp [e, h]⟩
      · exact ⟨N + 2 - b, by simp [e, h]⟩
  · rintro (a | b) hi (a' | b') hj hne
    · rw [Finset.inl_mem_disjSum, Finset.mem_sdiff] at hi hj
      have h1 := (mem_P.mp hi.1).1; have h2 := (mem_P.mp hj.1).1
      have : a ≠ a' := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx hx'
      omega
    · rw [Finset.inl_mem_disjSum, Finset.mem_sdiff] at hi
      rw [Finset.inr_mem_disjSum] at hj
      exact disj2 N h6 h8 hi.1 hi.2 hj
    · rw [Finset.inl_mem_disjSum, Finset.mem_sdiff] at hj
      rw [Finset.inr_mem_disjSum] at hi
      exact (disj2 N h6 h8 hj.1 hj.2 hi).symm
    · rw [Finset.inr_mem_disjSum] at hi hj
      have h1 := (mem_P.mp hi).1; have h2 := (mem_P.mp hj).1
      have : b ≠ b' := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx hx'
      omega

/-- **Theorem (general), N ≡ 2 (mod 6), N ≥ 8.** tau(N,2) = r(N) + r(N+2) - [N-3 prime]. -/
theorem theoremA_2mod6 (h6 : N % 6 = 2) (h8 : 8 ≤ N) :
    tau2 N = r N + r (N + 2) - (if (N - 3).Prime then 1 else 0) :=
  tau2_eq N _ (cover2 N) (cover2_isCover N h8) (cover2_card N h8) (lower2 N h6 h8)

end two

/-- **Theorem A, all residues.** For every even N ≥ 8 with N ≠ 10: tau(N,2) = f(N). -/
theorem theoremA_all (N : ℕ) (hN : N % 2 = 0) (h8 : 8 ≤ N) (h10 : N ≠ 10) : tau2 N = f N := by
  unfold f
  by_cases h2 : N % 6 = 2
  · rw [if_pos h2]; exact theoremA_2mod6 N h2 h8
  · rw [if_neg h2]
    by_cases h0 : N % 6 = 0
    · rw [if_pos h0]; exact theoremA_0mod6 N h0 (by omega)
    · rw [if_neg h0]; exact theoremA_4mod6 N (by omega) (by omega)

end LB4A



end V22_LB4_TheoremA_all
