import Mathlib

/-!
# v21 run (28 Dec 2026), lane G2-3: Lemma 13.1 (two-column window cover number)

For the window of two even columns `N, N + 2`, `τ(N, 2)` is the least size of a set `C` of primes
meeting every representation `N' = p + q` (`p = q` allowed) with `N' ∈ {N, N + 2}`: the minimum
vertex cover of the sum graph. If `N ≡ 2 (mod 6)` and `N ≥ 8`, then
`τ(N, 2) = r(N) + r(N + 2) - [N - 3 prime]` (`r` unordered, `p ≤ q`).
So a two-column window on `{2, 4} mod 6` saves at most one deletion, exactly `[N - 3 prime]`.
The proof needs no König: the edges form two matchings on the classes `1` and `2 mod 3`, joined only
along `5 - (N-3) - 3 - (N-1)`. (Blind check: BP12.)
-/

namespace GoldbachObservations.V21Window

open Finset

/-- Smaller parts `p ≤ N/2` of representations `N = p + q`. -/
def P (N : ℕ) : Finset ℕ := (range (N / 2 + 1)).filter (fun p => p.Prime ∧ (N - p).Prime)

/-- `r(N)`, unordered, `p ≤ q`. -/
def r (N : ℕ) : ℕ := #(P N)

/-- `C` meets every representation of `N` or `N + 2`. -/
def IsCover (N : ℕ) (C : Finset ℕ) : Prop :=
  ∀ p q, p.Prime → q.Prime → (p + q = N ∨ p + q = N + 2) → p ∈ C ∨ q ∈ C

/-- The claimed cover number. -/
def bound (N : ℕ) : ℕ := r N + r (N + 2) - (if (N - 3).Prime then 1 else 0)

/-- The edge family: every edge of column `N` except `{3, N - 3}`, and every edge of `N + 2`,
indexed by smaller part and column (`false` = `N`, `true` = `N + 2`). -/
def J (N : ℕ) : Finset (ℕ × Bool) := ((P N).erase 3 ×ˢ {false}) ∪ (P (N + 2) ×ˢ {true})

/-- Column of an index. -/
def col (N : ℕ) (i : ℕ × Bool) : ℕ := if i.2 then N + 2 else N

lemma mem_P {N p : ℕ} : p ∈ P N ↔ 2 * p ≤ N ∧ p.Prime ∧ (N - p).Prime := by
  simp only [P, mem_filter, mem_range]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩

lemma res3 {y : ℕ} (hy : y.Prime) : y = 3 ∨ y % 3 = 1 ∨ y % 3 = 2 := by
  rcases Nat.lt_or_ge y 4 with h | h
  · interval_cases y <;> simp_all; norm_num at hy
  · right
    have : ¬ 3 ∣ y := fun h3 => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hy).mp h3; omega
    omega

lemma mem_J {N : ℕ} {i : ℕ × Bool} :
    i ∈ J N ↔ (i.2 = false ∧ i.1 ≠ 3 ∧ i.1 ∈ P N) ∨ (i.2 = true ∧ i.1 ∈ P (N + 2)) := by
  obtain ⟨p, b⟩ := i
  cases b <;> simp [J]

lemma card_J (N : ℕ) (h8 : 8 ≤ N) : #(J N) = bound N := by
  have hdisj : Disjoint ((P N).erase 3 ×ˢ ({false} : Finset Bool)) (P (N + 2) ×ˢ {true}) := by
    rw [disjoint_left]; rintro ⟨p, b⟩ h1 h2; simp at h1 h2; rw [h1.2.2] at h2; simp at h2
  rw [J, card_union_of_disjoint hdisj, card_product, card_product, card_singleton, card_singleton,
    mul_one, mul_one, bound, r, r]
  by_cases h : (N - 3).Prime
  · have h3 : 3 ∈ P N := mem_P.mpr ⟨by omega, Nat.prime_three, h⟩
    rw [card_erase_of_mem h3]; simp only [h, ↓reduceIte]
    have := card_pos.mpr ⟨3, h3⟩; omega
  · have h3 : 3 ∉ P N := fun h3 => h (mem_P.mp h3).2.2
    rw [erase_eq_of_notMem h3]; simp [h]

/-- The two edges of distinct indices of `J` share no vertex. -/
lemma J_disjoint (N : ℕ) (h6 : N % 6 = 2) {i j : ℕ × Bool}
    (hi : i ∈ J N) (hj : j ∈ J N) (x : ℕ)
    (hxi : x = i.1 ∨ x = col N i - i.1) (hxj : x = j.1 ∨ x = col N j - j.1) : i = j := by
  obtain ⟨p, b⟩ := i
  obtain ⟨p', b'⟩ := j
  simp only [mem_J] at hi hj
  simp only [col] at hxi hxj
  rcases hi with ⟨rfl, hp3, hp⟩ | ⟨rfl, hp⟩ <;> rcases hj with ⟨rfl, hp3', hp'⟩ | ⟨rfl, hp'⟩ <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] at hxi hxj <;>
    obtain ⟨h1, hpp, hpq⟩ := mem_P.mp hp <;> obtain ⟨h1', hpp', hpq'⟩ := mem_P.mp hp'
  · -- both in column N
    have : p = p' := by omega
    rw [this]
  · -- p in column N (p ≠ 3), p' in column N + 2
    exfalso
    have r1 := res3 hpp; have r2 := res3 hpq; have r3 := res3 hpp'; have r4 := res3 hpq'
    have := hpp.two_le; have := hpq.two_le; have := hpp'.two_le; have := hpq'.two_le
    rcases r1 with r1 | r1 | r1 <;> rcases r2 with r2 | r2 | r2 <;> rcases r3 with r3 | r3 | r3 <;>
      rcases r4 with r4 | r4 | r4 <;> omega
  · exfalso
    have r1 := res3 hpp; have r2 := res3 hpq; have r3 := res3 hpp'; have r4 := res3 hpq'
    have := hpp.two_le; have := hpq.two_le; have := hpp'.two_le; have := hpq'.two_le
    rcases r1 with r1 | r1 | r1 <;> rcases r2 with r2 | r2 | r2 <;> rcases r3 with r3 | r3 | r3 <;>
      rcases r4 with r4 | r4 | r4 <;> omega
  · have : p = p' := by omega
    rw [this]

theorem lemma_13_1_lower (N : ℕ) (h6 : N % 6 = 2) (h8 : 8 ≤ N) (C : Finset ℕ)
    (hC : IsCover N C) : bound N ≤ #C := by
  classical
  rw [← card_J N h8]
  let g : ℕ × Bool → ℕ := fun i => if i.1 ∈ C then i.1 else col N i - i.1
  have hmem : ∀ i ∈ J N, i.1.Prime ∧ (col N i - i.1).Prime ∧ 2 * i.1 ≤ col N i := by
    intro i hi
    rcases mem_J.mp hi with ⟨h2, _, hp⟩ | ⟨h2, hp⟩ <;> obtain ⟨a, b, c⟩ := mem_P.mp hp <;>
      simp only [col, h2, Bool.false_eq_true, ite_false, ite_true] <;> exact ⟨b, c, a⟩
  apply card_le_card_of_injOn g
  · intro i hi
    obtain ⟨a, b, c⟩ := hmem i hi
    have hsum : i.1 + (col N i - i.1) = N ∨ i.1 + (col N i - i.1) = N + 2 := by
      simp only [col] at c ⊢; split_ifs at c ⊢ <;> omega
    simp only [g]
    split_ifs with h
    · exact h
    · exact (hC _ _ a b hsum).resolve_left h
  · intro i hi j hj hij
    have hxi : g i = i.1 ∨ g i = col N i - i.1 := by simp only [g]; split_ifs <;> simp
    have hxj : g j = j.1 ∨ g j = col N j - j.1 := by simp only [g]; split_ifs <;> simp
    rw [hij] at hxi
    exact J_disjoint N h6 hi hj (g j) hxi hxj

/-- The explicit cover: smaller parts, with `N - 3` in place of `5` (in column `N + 2`) when
`N - 3` is prime, which then also covers `{3, N - 3}`. -/
def cover (N : ℕ) : Finset ℕ :=
  (J N).image (fun i => if i.2 = true ∧ i.1 = 5 ∧ (N - 3).Prime then N - 3 else i.1)

lemma cover_isCover (N : ℕ) (h6 : N % 6 = 2) (h8 : 8 ≤ N) : IsCover N (cover N) := by
  -- the case `p ≤ q`
  have key : ∀ p q, p.Prime → q.Prime → (p + q = N ∨ p + q = N + 2) → p ≤ q →
      p ∈ cover N ∨ q ∈ cover N := by
    intro p q hp hq hs hpq
    rcases hs with hs | hs
    · by_cases h3 : p = 3
      · -- edge {3, N - 3}: covered by N - 3 from index (5, true)
        right
        have hN3 : (N - 3).Prime := by rw [show N - 3 = q by omega]; exact hq
        have h5 : (5, true) ∈ J N := mem_J.mpr (Or.inr ⟨rfl, mem_P.mpr ⟨by omega, by norm_num,
          by rw [show N + 2 - 5 = N - 3 by omega]; exact hN3⟩⟩)
        refine mem_image.mpr ⟨(5, true), h5, ?_⟩
        simp only [hN3, and_true, ite_true]; omega
      · left
        have hJ : (p, false) ∈ J N := mem_J.mpr (Or.inl ⟨rfl, h3, mem_P.mpr ⟨by omega, hp,
          by rw [show N - p = q by omega]; exact hq⟩⟩)
        exact mem_image.mpr ⟨(p, false), hJ, by simp⟩
    · have hJ : (p, true) ∈ J N := mem_J.mpr (Or.inr ⟨rfl, mem_P.mpr ⟨by omega, hp,
          by rw [show N + 2 - p = q by omega]; exact hq⟩⟩)
      by_cases hc : p = 5 ∧ (N - 3).Prime
      · right
        refine mem_image.mpr ⟨(p, true), hJ, ?_⟩
        simp only [hc, and_self, ite_true]; omega
      · left
        refine mem_image.mpr ⟨(p, true), hJ, ?_⟩
        simp only [true_and]; exact (ite_eq_right_iff.mpr (fun h => absurd h hc))
  intro p q hp hq hs
  rcases le_total p q with h | h
  · exact key p q hp hq hs h
  · exact (key q p hq hp (by omega) h).symm

theorem lemma_13_1_upper (N : ℕ) (h6 : N % 6 = 2) (h8 : 8 ≤ N) :
    ∃ C, IsCover N C ∧ #C = bound N := by
  refine ⟨cover N, cover_isCover N h6 h8, le_antisymm ?_ (lemma_13_1_lower N h6 h8 _
    (cover_isCover N h6 h8))⟩
  rw [← card_J N h8]; exact card_image_le

end GoldbachObservations.V21Window
