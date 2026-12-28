import Mathlib
import GoldbachObservations.RX

/-!
# v20 run (27 Dec 2026), lane T2: Theorem RX-S (structure of extremal sets)

A set is `(k,l)`-extremal if it has `h(k,l)` points and no `k`-cup and no `l`-cap
(`h(k,l) = C(k+l-4, k-2) + C(k+l-6, k-3)`). Here `k = a + 4` and `l = b + 4`.

**Theorem RX-S.** Let `S` be `(k,l)`-extremal with `k, l ≥ 4`, let `B` be the set of right
endpoints of `(k-1)`-cups of `S`, and let `A = S \ B`. Then:
* `B` is a final segment of `S`, so every point of `A` lies below every point of `B`;
* `A` is `(k-1,l)`-extremal and `B` is `(k,l-1)`-extremal;
* `A` is exactly the set of left endpoints of `(l-1)`-caps of `S`.

So `A` consists of the first `h(k-1,l)` points and `B` of the last `h(k,l-1)` points. The proof
of `split` has to be tight at every step, and the cut lemma (`cupEnds_final`) makes `B` a final
segment. The cap side follows from the reflection `x ↦ -x`, which exchanges cups and caps.
-/

namespace GoldbachObservations.RX

open Finset

/-! ### Symmetry of `h` and reflection -/

lemma Hr_symm (a b : ℕ) : Hr (a + 1) (b + 1) = Hr (b + 1) (a + 1) := by
  rw [Hr_closed, Hr_closed, show a + b + 2 = (a + 1) + (b + 1) by ring, Nat.choose_symm_add,
    Nat.choose_symm_add, show b + a + 2 = (a + 1) + (b + 1) by ring, add_comm b a]

/-- Reverse and negate the first `k` terms. -/
def rev (g : ℕ → ℝ) (k : ℕ) : ℕ → ℝ := fun i => -g (k - 1 - i)

lemma cup_rev {g : ℕ → ℝ} {k : ℕ} (h : Cup g k) : Cap (rev g k) k := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [rev]
    have := h.1 (k - 2 - i) (by omega)
    rw [show k - 2 - i + 1 = k - 1 - i by omega] at this
    rw [show k - 1 - (i + 1) = k - 2 - i by omega]; linarith
  · simp only [rev]
    have := h.2 (k - 3 - i) (by omega)
    rw [show k - 3 - i + 1 = k - 1 - (i + 2) + 1 by omega,
      show k - 3 - i + 2 = k - 1 - i by omega, show k - 3 - i = k - 1 - (i + 2) by omega] at this
    rw [show k - 1 - (i + 1) = k - 1 - (i + 2) + 1 by omega]; linarith

lemma cap_rev {g : ℕ → ℝ} {k : ℕ} (h : Cap g k) : Cup (rev g k) k := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [rev]
    have := h.1 (k - 2 - i) (by omega)
    rw [show k - 2 - i + 1 = k - 1 - i by omega] at this
    rw [show k - 1 - (i + 1) = k - 2 - i by omega]; linarith
  · simp only [rev]
    have := h.2 (k - 3 - i) (by omega)
    rw [show k - 3 - i + 1 = k - 1 - (i + 2) + 1 by omega,
      show k - 3 - i + 2 = k - 1 - i by omega, show k - 3 - i = k - 1 - (i + 2) by omega] at this
    rw [show k - 1 - (i + 1) = k - 1 - (i + 2) + 1 by omega]; linarith

/-- `-S`. -/
noncomputable def negS (S : Finset ℝ) : Finset ℝ := S.image (fun x => -x)

lemma mem_negS {S : Finset ℝ} {x : ℝ} : x ∈ negS S ↔ -x ∈ S := by
  unfold negS; constructor
  · intro h; obtain ⟨y, hy, rfl⟩ := mem_image.1 h; simpa using hy
  · intro h; exact mem_image.2 ⟨-x, h, by simp⟩

lemma card_negS (S : Finset ℝ) : (negS S).card = S.card :=
  card_image_of_injective _ neg_injective

lemma rev_mem {S : Finset ℝ} {g : ℕ → ℝ} {k : ℕ} (hg : ∀ i, i < k → g i ∈ S) :
    ∀ i, i < k → rev g k i ∈ negS S := by
  intro i hi; rw [mem_negS]; simp only [rev, neg_neg]; exact hg _ (by omega)

lemma rev_mem' {S : Finset ℝ} {g : ℕ → ℝ} {k : ℕ} (hg : ∀ i, i < k → g i ∈ negS S) :
    ∀ i, i < k → rev g k i ∈ S := by
  intro i hi; simp only [rev]; exact mem_negS.1 (hg _ (by omega))

lemma hasCup_negS {S : Finset ℝ} {k : ℕ} : HasCup (negS S) k ↔ HasCap S k :=
  ⟨fun ⟨g, hg, hc⟩ => ⟨rev g k, rev_mem' hg, cup_rev hc⟩,
   fun ⟨g, hg, hc⟩ => ⟨rev g k, rev_mem hg, cap_rev hc⟩⟩

lemma hasCap_negS {S : Finset ℝ} {k : ℕ} : HasCap (negS S) k ↔ HasCup S k :=
  ⟨fun ⟨g, hg, hc⟩ => ⟨rev g k, rev_mem' hg, cap_rev hc⟩,
   fun ⟨g, hg, hc⟩ => ⟨rev g k, rev_mem hg, cup_rev hc⟩⟩

/-! ### Cut lemma and cap starts -/

/-- Cut lemma (S0): the right endpoints of `m`-cups form a final segment. -/
lemma cupEnds_final {S : Finset ℝ} {m : ℕ} (hm : 2 ≤ m) {x y : ℝ} (hx : x ∈ cupEnds S m)
    (hy : y ∈ S) (hxy : x ≤ y) : y ∈ cupEnds S m := by
  obtain ⟨-, g, hgS, hg, hgx⟩ := mem_cupEnds.1 hx
  refine mem_cupEnds.2 ⟨hy, fun i => if i = m - 1 then y else g i, fun i hi => ?_, ⟨?_, ?_⟩,
    by simp⟩
  · by_cases h : i = m - 1
    · simp [h, hy]
    · simp only [h, ite_false]; exact hgS i hi
  · intro i hi
    by_cases h : i + 1 = m - 1
    · simp only [h, show i ≠ m - 1 by omega, ite_true, ite_false]
      have := hg.1 i hi; rw [h, hgx] at this; linarith
    · simp only [h, show i ≠ m - 1 by omega, ite_false]; exact hg.1 i hi
  · intro i hi
    by_cases h : i + 2 = m - 1
    · simp only [h, show i ≠ m - 1 by omega, show i + 1 ≠ m - 1 by omega, ite_true, ite_false]
      have := hg.2 i hi; rw [h, hgx] at this; linarith
    · simp only [h, show i ≠ m - 1 by omega, show i + 1 ≠ m - 1 by omega, ite_false]
      exact hg.2 i hi

/-- Left endpoints of `m`-caps of `S`. -/
noncomputable def capStarts (S : Finset ℝ) (m : ℕ) : Finset ℝ :=
  haveI := Classical.decPred (fun x : ℝ => ∃ g, (∀ i, i < m → g i ∈ S) ∧ Cap g m ∧ g 0 = x)
  S.filter (fun x => ∃ g, (∀ i, i < m → g i ∈ S) ∧ Cap g m ∧ g 0 = x)

lemma mem_capStarts {S : Finset ℝ} {m : ℕ} {x : ℝ} :
    x ∈ capStarts S m ↔ x ∈ S ∧ ∃ g, (∀ i, i < m → g i ∈ S) ∧ Cap g m ∧ g 0 = x := by
  classical
  unfold capStarts; exact Finset.mem_filter

lemma mem_capStarts_iff {S : Finset ℝ} {m : ℕ} (hm : 1 ≤ m) {x : ℝ} :
    x ∈ capStarts S m ↔ -x ∈ cupEnds (negS S) m := by
  rw [mem_capStarts, mem_cupEnds, mem_negS, neg_neg]
  constructor
  · rintro ⟨hx, g, hgS, hg, hg0⟩
    refine ⟨hx, rev g m, rev_mem hgS, cap_rev hg, ?_⟩
    simp only [rev, show m - 1 - (m - 1) = 0 by omega, hg0]
  · rintro ⟨hx, g, hgS, hg, hg0⟩
    refine ⟨hx, rev g m, rev_mem' hgS, cup_rev hg, ?_⟩
    simp only [rev, show m - 1 - 0 = m - 1 by omega, hg0, neg_neg]

/-- Two initial segments of `S` with the same size are equal. -/
lemma initial_eq {S X Y : Finset ℝ} (hX : X ⊆ S) (hY : Y ⊆ S)
    (hXd : ∀ x ∈ X, ∀ y ∈ S, y ≤ x → y ∈ X) (hYd : ∀ x ∈ Y, ∀ y ∈ S, y ≤ x → y ∈ Y)
    (hc : X.card = Y.card) : X = Y := by
  have hcomp : X ⊆ Y ∨ Y ⊆ X := by
    by_contra h
    push Not at h
    obtain ⟨⟨x, hxX, hxY⟩, ⟨y, hyY, hyX⟩⟩ := And.intro (not_subset.1 h.1) (not_subset.1 h.2)
    rcases le_total x y with hxy | hxy
    · exact hxY (hYd y hyY x (hX hxX) hxy)
    · exact hyX (hXd x hxX y (hY hyY) hxy)
  rcases hcomp with h | h
  · exact eq_of_subset_of_card_le h hc.ge
  · exact (eq_of_subset_of_card_le h hc.le).symm

/-! ### Theorem RX-S -/

/-- **Theorem RX-S.** Structure of a `(a+4, b+4)`-extremal set `S`, with `B` the right endpoints
of its `(a+3)`-cups and `A = S \ B`. -/
theorem theoremRXS (a b : ℕ) (S : Finset ℝ) (hc : S.card = Hr (a + 2) (b + 2))
    (hk : ¬ HasCup S (a + 4)) (hl : ¬ HasCap S (b + 4)) :
    (cupEnds S (a + 3)).card = Hr (a + 2) (b + 1) ∧
    ¬ HasCup (cupEnds S (a + 3)) (a + 4) ∧ ¬ HasCap (cupEnds S (a + 3)) (b + 3) ∧
    (S \ cupEnds S (a + 3)).card = Hr (a + 1) (b + 2) ∧
    ¬ HasCup (S \ cupEnds S (a + 3)) (a + 3) ∧ ¬ HasCap (S \ cupEnds S (a + 3)) (b + 4) ∧
    (∀ x ∈ S \ cupEnds S (a + 3), ∀ y ∈ cupEnds S (a + 3), x < y) ∧
    S \ cupEnds S (a + 3) = capStarts S (b + 3) := by
  obtain ⟨c1, c2, c3, c4⟩ := split_cupEnds S a b hk hl
  have e1 : (S \ cupEnds S (a + 3)).card ≤ Hr (a + 1) (b + 2) := upper a (b + 1) _ c1 c2
  have e2 : (cupEnds S (a + 3)).card ≤ Hr (a + 2) (b + 1) := upper (a + 1) b _ c3 c4
  have e3 := card_sdiff_add_card_eq_card (cupEnds_subset S (a + 3))
  have hrec : Hr (a + 2) (b + 2) = Hr (a + 1) (b + 2) + Hr (a + 2) (b + 1) := by
    rw [Hr_succ_succ, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have below : ∀ x ∈ S \ cupEnds S (a + 3), ∀ y ∈ cupEnds S (a + 3), x < y := by
    intro x hx y hy
    by_contra h
    push Not at h
    exact (mem_sdiff.1 hx).2 (cupEnds_final (by omega) hy (mem_sdiff.1 hx).1 h)
  refine ⟨by omega, c3, c4, by omega, c1, c2, below, ?_⟩
  -- the cap side, by reflection
  have hk' : ¬ HasCup (negS S) (b + 4) := fun h => hl (hasCup_negS.1 h)
  have hl' : ¬ HasCap (negS S) (a + 4) := fun h => hk (hasCap_negS.1 h)
  obtain ⟨d1, d2, d3, d4⟩ := split_cupEnds (negS S) b a hk' hl'
  have f1 : (negS S \ cupEnds (negS S) (b + 3)).card ≤ Hr (b + 1) (a + 2) :=
    upper b (a + 1) _ d1 d2
  have f2 : (cupEnds (negS S) (b + 3)).card ≤ Hr (b + 2) (a + 1) := upper (b + 1) a _ d3 d4
  have f3 := card_sdiff_add_card_eq_card (cupEnds_subset (negS S) (b + 3))
  have hrec' : Hr (b + 2) (a + 2) = Hr (b + 1) (a + 2) + Hr (b + 2) (a + 1) := by
    rw [Hr_succ_succ, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hS' : (negS S).card = Hr (b + 2) (a + 2) := by
    rw [card_negS, hc, Hr_symm]
  have hB' : (cupEnds (negS S) (b + 3)).card = Hr (b + 2) (a + 1) := by omega
  have himg : (capStarts S (b + 3)).image (fun x => -x) = cupEnds (negS S) (b + 3) := by
    ext y
    rw [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (mem_capStarts_iff (by omega)).1 hx
    · intro hy
      exact ⟨-y, (mem_capStarts_iff (by omega)).2 (by simpa using hy), by simp⟩
  have hC : (capStarts S (b + 3)).card = Hr (a + 1) (b + 2) := by
    rw [← card_image_of_injective _ neg_injective, himg, hB', Hr_symm]
  apply initial_eq Finset.sdiff_subset (fun x hx => (mem_capStarts.1 hx).1)
  · intro x hx y hy hyx
    refine mem_sdiff.2 ⟨hy, fun hyB => (mem_sdiff.1 hx).2 ?_⟩
    rcases eq_or_lt_of_le hyx with h | h
    · exact h ▸ hyB
    · exact cupEnds_final (by omega) hyB (mem_sdiff.1 hx).1 h.le
  · intro x hx y hy hyx
    rw [mem_capStarts_iff (by omega)] at hx ⊢
    exact cupEnds_final (by omega) hx (mem_negS.2 (by simpa using hy)) (by linarith)
  · omega

end GoldbachObservations.RX
