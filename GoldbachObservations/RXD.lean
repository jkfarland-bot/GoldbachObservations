import Mathlib
import GoldbachObservations.RXS

/-!
# v20 run (27 Dec 2026), lane T2: Lemma D (junction gaps of extremal sets)

**Lemma D** (blind prover BP11). Let `S` be `(k,l)`-extremal with `k, l ≥ 4`, split as `A | B` by
RX-S. Then the junction gap `min B - max A` is at least `diam A` and at least `diam B`.

The proof is a simultaneous induction on `k + l`. The induction carries Lemma D together with the
"spine facts", which are cups and caps through prescribed pairs of consecutive points:
* (a) a `(k-1)`-cup ends with the last two points;
* (b) a `(k-1)`-cup starts with the first two points;
* (c) if `l ≥ 4`, a `(k-1)`-cup starts with the first and third points;
* the primed facts are the mirror images, for caps.

The reflection `x ↦ -x` exchanges each fact with its mirror and swaps `k` and `l`. In this file
`k = a + 3` and `l = b + 3`. Lemma D is stated without `min` or `max`: every difference inside `A`,
and every difference inside `B`, is at most every difference `q - p` with `p ∈ A` and `q ∈ B`.
-/

namespace GoldbachObservations.RX

open Finset

/-! ### Infrastructure -/

/-- Increasing enumeration of a finite set. -/
lemma enum (S : Finset ℝ) : ∃ x : ℕ → ℝ, (∀ i, i < S.card → x i ∈ S) ∧
    (∀ i j, i < j → j < S.card → x i < x j) ∧ (∀ y ∈ S, ∃ i, i < S.card ∧ x i = y) := by
  set e := S.orderEmbOfFin rfl
  refine ⟨fun i => if h : i < S.card then e ⟨i, h⟩ else 0, fun i hi => ?_,
    fun i j hij hj => ?_, fun y hy => ?_⟩
  · simp only [hi, dite_true]; exact Finset.orderEmbOfFin_mem S rfl _
  · simp only [show i < S.card by omega, hj, dite_true]
    exact e.strictMono (Fin.mk_lt_mk.2 hij)
  · have : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    exact ⟨i, hi, by simp [hi]⟩

/-- `(s, t)` are the last two points of `Y`. -/
def Top2 (Y : Finset ℝ) (s t : ℝ) : Prop :=
  s ∈ Y ∧ t ∈ Y ∧ s < t ∧ ∀ y ∈ Y, y ≤ t ∧ (y < t → y ≤ s)

/-- `(s, t)` are the first two points of `Y`. -/
def Bot2 (Y : Finset ℝ) (s t : ℝ) : Prop :=
  s ∈ Y ∧ t ∈ Y ∧ s < t ∧ ∀ y ∈ Y, s ≤ y ∧ (s < y → t ≤ y)

/-- `(s, t, w)` are the first three points of `Y`. -/
def Bot3 (Y : Finset ℝ) (s t w : ℝ) : Prop :=
  Bot2 Y s t ∧ w ∈ Y ∧ t < w ∧ ∀ y ∈ Y, t < y → w ≤ y

/-- `(r, s, t)` are the last three points of `Y`. -/
def Top3 (Y : Finset ℝ) (r s t : ℝ) : Prop :=
  Top2 Y s t ∧ r ∈ Y ∧ r < s ∧ ∀ y ∈ Y, y < s → y ≤ r

lemma top2_negS {Y : Finset ℝ} {s t : ℝ} : Top2 Y s t ↔ Bot2 (negS Y) (-t) (-s) := by
  simp only [Top2, Bot2, mem_negS, neg_neg]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h2, h1, by linarith, fun y hy => ⟨?_, fun h => ?_⟩⟩
    · linarith [(h4 (-y) hy).1]
    · have := (h4 (-y) hy).2 (by linarith); linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h2, h1, by linarith, fun y hy => ⟨?_, fun h => ?_⟩⟩
    · have := (h4 (-y) (by simpa using hy)).1; linarith
    · have := (h4 (-y) (by simpa using hy)).2 (by linarith); linarith

lemma bot2_negS {Y : Finset ℝ} {s t : ℝ} : Bot2 Y s t ↔ Top2 (negS Y) (-t) (-s) := by
  simp only [Top2, Bot2, mem_negS, neg_neg]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h2, h1, by linarith, fun y hy => ⟨?_, fun h => ?_⟩⟩
    · linarith [(h4 (-y) hy).1]
    · have := (h4 (-y) hy).2 (by linarith); linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h2, h1, by linarith, fun y hy => ⟨?_, fun h => ?_⟩⟩
    · have := (h4 (-y) (by simpa using hy)).1; linarith
    · have := (h4 (-y) (by simpa using hy)).2 (by linarith); linarith

lemma top3_negS {Y : Finset ℝ} {r s t : ℝ} : Top3 Y r s t ↔ Bot3 (negS Y) (-t) (-s) (-r) := by
  unfold Top3 Bot3
  rw [top2_negS]
  simp only [mem_negS, neg_neg]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by linarith, fun y hy hy' => by have := h4 (-y) hy (by linarith); linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by linarith, fun y hy hy' => by
      have := h4 (-y) (by simpa using hy) (by linarith); linarith⟩

lemma exists_top2 {Y : Finset ℝ} (h : 2 ≤ Y.card) : ∃ s t, Top2 Y s t := by
  obtain ⟨x, hxS, hx, hsurj⟩ := enum Y
  refine ⟨x (Y.card - 2), x (Y.card - 1), hxS _ (by omega), hxS _ (by omega),
    hx _ _ (by omega) (by omega), fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hsurj y hy
  refine ⟨?_, fun h' => ?_⟩
  · rcases Nat.lt_or_ge i (Y.card - 1) with h1 | h1
    · exact (hx _ _ h1 (by omega)).le
    · rw [show i = Y.card - 1 by omega]
  · rcases Nat.lt_or_ge i (Y.card - 2) with h1 | h1
    · exact (hx _ _ h1 (by omega)).le
    · rcases (show i = Y.card - 2 ∨ i = Y.card - 1 by omega) with h2 | h2
      · rw [h2]
      · rw [h2] at h'; exact absurd h' (lt_irrefl _)

lemma exists_top3 {Y : Finset ℝ} (h : 3 ≤ Y.card) : ∃ r s t, Top3 Y r s t := by
  obtain ⟨x, hxS, hx, hsurj⟩ := enum Y
  have top : Top2 Y (x (Y.card - 2)) (x (Y.card - 1)) := by
    refine ⟨hxS _ (by omega), hxS _ (by omega), hx _ _ (by omega) (by omega), fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := hsurj y hy
    refine ⟨?_, fun h' => ?_⟩
    · rcases Nat.lt_or_ge i (Y.card - 1) with h1 | h1
      · exact (hx _ _ h1 (by omega)).le
      · rw [show i = Y.card - 1 by omega]
    · rcases Nat.lt_or_ge i (Y.card - 2) with h1 | h1
      · exact (hx _ _ h1 (by omega)).le
      · rcases (show i = Y.card - 2 ∨ i = Y.card - 1 by omega) with h2 | h2
        · rw [h2]
        · rw [h2] at h'; exact absurd h' (lt_irrefl _)
  refine ⟨x (Y.card - 3), _, _, top, hxS _ (by omega), hx _ _ (by omega) (by omega),
    fun y hy h' => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hsurj y hy
  rcases Nat.lt_or_ge i (Y.card - 3) with h1 | h1
  · exact (hx _ _ h1 (by omega)).le
  · rcases (show i = Y.card - 3 ∨ Y.card - 2 ≤ i by omega) with h2 | h2
    · rw [h2]
    · exfalso
      rcases eq_or_lt_of_le h2 with h3 | h3
      · rw [← h3] at h'; exact lt_irrefl _ h'
      · exact absurd (hx _ _ h3 hi) (not_lt.2 h'.le)

lemma exists_bot2 {Y : Finset ℝ} (h : 2 ≤ Y.card) : ∃ s t, Bot2 Y s t := by
  obtain ⟨s, t, h⟩ := exists_top2 (Y := negS Y) (by rwa [card_negS])
  refine ⟨-t, -s, ?_⟩
  rw [bot2_negS]; simp only [neg_neg]
  exact h

lemma exists_bot3 {Y : Finset ℝ} (h : 3 ≤ Y.card) : ∃ s t w, Bot3 Y s t w := by
  obtain ⟨r, s, t, h⟩ := exists_top3 (Y := negS Y) (by rwa [card_negS])
  refine ⟨-t, -s, -r, ?_⟩
  have e : negS (negS Y) = Y := by
    unfold negS; rw [image_image]; conv_rhs => rw [← image_id (s := Y)]
    congr 1; funext x; simp
  rw [top3_negS, e] at h; exact h

lemma negS_negS (Y : Finset ℝ) : negS (negS Y) = Y := by
  unfold negS; rw [image_image]; conv_rhs => rw [← image_id (s := Y)]
  congr 1; funext x; simp

/-- Append a point to a cap. -/
lemma cap_snoc {g : ℕ → ℝ} {n : ℕ} {z : ℝ} (hg : Cap g n) (hn : 2 ≤ n)
    (hz : z - g (n - 1) < g (n - 1) - g (n - 2)) (hz' : g (n - 1) < z) :
    Cap (fun i => if i < n then g i else z) (n + 1) := by
  constructor
  · intro i hi
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · simp only [show i < n by omega, h, ite_true]; exact hg.1 i h
    · simp only [show i < n by omega, show ¬ i + 1 < n by omega, ite_true, ite_false]
      rw [show i = n - 1 by omega]; exact hz'
  · intro i hi
    rcases Nat.lt_or_ge (i + 2) n with h | h
    · simp only [show i < n by omega, show i + 1 < n by omega, h, ite_true]; exact hg.2 i h
    · simp only [show i < n by omega, show i + 1 < n by omega, show ¬ i + 2 < n by omega,
        ite_true, ite_false]
      rw [show i + 1 = n - 1 by omega, show i = n - 2 by omega]; exact hz

/-- Prepend a point to a cup. -/
lemma cup_cons {c : ℕ → ℝ} {m : ℕ} {q : ℝ} (hc : Cup c m) (_hm : 2 ≤ m)
    (hq : c 0 - q < c 1 - c 0) (hq' : q < c 0) :
    Cup (fun i => if i = 0 then q else c (i - 1)) (m + 1) := by
  constructor
  · intro i hi
    cases i with
    | zero => simpa using hq'
    | succ j =>
      simp only [show j + 1 ≠ 0 by omega, show j + 1 + 1 ≠ 0 by omega, ite_false]
      simpa using hc.1 j (by omega)
  · intro i hi
    cases i with
    | zero => simpa using hq
    | succ j =>
      simp only [show j + 1 ≠ 0 by omega, show j + 1 + 1 ≠ 0 by omega,
        show j + 1 + 2 ≠ 0 by omega, ite_false]
      have := hc.2 j (by omega)
      simpa [show j + 1 + 2 - 1 = j + 2 by omega] using this

/-- Extremal of type `(a+3, b+3)`. -/
def Ext (a b : ℕ) (Y : Finset ℝ) : Prop :=
  Y.card = Hr (a + 1) (b + 1) ∧ ¬ HasCup Y (a + 3) ∧ ¬ HasCap Y (b + 3)

lemma Ext_negS {a b : ℕ} {Y : Finset ℝ} (h : Ext a b Y) : Ext b a (negS Y) :=
  ⟨by rw [card_negS, h.1, Hr_symm], fun h' => h.2.2 (hasCup_negS.1 h'),
   fun h' => h.2.1 (hasCap_negS.1 h')⟩

lemma Hr_ge_three (a b : ℕ) : 3 ≤ Hr (a + 1) (b + 1) := by
  rw [Hr_closed]
  have h1 : a + 1 ≤ a + b + 2 := by omega
  have := Nat.choose_pos h1
  have h2 : 2 ≤ Nat.choose (a + b + 2) (a + 1) := by
    rcases Nat.lt_or_ge 1 (Nat.choose (a + b + 2) (a + 1)) with h | h
    · omega
    · exfalso
      have h3 : Nat.choose (a + b + 2) (a + 1) = 1 := by omega
      rw [Nat.choose_eq_one_iff] at h3; omega
  have := Nat.choose_pos (show a ≤ a + b by omega)
  omega

/-- The split of an extremal set of type `(a+4, b+4)` (RX-S, repackaged). -/
lemma ext_split {a b : ℕ} {Y : Finset ℝ} (h : Ext (a + 1) (b + 1) Y) :
    Ext a (b + 1) (Y \ cupEnds Y (a + 3)) ∧ Ext (a + 1) b (cupEnds Y (a + 3)) ∧
    (∀ x ∈ Y \ cupEnds Y (a + 3), ∀ y ∈ cupEnds Y (a + 3), x < y) ∧
    cupEnds (negS Y) (b + 3) = negS (Y \ cupEnds Y (a + 3)) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := theoremRXS a b Y h.1 h.2.1 h.2.2
  refine ⟨⟨r4, r5, r6⟩, ⟨r1, r2, r3⟩, r7, ?_⟩
  ext y
  rw [mem_negS, r8, mem_capStarts_iff (by omega), neg_neg]

/-! ### Spine facts -/

def SA (Y : Finset ℝ) (a : ℕ) : Prop := ∀ s t, Top2 Y s t →
  ∃ g, (∀ i, i < a + 2 → g i ∈ Y) ∧ Cup g (a + 2) ∧ g a = s ∧ g (a + 1) = t
def SB (Y : Finset ℝ) (a : ℕ) : Prop := ∀ s t, Bot2 Y s t →
  ∃ g, (∀ i, i < a + 2 → g i ∈ Y) ∧ Cup g (a + 2) ∧ g 0 = s ∧ g 1 = t
def SC (Y : Finset ℝ) (a : ℕ) : Prop := ∀ s t w, Bot3 Y s t w →
  ∃ g, (∀ i, i < a + 2 → g i ∈ Y) ∧ Cup g (a + 2) ∧ g 0 = s ∧ g 1 = w
def SA' (Y : Finset ℝ) (b : ℕ) : Prop := ∀ s t, Bot2 Y s t →
  ∃ g, (∀ i, i < b + 2 → g i ∈ Y) ∧ Cap g (b + 2) ∧ g 0 = s ∧ g 1 = t
def SB' (Y : Finset ℝ) (b : ℕ) : Prop := ∀ s t, Top2 Y s t →
  ∃ g, (∀ i, i < b + 2 → g i ∈ Y) ∧ Cap g (b + 2) ∧ g b = s ∧ g (b + 1) = t
def SC' (Y : Finset ℝ) (b : ℕ) : Prop := ∀ r s t, Top3 Y r s t →
  ∃ g, (∀ i, i < b + 2 → g i ∈ Y) ∧ Cap g (b + 2) ∧ g b = r ∧ g (b + 1) = t

lemma SA'_of_negS {Y : Finset ℝ} {b : ℕ} (h : SA (negS Y) b) : SA' Y b := by
  intro s t hst
  obtain ⟨g, hgS, hg, h0, h1⟩ := h _ _ (bot2_negS.1 hst)
  refine ⟨rev g (b + 2), rev_mem' hgS, cup_rev hg, ?_, ?_⟩
  · simp only [rev, show b + 2 - 1 - 0 = b + 1 by omega, h1, neg_neg]
  · simp only [rev, show b + 2 - 1 - 1 = b by omega, h0, neg_neg]

lemma SB'_of_negS {Y : Finset ℝ} {b : ℕ} (h : SB (negS Y) b) : SB' Y b := by
  intro s t hst
  obtain ⟨g, hgS, hg, h0, h1⟩ := h _ _ (top2_negS.1 hst)
  refine ⟨rev g (b + 2), rev_mem' hgS, cup_rev hg, ?_, ?_⟩
  · simp only [rev, show b + 2 - 1 - b = 1 by omega, h1, neg_neg]
  · simp only [rev, show b + 2 - 1 - (b + 1) = 0 by omega, h0, neg_neg]

lemma SC'_of_negS {Y : Finset ℝ} {b : ℕ} (h : SC (negS Y) b) : SC' Y b := by
  intro r s t hst
  obtain ⟨g, hgS, hg, h0, h1⟩ := h _ _ _ (top3_negS.1 hst)
  refine ⟨rev g (b + 2), rev_mem' hgS, cup_rev hg, ?_, ?_⟩
  · simp only [rev, show b + 2 - 1 - b = 1 by omega, h1, neg_neg]
  · simp only [rev, show b + 2 - 1 - (b + 1) = 0 by omega, h0, neg_neg]

/-- Two-point cups: the spine facts for `k = 3`. -/
lemma two_cup {Y : Finset ℝ} {s t : ℝ} (hs : s ∈ Y) (ht : t ∈ Y) (h : s < t) :
    ∃ g, (∀ i, i < 0 + 2 → g i ∈ Y) ∧ Cup g (0 + 2) ∧ g 0 = s ∧ g 1 = t := by
  refine ⟨fun i => if i = 0 then s else t, fun i hi => ?_, ⟨fun i hi => ?_, fun i hi => ?_⟩,
    by simp, by simp⟩
  · by_cases h0 : i = 0 <;> simp [h0, hs, ht]
  · rw [show i = 0 by omega]; simpa using h
  · omega

lemma SA_zero (Y : Finset ℝ) : SA Y 0 := fun _ _ h => two_cup h.1 h.2.1 h.2.2.1
lemma SB_zero (Y : Finset ℝ) : SB Y 0 := fun _ _ h => two_cup h.1 h.2.1 h.2.2.1
lemma SC_zero (Y : Finset ℝ) : SC Y 0 := fun _ _ _ h =>
  two_cup h.1.1 h.2.1 (h.1.2.2.1.trans h.2.2.1)

lemma top2_unique {Y : Finset ℝ} {s t s' t' : ℝ} (h : Top2 Y s t) (h' : Top2 Y s' t') :
    s = s' ∧ t = t' := by
  have e1 := (h.2.2.2 t' h'.2.1).1
  have e2 := (h'.2.2.2 t h.2.1).1
  have ht : t = t' := le_antisymm e2 e1
  subst ht
  exact ⟨le_antisymm ((h'.2.2.2 s h.1).2 h.2.2.1) ((h.2.2.2 s' h'.1).2 h'.2.2.1), rfl⟩

lemma bot2_unique {Y : Finset ℝ} {s t s' t' : ℝ} (h : Bot2 Y s t) (h' : Bot2 Y s' t') :
    s = s' ∧ t = t' := by
  have e1 := (h.2.2.2 s' h'.1).1
  have e2 := (h'.2.2.2 s h.1).1
  have hs : s = s' := le_antisymm e1 e2
  subst hs
  exact ⟨rfl, le_antisymm ((h.2.2.2 t' h'.2.1).2 h'.2.2.1) ((h'.2.2.2 t h.2.1).2 h.2.2.1)⟩

lemma enum_top2 {Y : Finset ℝ} {x : ℕ → ℝ} (hxS : ∀ i, i < Y.card → x i ∈ Y)
    (hx : ∀ i j, i < j → j < Y.card → x i < x j) (hsurj : ∀ y ∈ Y, ∃ i, i < Y.card ∧ x i = y)
    (h2 : 2 ≤ Y.card) : Top2 Y (x (Y.card - 2)) (x (Y.card - 1)) := by
  refine ⟨hxS _ (by omega), hxS _ (by omega), hx _ _ (by omega) (by omega), fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hsurj y hy
  refine ⟨?_, fun h' => ?_⟩
  · rcases Nat.lt_or_ge i (Y.card - 1) with h1 | h1
    · exact (hx _ _ h1 (by omega)).le
    · rw [show i = Y.card - 1 by omega]
  · rcases Nat.lt_or_ge i (Y.card - 2) with h1 | h1
    · exact (hx _ _ h1 (by omega)).le
    · rcases (show i = Y.card - 2 ∨ i = Y.card - 1 by omega) with h2 | h2
      · rw [h2]
      · rw [h2] at h'; exact absurd h' (lt_irrefl _)

lemma enum_bot2 {Y : Finset ℝ} {x : ℕ → ℝ} (hxS : ∀ i, i < Y.card → x i ∈ Y)
    (hx : ∀ i j, i < j → j < Y.card → x i < x j) (hsurj : ∀ y ∈ Y, ∃ i, i < Y.card ∧ x i = y)
    (h2 : 2 ≤ Y.card) : Bot2 Y (x 0) (x 1) := by
  refine ⟨hxS _ (by omega), hxS _ (by omega), hx _ _ (by omega) (by omega), fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hsurj y hy
  refine ⟨?_, fun h' => ?_⟩
  · rcases Nat.eq_zero_or_pos i with h1 | h1
    · rw [h1]
    · exact (hx _ _ h1 hi).le
  · rcases Nat.lt_or_ge 1 i with h1 | h1
    · exact (hx _ _ h1 hi).le
    · rcases (show i = 0 ∨ i = 1 by omega) with h2 | h2
      · rw [h2] at h'; exact absurd h' (lt_irrefl _)
      · rw [h2]

/-- In a set with no 3-cap, a triple whose first point is above the minimum is a strict cup. -/
lemma nocap_strict {Y : Finset ℝ} (h3 : ¬ HasCap Y 3) {m p q r : ℝ} (hm : m ∈ Y) (hq : q ∈ Y)
    (hr : r ∈ Y) (hmp : m < p) (_hpq : p < q) (hqr : q < r) : q - p < r - q := by
  by_contra hcon
  push Not at hcon
  have : q - m ≤ r - q := by
    by_contra h'
    push Not at h'
    apply h3
    refine ⟨fun i => if i = 0 then m else if i = 1 then q else r, fun i hi => ?_,
      ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [hm, hq, hr]
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp <;> linarith
    · rw [show i = 0 by omega]; simp; linarith
  linarith

lemma nocap_le {Y : Finset ℝ} (h3 : ¬ HasCap Y 3) {p q r : ℝ} (hp : p ∈ Y) (hq : q ∈ Y)
    (hr : r ∈ Y) (_hpq : p < q) (hqr : q < r) : q - p ≤ r - q := by
  by_contra h'
  push Not at h'
  apply h3
  refine ⟨fun i => if i = 0 then p else if i = 1 then q else r, fun i hi => ?_,
    ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [hp, hq, hr]
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp <;> linarith
  · rw [show i = 0 by omega]; simp; linarith

/-- Base: spine facts (a), (b) for type `(a+4, 3)`. -/
lemma base_SA_SB {a : ℕ} {Y : Finset ℝ} (h : Ext (a + 1) 0 Y) : SA Y (a + 1) ∧ SB Y (a + 1) := by
  have hc : Y.card = a + 4 := by rw [h.1, Hr_one_right]
  obtain ⟨x, hxS, hx, hsurj⟩ := enum Y
  have h3 : ¬ HasCap Y 3 := h.2.2
  constructor
  · intro s t hst
    obtain ⟨rfl, rfl⟩ := top2_unique hst (enum_top2 hxS hx hsurj (by omega))
    refine ⟨fun i => x (i + 1), fun i hi => hxS _ (by omega),
      ⟨fun i hi => hx _ _ (by omega) (by omega), fun i hi => ?_⟩, ?_, ?_⟩
    · exact nocap_strict h3 (hxS 0 (by omega)) (hxS _ (by omega)) (hxS _ (by omega))
        (hx _ _ (by omega) (by omega)) (hx _ _ (by omega) (by omega))
        (hx _ _ (by omega) (by omega))
    · simp only; congr 1; omega
    · simp only; congr 1; omega
  · intro s t hst
    obtain ⟨rfl, rfl⟩ := bot2_unique hst (enum_bot2 hxS hx hsurj (by omega))
    refine ⟨fun i => if i < 2 then x i else x (i + 1), fun i hi => ?_, ⟨fun i hi => ?_,
      fun i hi => ?_⟩, by simp, by simp⟩
    · by_cases h2 : i < 2
      · simp only [h2, ite_true]; exact hxS _ (by omega)
      · simp only [h2, ite_false]; exact hxS _ (by omega)
    · by_cases h2 : i + 1 < 2
      · simp only [h2, show i < 2 by omega, ite_true]; exact hx _ _ (by omega) (by omega)
      · by_cases h2' : i < 2
        · simp only [h2, h2', ite_true, ite_false]; exact hx _ _ (by omega) (by omega)
        · simp only [h2, h2', ite_false]; exact hx _ _ (by omega) (by omega)
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        simp only [show (0 : ℕ) < 2 by omega, show (0 + 1 : ℕ) < 2 by omega,
          show ¬ (0 + 2 : ℕ) < 2 by omega, ite_true, ite_false]
        have e1 := nocap_le h3 (hxS 0 (by omega)) (hxS 1 (by omega)) (hxS 2 (by omega))
          (hx 0 1 (by omega) (by omega)) (hx 1 2 (by omega) (by omega))
        have e2 := hx 2 3 (by omega) (by omega)
        linarith
      · simp only [show ¬ i + 1 < 2 by omega, show ¬ i + 2 < 2 by omega, ite_false]
        by_cases hi1 : i < 2
        · simp only [hi1, ite_true]
          exact nocap_strict h3 (hxS 0 (by omega)) (hxS _ (by omega)) (hxS _ (by omega))
            (hx _ _ (by omega) (by omega)) (hx _ _ (by omega) (by omega))
            (hx _ _ (by omega) (by omega))
        · simp only [hi1, ite_false]
          exact nocap_strict h3 (hxS 0 (by omega)) (hxS _ (by omega)) (hxS _ (by omega))
            (hx _ _ (by omega) (by omega)) (hx _ _ (by omega) (by omega))
            (hx _ _ (by omega) (by omega))

/-! ### Lemma D, the `B` half -/

/-- Points of a snoc'd sequence. -/
lemma snoc_mem {Y : Finset ℝ} {g : ℕ → ℝ} {n : ℕ} {z : ℝ} (hg : ∀ i, i < n → g i ∈ Y)
    (hz : z ∈ Y) : ∀ i, i < n + 1 → (fun i => if i < n then g i else z) i ∈ Y := by
  intro i hi
  by_cases h : i < n
  · simp only [h, ite_true]; exact hg i h
  · simp only [h, ite_false]; exact hz

lemma cons_mem {Y : Finset ℝ} {g : ℕ → ℝ} {n : ℕ} {q : ℝ} (hg : ∀ i, i < n → g i ∈ Y)
    (hq : q ∈ Y) : ∀ i, i < n + 1 → (fun i => if i = 0 then q else g (i - 1)) i ∈ Y := by
  intro i hi
  by_cases h : i = 0
  · simp only [h, ite_true]; exact hq
  · simp only [h, ite_false]; exact hg _ (by omega)

/-- Every difference inside `B` is at most every cross difference `q - p`. -/
def LDB (Y : Finset ℝ) (a : ℕ) : Prop :=
  ∀ p ∈ Y \ cupEnds Y (a + 3), ∀ q ∈ cupEnds Y (a + 3), ∀ y ∈ cupEnds Y (a + 3),
    ∀ y' ∈ cupEnds Y (a + 3), y' - y ≤ q - p

/-- Every difference inside `A` is at most every cross difference `q - p`. -/
def LDA (Y : Finset ℝ) (a : ℕ) : Prop :=
  ∀ p ∈ Y \ cupEnds Y (a + 3), ∀ q ∈ cupEnds Y (a + 3), ∀ x ∈ Y \ cupEnds Y (a + 3),
    ∀ x' ∈ Y \ cupEnds Y (a + 3), x' - x ≤ q - p

lemma LDB_of {a b : ℕ} {Y : Finset ℝ} (hY : Ext (a + 1) (b + 1) Y)
    (hSA : SA (Y \ cupEnds Y (a + 3)) a) (hSB' : SB' (Y \ cupEnds Y (a + 3)) (b + 1))
    (hSB : SB (cupEnds Y (a + 3)) (a + 1)) (hSA' : SA' (cupEnds Y (a + 3)) b)
    (hSC : 1 ≤ b → SC (cupEnds Y (a + 3)) (a + 1)) : LDB Y a := by
  obtain ⟨hA, hB, hAB, -⟩ := ext_split hY
  set A := Y \ cupEnds Y (a + 3) with hAdef
  set B := cupEnds Y (a + 3) with hBdef
  have hAY : A ⊆ Y := sdiff_subset
  have hBY : B ⊆ Y := cupEnds_subset _ _
  have hAc : 3 ≤ A.card := by rw [hA.1]; exact Hr_ge_three _ _
  have hBc : 3 ≤ B.card := by rw [hB.1]; exact Hr_ge_three _ _
  have hk : ¬ HasCup Y (a + 4) := hY.2.1
  have hl : ¬ HasCap Y (b + 4) := hY.2.2
  obtain ⟨r, s, t, hT3⟩ := exists_top3 hAc
  obtain ⟨b1, b2, b3, hB3⟩ := exists_bot3 hBc
  obtain ⟨_s0, bm, hTB⟩ := exists_top2 (show 2 ≤ B.card by omega)
  have hT2 := hT3.1
  have hB2 := hB3.1
  have ht : t ∈ A := hT2.2.1
  have hs : s ∈ A := hT2.1
  have hr : r ∈ A := hT3.2.1
  have hb1 : b1 ∈ B := hB2.1
  have hb2 : b2 ∈ B := hB2.2.1
  have hb3 : b3 ∈ B := hB3.2.1
  have hbm : bm ∈ B := hTB.2.1
  have htb1 : t < b1 := hAB t ht b1 hb1
  have hst : s < t := hT2.2.2.1
  have hrs : r < s := hT3.2.2.1
  have hb12 : b1 < b2 := hB2.2.2.1
  have hb23 : b2 < b3 := hB3.2.2.1
  have key : bm - b1 ≤ b1 - t := by
    by_contra H
    push Not at H
    -- Step 1: d ≤ γ
    have s1 : b1 - t ≤ t - s := by
      by_contra h1
      push Not at h1
      obtain ⟨g, hgS, hg, hga, hgb⟩ := hSA s t hT2
      have c1 := cup_snoc (z := b1) hg (by omega)
        (by rw [show a + 2 - 1 = a + 1 by omega, show a + 2 - 2 = a by omega, hga, hgb]; linarith)
      have c2 := cup_snoc (z := bm) c1 (by omega) (by
        simp only [show a + 2 + 1 - 1 = a + 2 by omega, show a + 2 + 1 - 2 = a + 1 by omega,
          show ¬ a + 2 < a + 2 by omega, show a + 1 < a + 2 by omega, ite_true, ite_false, hgb]
        linarith)
      exact hk ⟨_, snoc_mem (snoc_mem (fun i hi => hAY (hgS i hi)) (hBY hb1)) (hBY hbm), c2⟩
    -- Step 2: d ≥ γ
    have s2 : t - s ≤ b1 - t := by
      by_contra h2
      push Not at h2
      obtain ⟨g, hgS, hg, hga, hgb⟩ := hSB' s t hT2
      have c1 := cap_snoc (z := b1) hg (by omega)
        (by rw [show b + 1 + 2 - 1 = b + 2 by omega, show b + 1 + 2 - 2 = b + 1 by omega, hga,
          hgb]; linarith)
        (by rw [show b + 1 + 2 - 1 = b + 2 by omega, hgb]; exact htb1)
      exact hl ⟨_, snoc_mem (fun i hi => hAY (hgS i hi)) (hBY hb1), c1⟩
    -- Step 3: β ≤ d
    have s3 : b2 - b1 ≤ b1 - t := by
      by_contra h3
      push Not at h3
      obtain ⟨c, hcS, hc, hc0, hc1⟩ := hSB b1 b2 hB2
      have c1 := cup_cons (q := t) hc (by omega) (by rw [hc0, hc1]; linarith)
        (by rw [hc0]; exact htb1)
      exact hk ⟨_, cons_mem (fun i hi => hBY (hcS i hi)) (hAY ht), c1⟩
    -- Step 4: β ≥ d
    have s4 : b1 - t ≤ b2 - b1 := by
      by_contra h4
      push Not at h4
      obtain ⟨c, hcS, hc, hc0, hc1⟩ := hSA' b1 b2 hB2
      have c1 := cap_cons (q := t) hc (by omega) (by rw [hc0, hc1]; linarith)
      have c2 := cap_cons (q := r) c1 (by omega) (by simp only; simp [hc0]; linarith)
      exact hl ⟨_, cons_mem (cons_mem (fun i hi => hBY (hcS i hi)) (hAY ht)) (hAY hr), c2⟩
    -- Step 5
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · subst hb0
      have h3B : ¬ HasCap B 3 := hB.2.2
      have hBc4 : 4 ≤ B.card := by rw [hB.1, Hr_one_right]; omega
      have hbm3 : b3 < bm := by
        by_contra h'
        push Not at h'
        have hsub : B ⊆ {b1, b2, b3} := by
          intro y hy
          have hy1 := hB2.2.2.2 y hy
          have hy3 := hB3.2.2.2 y hy
          have hym := (hTB.2.2.2 y hy).1
          simp only [mem_insert, mem_singleton]
          by_contra hne
          push Not at hne
          have e1 : b1 < y := lt_of_le_of_ne hy1.1 (Ne.symm hne.1)
          have e2 : b2 < y := lt_of_le_of_ne (hy1.2 e1) (Ne.symm hne.2.1)
          have e3 : b3 < y := lt_of_le_of_ne (hy3 e2) (Ne.symm hne.2.2)
          linarith
        have := card_le_card hsub
        have := card_le_three (a := b1) (b := b2) (c := b3)
        omega
      have f1 := nocap_le h3B hb1 hb2 hb3 hb12 hb23
      have f2 := nocap_le h3B hb1 hb3 hbm (hb12.trans hb23) hbm3
      obtain ⟨g, hgS, hg, hga, hgb⟩ := hSA s t hT2
      have c1 := cup_snoc (z := b2) hg (by omega)
        (by rw [show a + 2 - 1 = a + 1 by omega, show a + 2 - 2 = a by omega, hga, hgb]; linarith)
      have c2 := cup_snoc (z := bm) c1 (by omega) (by
        simp only [show a + 2 + 1 - 1 = a + 2 by omega, show a + 2 + 1 - 2 = a + 1 by omega,
          show ¬ a + 2 < a + 2 by omega, show a + 1 < a + 2 by omega, ite_true, ite_false, hgb]
        linarith)
      exact hk ⟨_, snoc_mem (snoc_mem (fun i hi => hAY (hgS i hi)) (hBY hb2)) (hBY hbm), c2⟩
    · obtain ⟨c, hcS, hc, hc0, hc1⟩ := hSC hb0 b1 b2 b3 hB3
      have c1 := cup_cons (q := t) hc (by omega) (by rw [hc0, hc1]; linarith)
        (by rw [hc0]; exact htb1)
      exact hk ⟨_, cons_mem (fun i hi => hBY (hcS i hi)) (hAY ht), c1⟩
  intro p hp q hq y hy y' hy'
  have e1 := (hB2.2.2.2 q hq).1
  have e2 := (hT2.2.2.2 p hp).1
  have e3 := (hB2.2.2.2 y hy).1
  have e4 := (hTB.2.2.2 y' hy').1
  linarith

/-! ### Lemma D, the `A` half (by reflection) -/

lemma negS_sdiff_split {a b : ℕ} {Y : Finset ℝ} (hY : Ext (a + 1) (b + 1) Y) {z : ℝ} :
    z ∈ negS Y \ cupEnds (negS Y) (b + 3) ↔ -z ∈ cupEnds Y (a + 3) := by
  rw [(ext_split hY).2.2.2, mem_sdiff, mem_negS, mem_negS, mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩; by_contra h; exact h2 ⟨h1, h⟩
  · intro h; exact ⟨cupEnds_subset _ _ h, fun h' => h'.2 h⟩

lemma LDA_of_negS {a b : ℕ} {Y : Finset ℝ} (hY : Ext (a + 1) (b + 1) Y)
    (h : LDB (negS Y) b) : LDA Y a := by
  intro p hp q hq x hx x' hx'
  have hsplit := (ext_split hY).2.2.2
  have mB : ∀ z, z ∈ cupEnds (negS Y) (b + 3) ↔ -z ∈ Y \ cupEnds Y (a + 3) := by
    intro z; rw [hsplit, mem_negS]
  have := h (-q) ((negS_sdiff_split hY).2 (by simpa using hq)) (-p) ((mB _).2 (by simpa using hp))
    (-x') ((mB _).2 (by simpa using hx')) (-x) ((mB _).2 (by simpa using hx))
  linarith

/-! ### Transfer of end pairs to the blocks -/

lemma top2_to_B {Y A B : Finset ℝ} (hBY : B ⊆ Y) (hcov : ∀ y ∈ Y, y ∈ A ∨ y ∈ B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y) (hB2 : 2 ≤ B.card) {s t : ℝ} (h : Top2 Y s t) :
    Top2 B s t := by
  obtain ⟨u, v, huv⟩ := exists_top2 hB2
  have hv : v ∈ Y := hBY huv.2.1
  have hu : u ∈ Y := hBY huv.1
  have htB : t ∈ B := by
    rcases hcov t h.2.1 with h' | h'
    · exact absurd (h.2.2.2 v hv).1 (not_le.2 (hAB t h' v huv.2.1))
    · exact h'
  have hsB : s ∈ B := by
    rcases hcov s h.1 with h' | h'
    · exfalso
      have e1 := hAB s h' u huv.1
      have e2 := (h.2.2.2 u hu).1
      rcases eq_or_lt_of_le e2 with e | e
      · have e3 := (h.2.2.2 v hv).1
        have := huv.2.2.1
        linarith
      · have := (h.2.2.2 u hu).2 e; linarith
    · exact h'
  exact ⟨hsB, htB, h.2.2.1, fun y hy => h.2.2.2 y (hBY hy)⟩

lemma bot2_to_A {Y A B : Finset ℝ} (hAY : A ⊆ Y) (hcov : ∀ y ∈ Y, y ∈ A ∨ y ∈ B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y) (hA2 : 2 ≤ A.card) {s t : ℝ} (h : Bot2 Y s t) :
    Bot2 A s t := by
  obtain ⟨u, v, huv⟩ := exists_bot2 hA2
  have hu : u ∈ Y := hAY huv.1
  have hv : v ∈ Y := hAY huv.2.1
  have hsA : s ∈ A := by
    rcases hcov s h.1 with h' | h'
    · exact h'
    · exact absurd (h.2.2.2 u hu).1 (not_le.2 (hAB u huv.1 s h'))
  have htA : t ∈ A := by
    rcases hcov t h.2.1 with h' | h'
    · exact h'
    · exfalso
      have e1 := hAB v huv.2.1 t h'
      have e2 := (h.2.2.2 v hv).1
      rcases eq_or_lt_of_le e2 with e | e
      · have := huv.2.2.1; have := (h.2.2.2 u hu).1; linarith
      · have := (h.2.2.2 v hv).2 e; linarith
  exact ⟨hsA, htA, h.2.2.1, fun y hy => h.2.2.2 y (hAY hy)⟩

lemma bot3_to_A {Y A B : Finset ℝ} (hAY : A ⊆ Y) (hcov : ∀ y ∈ Y, y ∈ A ∨ y ∈ B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y) (hA3 : 3 ≤ A.card) {s t w : ℝ} (h : Bot3 Y s t w) :
    Bot3 A s t w := by
  have h2 := bot2_to_A hAY hcov hAB (by omega) h.1
  obtain ⟨u, v, z, huvz⟩ := exists_bot3 hA3
  obtain ⟨rfl, rfl⟩ := bot2_unique h2 huvz.1
  have hwA : w ∈ A := by
    rcases hcov w h.2.1 with h' | h'
    · exact h'
    · exfalso
      have e1 := hAB z huvz.2.1 w h'
      have e2 := h.2.2.2 z (hAY huvz.2.1) huvz.2.2.1
      linarith
  exact ⟨h2, hwA, h.2.2.1, fun y hy => h.2.2.2 y (hAY hy)⟩

/-- With at least four points, the third point is below the maximum. -/
lemma bot3_lt_max {Y : Finset ℝ} (h4 : 4 ≤ Y.card) {s t w : ℝ} (h : Bot3 Y s t w) :
    ∃ m ∈ Y, w < m := by
  by_contra hcon
  push Not at hcon
  have hsub : Y ⊆ {s, t, w} := by
    intro y hy
    have hy1 := h.1.2.2.2 y hy
    have hy3 := h.2.2.2 y hy
    have hym := hcon y hy
    simp only [mem_insert, mem_singleton]
    by_contra hne
    push Not at hne
    have e1 : s < y := lt_of_le_of_ne hy1.1 (Ne.symm hne.1)
    have e2 : t < y := lt_of_le_of_ne (hy1.2 e1) (Ne.symm hne.2.1)
    have e3 : w < y := lt_of_le_of_ne (hy3 e2) (Ne.symm hne.2.2)
    linarith
  have := card_le_card hsub
  have := card_le_three (a := s) (b := t) (c := w)
  omega

lemma bot2_lt_max {Y : Finset ℝ} (h3 : 3 ≤ Y.card) {s t : ℝ} (h : Bot2 Y s t) :
    ∃ m ∈ Y, t < m := by
  obtain ⟨u, v, w, h'⟩ := exists_bot3 h3
  obtain ⟨rfl, rfl⟩ := bot2_unique h h'.1
  exact ⟨w, h'.2.1, h'.2.2.1⟩

/-! ### Spine facts (b), (c) from Lemma D -/

/-- Extending a cup of `A` that starts at `min A` by `min B`, using Lemma D's `A` half. -/
lemma extend_by_B {a b : ℕ} {Y : Finset ℝ} (hY : Ext (a + 1) (b + 1) Y) (hLDA : LDA Y a)
    {g : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) (hgS : ∀ i, i < n → g i ∈ Y \ cupEnds Y (a + 3))
    (hg : Cup g n)
    (hstrict : ∃ m ∈ Y \ cupEnds Y (a + 3), g (n - 1) < m ∨ g 0 < g (n - 2)) :
    ∃ g', (∀ i, i < n + 1 → g' i ∈ Y) ∧ Cup g' (n + 1) ∧ g' 0 = g 0 ∧ g' 1 = g 1 := by
  obtain ⟨hA, hB, hAB, -⟩ := ext_split hY
  have hBc : 2 ≤ (cupEnds Y (a + 3)).card := by rw [hB.1]; have := Hr_ge_three (a + 1) b; omega
  obtain ⟨b1, b2, hb⟩ := exists_bot2 hBc
  have hAc : 2 ≤ (Y \ cupEnds Y (a + 3)).card := by rw [hA.1]; have := Hr_ge_three a (b + 1); omega
  obtain ⟨_u, mA, hmA⟩ := exists_top2 hAc
  have hlast := hgS (n - 1) (by omega)
  have hpen := hgS (n - 2) (by omega)
  have hle1 : g (n - 1) ≤ mA := (hmA.2.2.2 _ hlast).1
  have hle0 : g 0 ≤ g (n - 2) := inc_le hg.1 (by omega) (by omega)
  have hpn : g (n - 2) < g (n - 1) := by
    have := hg.1 (n - 2) (by omega); rwa [show n - 2 + 1 = n - 1 by omega] at this
  -- Lemma D: diam A ≤ b1 - max A
  have hD := hLDA mA hmA.2.1 b1 hb.1 (g 0) (hgS 0 (by omega)) mA hmA.2.1
  have hstr : g (n - 1) - g (n - 2) < mA - g 0 := by
    obtain ⟨m, hm, hm'⟩ := hstrict
    rcases hm' with hm' | hm'
    · have := (hmA.2.2.2 m hm).1; linarith
    · linarith
  have hz : g (n - 1) - g (n - 2) < b1 - g (n - 1) := by linarith
  refine ⟨_, snoc_mem (fun i hi => (mem_sdiff.1 (hgS i hi)).1) (cupEnds_subset _ _ hb.1),
    cup_snoc hg hn hz, ?_, ?_⟩
  · simp only [show 0 < n by omega, ite_true]
  · simp only [show 1 < n by omega, ite_true]

/-! ### The simultaneous induction -/

/-- Unprimed spine facts (a), (b), (c) of a type-`(a+3, b+3)` set. -/
def U (a b : ℕ) (Y : Finset ℝ) : Prop := SA Y a ∧ SB Y a ∧ (1 ≤ b → SC Y a)

/-- Primed spine facts. -/
def P (a b : ℕ) (Y : Finset ℝ) : Prop := SA' Y b ∧ SB' Y b ∧ (1 ≤ a → SC' Y b)

lemma P_of_negS {a b : ℕ} {Y : Finset ℝ} (h : U b a (negS Y)) : P a b Y :=
  ⟨SA'_of_negS h.1, SB'_of_negS h.2.1, fun ha => SC'_of_negS (h.2.2 ha)⟩

lemma U_step {a b : ℕ} {Y : Finset ℝ} (hY : Ext (a + 1) (b + 1) Y) (hLDA : LDA Y a)
    (hUA : U a (b + 1) (Y \ cupEnds Y (a + 3))) (hUB : U (a + 1) b (cupEnds Y (a + 3))) :
    U (a + 1) (b + 1) Y := by
  obtain ⟨hA, hB, hAB, -⟩ := ext_split hY
  have hAY : Y \ cupEnds Y (a + 3) ⊆ Y := sdiff_subset
  have hBY : cupEnds Y (a + 3) ⊆ Y := cupEnds_subset _ _
  have hcov : ∀ y ∈ Y, y ∈ Y \ cupEnds Y (a + 3) ∨ y ∈ cupEnds Y (a + 3) := by
    intro y hy; by_cases h : y ∈ cupEnds Y (a + 3)
    · exact Or.inr h
    · exact Or.inl (mem_sdiff.2 ⟨hy, h⟩)
  have hAc : 3 ≤ (Y \ cupEnds Y (a + 3)).card := by rw [hA.1]; exact Hr_ge_three _ _
  have hBc : 3 ≤ (cupEnds Y (a + 3)).card := by rw [hB.1]; exact Hr_ge_three _ _
  refine ⟨fun s t h => ?_, fun s t h => ?_, fun _ s t w h => ?_⟩
  · obtain ⟨g, hgS, hg, h1, h2⟩ := hUB.1 s t (top2_to_B hBY hcov hAB (by omega) h)
    exact ⟨g, fun i hi => hBY (hgS i hi), hg, h1, h2⟩
  · have hA2 := bot2_to_A hAY hcov hAB (by omega) h
    obtain ⟨g, hgS, hg, h0, h1⟩ := hUA.2.1 s t hA2
    obtain ⟨g', hg'S, hg', e0, e1⟩ := extend_by_B hY hLDA (n := a + 2) (by omega) hgS hg (by
      rcases Nat.eq_zero_or_pos a with ha | ha
      · obtain ⟨m, hm, hm'⟩ := bot2_lt_max hAc hA2
        refine ⟨m, hm, Or.inl ?_⟩
        rw [show a + 2 - 1 = 1 by omega, h1]; exact hm'
      · obtain ⟨m, hm, -⟩ := bot2_lt_max hAc hA2
        refine ⟨m, hm, Or.inr ?_⟩
        have := hg.1 0 (by omega)
        have := inc_le hg.1 (show 1 ≤ a + 2 - 2 by omega) (by omega)
        linarith)
    exact ⟨g', hg'S, hg', e0.trans h0, e1.trans h1⟩
  · have hA3 := bot3_to_A hAY hcov hAB hAc h
    obtain ⟨g, hgS, hg, h0, h1⟩ := hUA.2.2 (by omega) s t w hA3
    have hA4 : 4 ≤ (Y \ cupEnds Y (a + 3)).card := by
      rw [hA.1]
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha; rw [Hr_one_left]; omega
      · have h3 := Hr_ge_three a (b + 1)
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [Hr_succ_succ, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        have := Hr_ge_three a' (b + 1)
        have : 1 ≤ Hr (a' + 1 + 1) (b + 1) := by have := Hr_ge_three (a' + 1) b; omega
        omega
    obtain ⟨g', hg'S, hg', e0, e1⟩ := extend_by_B hY hLDA (n := a + 2) (by omega) hgS hg (by
      rcases Nat.eq_zero_or_pos a with ha | ha
      · obtain ⟨m, hm, hm'⟩ := bot3_lt_max hA4 hA3
        refine ⟨m, hm, Or.inl ?_⟩
        rw [show a + 2 - 1 = 1 by omega, h1]; exact hm'
      · obtain ⟨m, hm, -⟩ := bot3_lt_max hA4 hA3
        refine ⟨m, hm, Or.inr ?_⟩
        have := hg.1 0 (by omega)
        have := inc_le hg.1 (show 1 ≤ a + 2 - 2 by omega) (by omega)
        linarith)
    exact ⟨g', hg'S, hg', e0.trans h0, e1.trans h1⟩

/-- The simultaneous induction on `a + b`: spine facts for every extremal set. -/
theorem spine : ∀ n a b, a + b = n → ∀ Y, Ext a b Y → U a b Y ∧ P a b Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- Lemma D, `B` half, at level `n`
    have stepB : ∀ a b, a + b + 2 = n → ∀ Y, Ext (a + 1) (b + 1) Y → LDB Y a := by
      intro a b hab Y hY
      obtain ⟨hA, hB, -, -⟩ := ext_split hY
      obtain ⟨hUA, hPA⟩ := ih (a + (b + 1)) (by omega) a (b + 1) rfl _ hA
      obtain ⟨hUB, hPB⟩ := ih (a + 1 + b) (by omega) (a + 1) b rfl _ hB
      exact LDB_of hY hUA.1 hPA.2.1 hUB.2.1 hPB.1 hUB.2.2
    have stepA : ∀ a b, a + b + 2 = n → ∀ Y, Ext (a + 1) (b + 1) Y → LDA Y a := by
      intro a b hab Y hY
      exact LDA_of_negS hY (stepB b a (by omega) _ (Ext_negS hY))
    have stepU : ∀ a b, a + b = n → ∀ Y, Ext a b Y → U a b Y := by
      intro a b hab Y hY
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha; exact ⟨SA_zero Y, SB_zero Y, fun _ => SC_zero Y⟩
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rcases Nat.eq_zero_or_pos b with hb | hb
        · subst hb
          obtain ⟨h1, h2⟩ := base_SA_SB hY
          exact ⟨h1, h2, fun h => absurd h (by omega)⟩
        · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          obtain ⟨hA, hB, -, -⟩ := ext_split hY
          exact U_step hY (stepA a' b' (by omega) Y hY)
            (ih (a' + (b' + 1)) (by omega) a' (b' + 1) rfl _ hA).1
            (ih (a' + 1 + b') (by omega) (a' + 1) b' rfl _ hB).1
    intro a b hab Y hY
    exact ⟨stepU a b hab Y hY, P_of_negS (stepU b a (by omega) _ (Ext_negS hY))⟩

/-- **Lemma D.** In a `(k,l)`-extremal set with `k, l ≥ 4`, split `A | B` by RX-S, every
difference inside `A` and every difference inside `B` is at most every cross difference. In
particular `min B - max A ≥ max(diam A, diam B)`. -/
theorem lemmaD (a b : ℕ) (Y : Finset ℝ) (hY : Ext (a + 1) (b + 1) Y) : LDB Y a ∧ LDA Y a := by
  have hLDB : ∀ (Z : Finset ℝ) (a b : ℕ), Ext (a + 1) (b + 1) Z → LDB Z a := by
    intro Z a b hZ
    obtain ⟨hA, hB, -, -⟩ := ext_split hZ
    have h1 := spine _ a (b + 1) rfl _ hA
    have h2 := spine _ (a + 1) b rfl _ hB
    exact LDB_of hZ h1.1.1 h1.2.2.1 h2.1.2.1 h2.2.1 h2.1.2.2
  exact ⟨hLDB Y a b hY, LDA_of_negS hY (hLDB _ b a (Ext_negS hY))⟩

end GoldbachObservations.RX
