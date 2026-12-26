import Mathlib

/-!
# Slide graph: the full connectivity criterion (seats O7, P5, Theorem D)

Fix a finite set `S` of numbers (the primes) and a window `[2A, 2A + 2L)`. A *cell* is a pair
`x < y` in `S` with `x + y` in the window; two cells are adjacent when they share a number.
`Harder.slide_cut` proved that a cut disconnects the window. Here is the converse: if two cells
are not connected, there is a cut `r` that puts them on opposite sides. Only the order of `S`
is used, never primality.
-/

namespace GoldbachObservations.Slide

variable (S : Finset ℕ) (A L : ℕ)

/-- A cell of the window. -/
def Cell (c : ℕ × ℕ) : Prop :=
  c.1 ∈ S ∧ c.2 ∈ S ∧ c.1 < c.2 ∧ 2 * A ≤ c.1 + c.2 ∧ c.1 + c.2 < 2 * A + 2 * L

/-- Adjacent cells share a number. -/
def Adj (c d : ℕ × ℕ) : Prop :=
  Cell S A L c ∧ Cell S A L d ∧ (c.1 = d.1 ∨ c.1 = d.2 ∨ c.2 = d.1 ∨ c.2 = d.2)

/-- Connected in the slide graph. -/
def Conn : ℕ × ℕ → ℕ × ℕ → Prop := Relation.ReflTransGen (Adj S A L)

variable {S A L}

theorem adj_symm {c d : ℕ × ℕ} (h : Adj S A L c d) : Adj S A L d c := by
  obtain ⟨hc, hd, h⟩ := h
  refine ⟨hd, hc, ?_⟩
  omega

theorem conn_symm {c d : ℕ × ℕ} (h : Conn S A L c d) : Conn S A L d c := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm hbc) ih

theorem conn_of_adj {c d : ℕ × ℕ} (h : Adj S A L c d) : Conn S A L c d :=
  Relation.ReflTransGen.single h

/-- **Crossing lemma.** Crossing cells (`c.1 < d.1`, `c.2 < d.2`) are connected. -/
theorem crossing_conn {c d : ℕ × ℕ} (hc : Cell S A L c) (hd : Cell S A L d) (h1 : c.1 < d.1)
    (h2 : c.2 < d.2) : Conn S A L c d := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hc
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hd
  rcases lt_trichotomy d.1 c.2 with h | h | h
  · -- the cell (d.1, c.2) joins them
    have he : Cell S A L (d.1, c.2) := ⟨hd1, hc2, h, by simp; omega, by simp; omega⟩
    exact Relation.ReflTransGen.tail
      (conn_of_adj ⟨⟨hc1, hc2, hc3, hc4, hc5⟩, he, Or.inr (Or.inr (Or.inr rfl))⟩)
      ⟨he, ⟨hd1, hd2, hd3, hd4, hd5⟩, Or.inl rfl⟩
  · exact conn_of_adj ⟨⟨hc1, hc2, hc3, hc4, hc5⟩, ⟨hd1, hd2, hd3, hd4, hd5⟩, by omega⟩
  · -- the cell (c.2, d.1) joins them
    have he : Cell S A L (c.2, d.1) := ⟨hc2, hd1, h, by simp; omega, by simp; omega⟩
    exact Relation.ReflTransGen.tail
      (conn_of_adj ⟨⟨hc1, hc2, hc3, hc4, hc5⟩, he, Or.inr (Or.inr (Or.inl rfl))⟩)
      ⟨he, ⟨hd1, hd2, hd3, hd4, hd5⟩, Or.inr (Or.inr (Or.inl rfl))⟩

/-- **Nesting.** Two cells that are not connected are strictly nested. -/
theorem nested_of_not_conn {c d : ℕ × ℕ} (hc : Cell S A L c) (hd : Cell S A L d)
    (hn : ¬ Conn S A L c d) :
    (c.1 < d.1 ∧ d.2 < c.2) ∨ (d.1 < c.1 ∧ c.2 < d.2) := by
  have hshare : ¬ (c.1 = d.1 ∨ c.1 = d.2 ∨ c.2 = d.1 ∨ c.2 = d.2) :=
    fun h => hn (conn_of_adj ⟨hc, hd, h⟩)
  rcases lt_trichotomy c.1 d.1 with h | h | h
  · rcases lt_trichotomy c.2 d.2 with h' | h' | h'
    · exact absurd (crossing_conn hc hd h h') hn
    · exact absurd (Or.inr (Or.inr (Or.inr h'))) hshare
    · exact Or.inl ⟨h, h'⟩
  · exact absurd (Or.inl h) hshare
  · rcases lt_trichotomy c.2 d.2 with h' | h' | h'
    · exact Or.inr ⟨h, h'⟩
    · exact absurd (Or.inr (Or.inr (Or.inr h'))) hshare
    · exact absurd (conn_symm (crossing_conn hd hc h h')) hn

/-- Along a path that never reaches the inner cell `c1`, "strictly contains `c1`" is preserved. -/
theorem contains_of_conn {c0 c1 c : ℕ × ℕ} (h1 : Cell S A L c1) (hcont : c0.1 < c1.1 ∧ c1.2 < c0.2)
    (hn : ¬ Conn S A L c0 c1) (hc : Conn S A L c0 c) : c.1 < c1.1 ∧ c1.2 < c.2 := by
  induction hc with
  | refl => exact hcont
  | @tail b c hb hbc ih =>
    have hn' : ¬ Conn S A L c c1 := fun h => hn (Relation.ReflTransGen.trans hb
      (Relation.ReflTransGen.head hbc h))
    obtain ⟨hbb, hcc, hsh⟩ := hbc
    rcases nested_of_not_conn hcc h1 hn' with h | h
    · exact h
    · exfalso
      have := hcc.2.2.1
      have := hbb.2.2.1
      omega

/-- **Theorem D, "only if" direction.** If an outer cell `c0` (strictly containing `c1`) is not
connected to `c1`, there is a cut: `r ∈ S` with `c0.1 ≤ r < c1.1`, `v` the least element of `S`
with `v ≥ 2A - r`, `r⁺` the least element of `S` above `r`, such that `r < v`, `c1.2 < v` and
`r⁺ + v ≥ 2A + 2L`. With `Harder.slide_cut` this gives the full criterion: the window is
disconnected iff such a cut exists. -/
theorem cut_of_not_conn {c0 c1 : ℕ × ℕ} (h0 : Cell S A L c0) (h1 : Cell S A L c1)
    (hcont : c0.1 < c1.1 ∧ c1.2 < c0.2) (hn : ¬ Conn S A L c0 c1) :
    ∃ r v rp, r ∈ S ∧ v ∈ S ∧ rp ∈ S ∧ c0.1 ≤ r ∧ r < c1.1 ∧ c1.2 < v ∧ r < v ∧
      2 * A ≤ r + v ∧ (∀ z ∈ S, 2 * A ≤ z + r → v ≤ z) ∧ r < rp ∧
      (∀ z ∈ S, r < z → rp ≤ z) ∧ 2 * A + 2 * L ≤ rp + v := by
  classical
  set C := (S ×ˢ S).filter (fun c => Cell S A L c ∧ Conn S A L c0 c) with hCdef
  have memC : ∀ {c}, c ∈ C ↔ Cell S A L c ∧ Conn S A L c0 c := by
    intro c
    simp only [hCdef, Finset.mem_filter, Finset.mem_product]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩
  have hc0C : c0 ∈ C := memC.mpr ⟨h0, Relation.ReflTransGen.refl⟩
  -- adjacency keeps us in C
  have stay : ∀ {c d}, c ∈ C → Cell S A L d →
      (c.1 = d.1 ∨ c.1 = d.2 ∨ c.2 = d.1 ∨ c.2 = d.2) → d ∈ C := by
    intro c d hc hd hsh
    have hc' := memC.mp hc
    exact memC.mpr ⟨hd, Relation.ReflTransGen.tail hc'.2 ⟨hc'.1, hd, hsh⟩⟩
  have contC : ∀ {c}, c ∈ C → c.1 < c1.1 ∧ c1.2 < c.2 := fun hc =>
    contains_of_conn h1 hcont hn (memC.mp hc).2
  have hRne : (C.image Prod.fst).Nonempty := ⟨c0.1, Finset.mem_image_of_mem _ hc0C⟩
  set r := (C.image Prod.fst).max' hRne with hrdef
  have hle : ∀ {c}, c ∈ C → c.1 ≤ r := fun hc =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hc)
  obtain ⟨cs, hcsC, hcs1⟩ := Finset.mem_image.mp (Finset.max'_mem _ hRne)
  rw [← hrdef] at hcs1
  have hcs := (memC.mp hcsC).1
  have hcsc := contC hcsC
  obtain ⟨hcsS1, hcsS2, hcs3, hcs4, hcs5⟩ := hcs
  have hrS : r ∈ S := hcs1 ▸ hcsS1
  have hrc1 : r < c1.1 := hcs1 ▸ hcsc.1
  have hc0r : c0.1 ≤ r := hle hc0C
  obtain ⟨h11, h12, h13, h14, h15⟩ := h1
  -- v
  have hVne : (S.filter (fun z => 2 * A ≤ z + r)).Nonempty :=
    ⟨cs.2, Finset.mem_filter.mpr ⟨hcsS2, by omega⟩⟩
  set v := (S.filter (fun z => 2 * A ≤ z + r)).min' hVne with hvdef
  have hvmem := Finset.mem_filter.mp (Finset.min'_mem _ hVne)
  rw [← hvdef] at hvmem
  have hvmin : ∀ z ∈ S, 2 * A ≤ z + r → v ≤ z := fun z hz h =>
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hz, h⟩)
  have hvcs : v ≤ cs.2 := hvmin _ hcsS2 (by omega)
  -- r < v
  have hrv : r < v := by
    by_contra hcon
    rcases lt_or_eq_of_le (not_lt.mp hcon) with hlt | heq
    · -- the cell (v, r) is in C but does not contain c1
      have hd : Cell S A L (v, r) := ⟨hvmem.1, hrS, hlt, by simp; omega, by simp; omega⟩
      have hdC := stay hcsC hd (by simp; omega)
      have := contC hdC
      simp at this
      omega
    · -- the cell (r, c1.1) joins C to c1
      have hd : Cell S A L (r, c1.1) := ⟨hrS, h11, hrc1, by simp; omega, by simp; omega⟩
      have hdC := stay hcsC hd (by simp; omega)
      exact hn (Relation.ReflTransGen.tail (memC.mp hdC).2
        ⟨hd, ⟨h11, h12, h13, h14, h15⟩, Or.inr (Or.inr (Or.inl rfl))⟩)
  -- the cell (r, v) is in C
  have hrvcell : Cell S A L (r, v) := ⟨hrS, hvmem.1, hrv, by simp; omega, by simp; omega⟩
  have hrvC := stay hcsC hrvcell (by simp; omega)
  have hc1v : c1.2 < v := by have := contC hrvC; simpa using this.2
  -- r⁺
  have hPne : (S.filter (fun z => r < z)).Nonempty := ⟨c1.1, Finset.mem_filter.mpr ⟨h11, hrc1⟩⟩
  set rp := (S.filter (fun z => r < z)).min' hPne with hrpdef
  have hrpmem := Finset.mem_filter.mp (Finset.min'_mem _ hPne)
  rw [← hrpdef] at hrpmem
  have hrpmin : ∀ z ∈ S, r < z → rp ≤ z := fun z hz h =>
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hz, h⟩)
  have hcut : 2 * A + 2 * L ≤ rp + v := by
    by_contra hcon
    have hrpv : rp ≤ v := hrpmin _ hvmem.1 hrv
    rcases lt_or_eq_of_le hrpv with hlt | heq
    · have hd : Cell S A L (rp, v) := ⟨hrpmem.1, hvmem.1, hlt, by simp; omega, by simp; omega⟩
      have hdC := stay hrvC hd (by simp)
      have := hle hdC
      simp at this
      omega
    · have := hrpmin _ h11 hrc1
      omega
  exact ⟨r, v, rp, hrS, hvmem.1, hrpmem.1, hc0r, hrc1, hc1v, hrv, by omega, hvmin, hrpmem.2,
    hrpmin, hcut⟩

end GoldbachObservations.Slide
