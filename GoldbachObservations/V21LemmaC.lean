import Mathlib

/-!
# v21 run (28 Dec 2026), lane K3: Lemma C (colouring of related linear forms) and Prop K3-D

A form `L(n) = a n + b` with `a ≥ 1` and `b` odd. Two forms are *related* when there are odd `c, c'`
and `e = ±1` with `c a = c' a'` and `c b - c' b' = 2e`. Lemma C: the colour
`x(L) = (odd part of a) · b mod 4 ∈ {1, 3}` changes along every relation, so the relation graph is
bipartite. Prop K3-D (combinatorial core): a bipartite graph on `k` vertices has an independent set of
size `⌈k/2⌉`, so "every `m`-subset contains an edge" needs `m ≥ ⌈k/2⌉ + 1` (or `m > k`); and `ν`
disjoint edges with `m = ν + 1` suffice (pigeonhole). (Blind checks: BP4, BP11.)
The per-component shift `n ↦ n + 1` for even `b` is not formalized here: forms are taken in the
`b`-odd normal form.
-/

namespace GoldbachObservations.V21LemmaC

/-- A linear form `a n + b`, `a ≥ 1`, in the `b`-odd normal form. -/
structure Form where
  a : ℤ
  b : ℤ
  ha : 0 < a
  hb : Odd b

/-- `L ~ M`: odd `c, c'`, `e = ±1`, `c a = c' a'`, `c b - c' b' = 2e`. -/
def Rel (L M : Form) : Prop :=
  ∃ c c' e : ℤ, Odd c ∧ Odd c' ∧ (e = 1 ∨ e = -1) ∧ c * L.a = c' * M.a ∧ c * L.b - c' * M.b = 2 * e

/-- The odd part of `a` (for `a > 0`). -/
def oddPart (a : ℤ) : ℤ := (ordCompl[2] a.natAbs : ℕ)

/-- The colour `(odd part of a) · b mod 4`. -/
def colour (L : Form) : ZMod 4 := ((oddPart L.a * L.b : ℤ) : ZMod 4)

lemma oddPart_spec (a : ℤ) (ha : 0 < a) :
    a = 2 ^ (a.natAbs.factorization 2) * oddPart a ∧ Odd (oddPart a) := by
  have hn : a.natAbs ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · rw [oddPart]
    conv_lhs => rw [show a = ((a.natAbs : ℕ) : ℤ) by omega,
      ← Nat.ordProj_mul_ordCompl_eq_self a.natAbs 2]
    push_cast; ring
  · have := Nat.coprime_ordCompl Nat.prime_two hn
    rw [oddPart]
    exact (Nat.coprime_two_left.mp this).natCast

lemma two_pow_odd_inj {v w : ℕ} {x y : ℤ} (hx : Odd x) (hy : Odd y)
    (h : 2 ^ v * x = 2 ^ w * y) : v = w := by
  rcases lt_trichotomy v w with hvw | hvw | hvw
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hvw
    have : x = 2 * (2 ^ k * y) := by
      have h2 : (2 : ℤ) ^ v ≠ 0 := by positivity
      apply mul_left_cancel₀ h2; rw [h]; ring
    rw [this] at hx; exact absurd hx (by simp [Int.not_odd_iff_even])
  · exact hvw
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hvw
    have : y = 2 * (2 ^ k * x) := by
      have h2 : (2 : ℤ) ^ w ≠ 0 := by positivity
      apply mul_left_cancel₀ h2; rw [← h]; ring
    rw [this] at hy; exact absurd hy (by simp [Int.not_odd_iff_even])

lemma odd_cast_four {x : ℤ} (hx : Odd x) : (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3 := by
  obtain ⟨k, rfl⟩ := hx
  push_cast
  generalize (k : ZMod 4) = t
  revert t; decide

/-- The mod-4 core of Lemma C. -/
lemma core_mod4 : ∀ c c' u u' b b' e : ZMod 4,
    (c = 1 ∨ c = 3) → (c' = 1 ∨ c' = 3) → (u = 1 ∨ u = 3) → (u' = 1 ∨ u' = 3) →
    (b = 1 ∨ b = 3) → (b' = 1 ∨ b' = 3) → (e = 1 ∨ e = -1) →
    c * u = c' * u' → c * b - c' * b' = 2 * e → u * b ≠ u' * b' := by
  intro c c' u u' b b' e hc hc' hu hu' hb hb' he h1 h2
  revert h1 h2
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> rcases hu with rfl | rfl <;>
    rcases hu' with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    rcases he with rfl | rfl <;> decide

/-- **Lemma C.** The colour changes along every relation. -/
theorem lemma_C (L M : Form) (h : Rel L M) : colour L ≠ colour M := by
  obtain ⟨c, c', e, hc, hc', he, h1, h2⟩ := h
  obtain ⟨hLa, hu⟩ := oddPart_spec L.a L.ha
  obtain ⟨hMa, hu'⟩ := oddPart_spec M.a M.ha
  set u := oddPart L.a
  set u' := oddPart M.a
  -- equal 2-adic valuations, so c u = c' u'
  have hcu : c * u = c' * u' := by
    have hv := two_pow_odd_inj (hc.mul hu) (hc'.mul hu')
      (show 2 ^ (L.a.natAbs.factorization 2) * (c * u) = 2 ^ (M.a.natAbs.factorization 2) * (c' * u') by
        have : c * L.a = c' * M.a := h1
        rw [hLa, hMa] at this; linarith [this])
    have : c * L.a = c' * M.a := h1
    rw [hLa, hMa, hv] at this
    have h2' : (2 : ℤ) ^ (M.a.natAbs.factorization 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2'; linarith [this]
  unfold colour
  push_cast
  have e1 : ((c * u : ℤ) : ZMod 4) = ((c' * u' : ℤ) : ZMod 4) := by rw [hcu]
  have e2 : ((c * L.b - c' * M.b : ℤ) : ZMod 4) = ((2 * e : ℤ) : ZMod 4) := by rw [h2]
  push_cast at e1 e2
  exact core_mod4 _ _ _ _ _ _ _ (odd_cast_four hc) (odd_cast_four hc') (odd_cast_four hu)
    (odd_cast_four hu') (odd_cast_four L.hb) (odd_cast_four M.hb)
    (by rcases he with rfl | rfl <;> simp) e1 e2

lemma colour_mem (L : Form) : colour L = 1 ∨ colour L = 3 := by
  unfold colour; push_cast
  rcases odd_cast_four (oddPart_spec L.a L.ha).2 with h | h <;>
    rcases odd_cast_four L.hb with h' | h' <;> rw [h, h'] <;> decide

/-- The relation graph of a family of forms (either direction). -/
def relGraph {ι : Type*} (F : ι → Form) : SimpleGraph ι :=
  SimpleGraph.fromRel (fun i j => Rel (F i) (F j))

/-- Lemma C, graph form: the relation graph of any family of forms is bipartite. -/
theorem relGraph_colorable {ι : Type*} (F : ι → Form) : (relGraph F).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (fun i => if colour (F i) = 1 then (0 : Fin 2) else 1) ?_⟩
  intro i j hadj
  have hne : colour (F i) ≠ colour (F j) := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp hadj).2 with h | h
    · exact lemma_C _ _ h
    · exact (lemma_C _ _ h).symm
  rcases colour_mem (F i) with hi | hi <;> rcases colour_mem (F j) with hj | hj <;>
    simp only [hi, hj] at hne ⊢ <;> first | exact absurd rfl hne | decide

/-! ## Prop K3-D (combinatorial core) -/

open Finset

/-- A 2-colourable graph on `k` vertices has an independent set of size `⌈k/2⌉`. -/
theorem K3D_indep {k : ℕ} (G : SimpleGraph (Fin k)) (hG : G.Colorable 2) :
    ∃ s : Finset (Fin k), (k + 1) / 2 ≤ #s ∧ ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v := by
  obtain ⟨C⟩ := hG
  classical
  set s0 := (univ : Finset (Fin k)).filter (fun v => C v = 0)
  set s1 := (univ : Finset (Fin k)).filter (fun v => ¬ C v = 0)
  have hsum : #s0 + #s1 = k := by
    rw [card_filter_add_card_filter_not]; simp
  have indep : ∀ t : Fin 2, ∀ u v, C u = t → C v = t → ¬ G.Adj u v := by
    intro t u v hu hv hadj; exact C.valid hadj (hu.trans hv.symm)
  by_cases h : #s1 ≤ #s0
  · refine ⟨s0, by omega, fun u hu v hv => indep 0 u v ?_ ?_⟩
    · simpa [s0] using hu
    · simpa [s0] using hv
  · refine ⟨s1, by omega, fun u hu v hv => indep 1 u v ?_ ?_⟩
    · have : ¬ C u = 0 := by simpa [s1] using hu
      revert this; generalize C u = t; revert t; decide
    · have : ¬ C v = 0 := by simpa [s1] using hv
      revert this; generalize C v = t; revert t; decide

/-- If every `m`-subset of a bipartite graph's vertices contains an edge, then `m ≥ ⌈k/2⌉ + 1`
(or `m > k`, when there are no `m`-subsets). -/
theorem K3D_necessary {k : ℕ} (G : SimpleGraph (Fin k)) (hG : G.Colorable 2) (m : ℕ)
    (h : ∀ s : Finset (Fin k), #s = m → ∃ u ∈ s, ∃ v ∈ s, G.Adj u v) :
    (k + 1) / 2 + 1 ≤ m ∨ k < m := by
  by_contra hc
  push Not at hc
  obtain ⟨s, hs, hind⟩ := K3D_indep G hG
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (s := s) (n := m) (by omega)
  obtain ⟨u, hu, v, hv, hadj⟩ := h t htc
  exact hind u (hts hu) v (hts hv) hadj

/-- Pigeonhole: `ν + 1` vertices among `ν` disjoint edges `{(i, true), (i, false)}` contain an edge. -/
theorem K3D_pigeonhole (ν : ℕ) (s : Finset (Fin ν × Bool)) (h : ν + 1 ≤ #s) :
    ∃ i, (i, true) ∈ s ∧ (i, false) ∈ s := by
  have hlt : #(univ : Finset (Fin ν)) < #s := by simp; omega
  obtain ⟨x, hx, y, hy, hne, hxy⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := Prod.fst) (fun _ _ => mem_coe.mpr (mem_univ _))
  obtain ⟨i, bx⟩ := x
  obtain ⟨_, byy⟩ := y
  simp only at hxy
  subst hxy
  have hb : bx ≠ byy := fun e => hne (by rw [e])
  refine ⟨i, ?_⟩
  cases bx <;> cases byy <;> simp_all

end GoldbachObservations.V21LemmaC
