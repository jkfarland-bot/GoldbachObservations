import GoldbachObservations.Lattice
import GoldbachObservations.Triangle

/-!
# Harder tier (26 Dec 2026)

1. Greene–Kleitman shape of the pp poset (seats O2, P2): a union of `k` chains has at most
   `∑_columns min(k, column length)` cells, rows are chains, and for the shifted diagram the
   top `k` rows hold exactly `∑_columns min(k, column length)` cells. So the chain shape of the
   pp poset is `μ(A)`.
2. Legendre colour table (seat O9): which colours `((q|p), (p|q))` a column can show.
3. Odd-cycle criterion (seats T4, B5): a set of triangle cells determines the entries in its
   columns iff every component of its graph has an odd closed walk.
4. Addable cells of the triangle's Young diagram `λ(X)` (seat B8, claim 1).
5. Slide graph: a cut prime disconnects the window (seat P5, Theorem D, "if" direction).
-/

namespace GoldbachObservations.Harder

open GoldbachObservations.Lattice

/-! ## 1. Greene–Kleitman shape -/

/-- A downward-closed predicate bounded by `n` cuts out an initial segment, so the count
below `k` is `min k` of the total count. -/
theorem card_filter_downward (P : ℕ → Prop) [DecidablePred P] (n : ℕ)
    (hb : ∀ i, P i → i < n) (hd : ∀ i j, P j → i ≤ j → P i) (k : ℕ) :
    ((Finset.range k).filter P).card = min k ((Finset.range n).filter P).card := by
  have hex : ∃ c, ¬ P c := ⟨n, fun h => lt_irrefl n (hb n h)⟩
  set c := Nat.find hex with hcdef
  have hc : ∀ i, P i ↔ i < c := by
    intro i
    constructor
    · intro h
      by_contra hci
      exact Nat.find_spec hex (hd c i h (not_lt.mp hci))
    · intro h
      exact not_not.mp (Nat.find_min hex h)
  have hcn : c ≤ n := by
    by_contra h
    exact lt_irrefl n (hb n ((hc n).mpr (by omega)))
  have key : ∀ m, (Finset.range m).filter P = Finset.range (min m c) := by
    intro m
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hc]
    omega
  rw [key, key, Finset.card_range, Finset.card_range]
  omega

/-- **Column bound.** A set of cells in one column, covered by `k` chains, has at most `k` cells. -/
theorem union_chains_column (k : ℕ) (C : Fin k → Set (ℤ × ℤ))
    (hC : ∀ t, ∀ c ∈ C t, ∀ c' ∈ C t, ConeLE c c' ∨ ConeLE c' c)
    (S : Finset (ℤ × ℤ)) (hS : ∀ c ∈ S, ∃ t, c ∈ C t) (Q : ℤ) (hQ : ∀ c ∈ S, c.2 = Q) :
    S.card ≤ k := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : S = ∅ := by
      ext c
      simp only [Finset.notMem_empty, iff_false]
      intro hc
      obtain ⟨t, _⟩ := hS c hc
      exact t.elim0
    simp [this]
  let f : ℤ × ℤ → Fin k := fun c => if h : ∃ t, c ∈ C t then h.choose else ⟨0, hk⟩
  have hf : ∀ c ∈ S, c ∈ C (f c) := by
    intro c hc
    have h := hS c hc
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec
  have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin k))) f
    (fun c _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
      intro c hc c' hc' heq
      have h1 := hf c hc
      have h2 := hf c' hc'
      rw [heq] at h1
      rcases hC _ c h1 c' h2 with h | h
      · exact coneLE_same_column h ((hQ c hc).trans (hQ c' hc').symm)
      · exact (coneLE_same_column h ((hQ c' hc').trans (hQ c hc).symm)).symm)
  simpa using this

/-- **Greene–Kleitman upper bound.** A subset `S` of a finite cell set `D` that is covered by
`k` chains has at most `∑_Q min(k, |column Q of D|)` cells. -/
theorem union_chains_bound (k : ℕ) (C : Fin k → Set (ℤ × ℤ))
    (hC : ∀ t, ∀ c ∈ C t, ∀ c' ∈ C t, ConeLE c c' ∨ ConeLE c' c)
    (D S : Finset (ℤ × ℤ)) (hSD : S ⊆ D) (hS : ∀ c ∈ S, ∃ t, c ∈ C t) :
    S.card ≤ ∑ Q ∈ D.image Prod.snd, min k (D.filter (fun c => c.2 = Q)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := D.image Prod.snd)
    (fun c hc => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hSD hc)))]
  apply Finset.sum_le_sum
  intro Q _
  apply le_min
  · exact union_chains_column k C hC _ (fun c hc => hS c (Finset.mem_filter.mp hc).1) Q
      (fun c hc => (Finset.mem_filter.mp hc).2)
  · apply Finset.card_le_card
    intro c hc
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hSD hc.1, hc.2⟩

/-- Every row (fixed `p`) is a chain, so the top `k` rows give the matching lower bound. -/
theorem row_is_chain (P : ℤ) (c c' : ℤ × ℤ) (hc : c.1 = P) (hc' : c'.1 = P) :
    ConeLE c c' ∨ ConeLE c' c := by
  rcases le_total c.2 c'.2 with h | h
  · exact Or.inl (coneLE_same_row (hc.trans hc'.symm) h)
  · exact Or.inr (coneLE_same_row (hc'.trans hc.symm) h)

/-- Column `j` of the diagram (rows `< n`). -/
def col (q : ℕ → ℕ) (A n j : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => Cell q A i j)

/-- **Rows versus columns.** In the shifted diagram the top `k` rows hold exactly
`∑_j min(k, |column j|)` cells, which is the Greene–Kleitman upper bound. Together with
`union_chains_bound` and `row_is_chain` this says the largest union of `k` chains has
`μ_1 + ⋯ + μ_k` cells: the chain shape of the pp poset is `μ(A)`. -/
theorem rows_eq_column_mins {q : ℕ → ℕ} (hq : StrictMono q) (A n k : ℕ) :
    ∑ i ∈ Finset.range k, (row q A n i).card =
      ∑ j ∈ Finset.range n, min k (col q A n j).card := by
  classical
  simp only [row, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [← Finset.card_filter, col]
  exact card_filter_downward (fun i => Cell q A i j) n (fun i h => lt_trans h.1 hj)
    (fun i i' h hii => column_initial A hq h hii) k

/-! ## 2. Legendre colour table -/

section Colour

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem mod_four_of_odd_prime {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) : r % 4 = 1 ∨ r % 4 = 3 := by
  have := Nat.odd_iff.mp (hr.odd_of_ne_two h2)
  omega

/-- **Even column** (`p + q ≡ 0 mod 4`): `(p|q) = (q|p)`, so only `++` and `--` occur. -/
theorem colour_even (hp2 : p ≠ 2) (hq2 : q ≠ 2) (h4 : (p + q) % 4 = 0) :
    legendreSym q p = legendreSym p q := by
  rcases mod_four_of_odd_prime (Fact.out : p.Prime) hp2 with h | h
  · exact legendreSym.quadratic_reciprocity_one_mod_four h hq2
  · have hq1 : q % 4 = 1 := by omega
    exact (legendreSym.quadratic_reciprocity_one_mod_four hq1 hp2).symm

/-- **Odd column, `p ≡ 1 mod 4`**: the two symbols agree. -/
theorem colour_odd_one (hq2 : q ≠ 2) (h1 : p % 4 = 1) : legendreSym q p = legendreSym p q :=
  legendreSym.quadratic_reciprocity_one_mod_four h1 hq2

/-- **Odd column, `p ≡ q ≡ 3 mod 4`**: the colour is mixed, `(q|p) = -(p|q)`. -/
theorem colour_odd_mixed (h3 : p % 4 = 3) (h3' : q % 4 = 3) : legendreSym q p = -legendreSym p q :=
  legendreSym.quadratic_reciprocity_three_mod_four h3 h3'

omit [Fact q.Prime] in
/-- The colour of a cell is the character of `2a`: `(q|p) = (2a|p)` when `p + q = 2a`. -/
theorem colour_eq_symbol_of_sum {a : ℕ} (h : p + q = 2 * a) :
    legendreSym p q = legendreSym p (2 * a) := by
  rw [legendreSym.mod p (q : ℤ), legendreSym.mod p (2 * (a : ℤ))]
  congr 1
  have : 2 * (a : ℤ) = q + p * 1 := by
    have : ((p + q : ℕ) : ℤ) = ((2 * a : ℕ) : ℤ) := by rw [h]
    push_cast at this; linarith
  rw [this, Int.add_mul_emod_self_left]

/-- No zero symbols occur: `p ∤ q` for distinct primes. -/
theorem colour_nonzero (hpq : p ≠ q) : legendreSym p q ≠ 0 := by
  rw [Ne, legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp
    (Int.natCast_dvd_natCast.mp h)
  exact hpq this

/-- **Square columns are monochromatic.** If `2a = s²` and `p < q` with `p + q = 2a`, every
cell is `++`: `(2a|p) = 1`. -/
theorem colour_square {a s : ℕ} (h : p + q = 2 * a) (hs : 2 * a = s ^ 2) (hpq : p < q) :
    legendreSym p (2 * a) = 1 := by
  have hps : ¬ p ∣ s := by
    intro hd
    have h1 : p ∣ 2 * a := hs ▸ dvd_pow hd (by norm_num)
    have h2 : p ∣ q := by
      have := Nat.dvd_sub h1 (dvd_refl p)
      rwa [← h, Nat.add_sub_cancel_left] at this
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp h2
    omega
  have : ((2 * a : ℕ) : ℤ) = (s : ℤ) ^ 2 := by rw [hs]; push_cast; ring
  push_cast at this
  rw [this]
  apply legendreSym.sq_one'
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun hd => hps (Int.natCast_dvd_natCast.mp hd)

end Colour

/-! ## 3. Odd-cycle criterion -/

section OddCycle

/-- Walks of length `L` in the graph with edge set `E` (loops `(i, i)` allowed, edges unordered). -/
inductive Walk (E : Set (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop
  | nil (u : ℕ) : Walk E u u 0
  | cons {u w v L : ℕ} : ((u, w) ∈ E ∨ (w, u) ∈ E) → Walk E w v L → Walk E u v (L + 1)

/-- `x` solves the cell equations of `E`: `x i + x j = 0` on every edge. This is the kernel
of the linear map "entries ↦ cell values", so `E` determines the entries iff this forces `x = 0`. -/
def Kernel (E : Set (ℕ × ℕ)) (x : ℕ → ℚ) : Prop := ∀ e ∈ E, x e.1 + x e.2 = 0

theorem ite_true' {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_false' {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem Walk.sign {E : Set (ℕ × ℕ)} {x : ℕ → ℚ} (hx : Kernel E x) {u v L : ℕ}
    (w : Walk E u v L) : x v = (-1) ^ L * x u := by
  induction w with
  | nil u => simp
  | @cons u w v L he _ ih =>
    have hw : x w = - x u := by
      rcases he with h | h
      · have := hx _ h; simp only at this; linarith
      · have := hx _ h; simp only at this; linarith
    rw [ih, hw, pow_succ]; ring

theorem Walk.append {E : Set (ℕ × ℕ)} {u v w L M : ℕ} (h1 : Walk E u v L) (h2 : Walk E v w M) :
    Walk E u w (L + M) := by
  induction h1 with
  | nil u => simpa using h2
  | @cons u w' v L he _ ih =>
    rw [show L + 1 + M = (L + M) + 1 by omega]
    exact Walk.cons he (ih h2)

theorem Walk.reverse {E : Set (ℕ × ℕ)} {u v L : ℕ} (h : Walk E u v L) : Walk E v u L := by
  induction h with
  | nil u => exact Walk.nil u
  | @cons u w v L he _ ih =>
    exact ih.append (Walk.cons he.symm (Walk.nil u))

/-- **An odd closed walk forces zero.** -/
theorem odd_walk_zero {E : Set (ℕ × ℕ)} {x : ℕ → ℚ} (hx : Kernel E x) {u L : ℕ}
    (w : Walk E u u L) (hL : Odd L) : x u = 0 := by
  have := w.sign hx
  rw [hL.neg_one_pow] at this
  linarith

/-- **Odd-cycle criterion, "if" direction.** If `v` is joined to a vertex on an odd closed walk,
every solution of the cell equations vanishes at `v`: the cells determine the entry at `v`. -/
theorem determined_of_odd {E : Set (ℕ × ℕ)} {x : ℕ → ℚ} (hx : Kernel E x) {u v L M : ℕ}
    (hvu : Walk E v u M) (hu : Walk E u u L) (hL : Odd L) : x v = 0 := by
  have h0 := odd_walk_zero hx hu hL
  have := hvu.reverse.sign hx
  rw [this, h0, mul_zero]

/-- **Odd-cycle criterion, "only if" direction.** If the component of `v` has no odd closed walk,
the sign pattern `x w = (-1)^(length of a walk v → w)` (and `0` off the component) is a nonzero
solution: the cells do not determine the entry at `v`. -/
theorem not_determined_of_no_odd (E : Set (ℕ × ℕ)) (v : ℕ)
    (hno : ∀ u L, Walk E u u L → (∃ M, Walk E v u M) → ¬ Odd L) :
    ∃ x : ℕ → ℚ, Kernel E x ∧ x v ≠ 0 := by
  classical
  let x : ℕ → ℚ := fun w =>
    if ∃ M, Walk E v w M ∧ Even M then 1 else if ∃ M, Walk E v w M then -1 else 0
  -- parity of walks from v is well defined
  have par : ∀ w M M', Walk E v w M → Walk E v w M' → (Even M ↔ Even M') := by
    intro w M M' h h'
    have := hno w _ (h'.reverse.append h) ⟨M, h⟩
    rw [Nat.not_odd_iff_even, Nat.even_add] at this
    exact this.symm
  have val : ∀ w M, Walk E v w M → x w = if Even M then 1 else -1 := by
    intro w M hM
    by_cases hev : Even M
    · simp only [x]
      rw [ite_true' ⟨M, hM, hev⟩, ite_true' hev]
    · simp only [x]
      rw [ite_false' hev, ite_false', ite_true' ⟨M, hM⟩]
      rintro ⟨M', hM', hev'⟩
      exact hev ((par w M' M hM' hM).mp hev')
  refine ⟨x, ?_, ?_⟩
  · rintro ⟨i, j⟩ he
    simp only
    by_cases hi : ∃ M, Walk E v i M
    · obtain ⟨M, hM⟩ := hi
      have hj : Walk E v j (M + 1) := hM.append (Walk.cons (Or.inl he) (Walk.nil j))
      rw [val i M hM, val j (M + 1) hj]
      rcases Nat.even_or_odd M with h | h
      · have : ¬ Even (M + 1) := by rw [Nat.not_even_iff_odd]; exact h.add_one
        rw [ite_true' h, ite_false' this]; ring
      · have : Even (M + 1) := h.add_one
        have h' : ¬ Even M := Nat.not_even_iff_odd.mpr h
        rw [ite_false' h', ite_true' this]; ring
    · have hj : ¬ ∃ M, Walk E v j M := by
        rintro ⟨M, hM⟩
        exact hi ⟨M + 1, hM.append (Walk.cons (Or.inr he) (Walk.nil i))⟩
      have h1 : x i = 0 := by
        simp only [x]; rw [ite_false' (fun ⟨M, hM, _⟩ => hi ⟨M, hM⟩), ite_false' hi]
      have h2 : x j = 0 := by
        simp only [x]; rw [ite_false' (fun ⟨M, hM, _⟩ => hj ⟨M, hM⟩), ite_false' hj]
      rw [h1, h2]; ring
  · rw [val v 0 (Walk.nil v)]
    simp

/-- **Application to the triangle.** If two sequences give the same value `y i + y j` on every
cell of `E`, they agree at every vertex joined to an odd closed walk. So a cell set determines
the primes in its columns iff every component of its graph has an odd closed walk (a loop
`(i, i)` is the row-2 cell `2 p_i`). -/
theorem determines_entry {E : Set (ℕ × ℕ)} {y y' : ℕ → ℚ}
    (h : ∀ e ∈ E, y e.1 + y e.2 = y' e.1 + y' e.2) {u v L M : ℕ}
    (hvu : Walk E v u M) (hu : Walk E u u L) (hL : Odd L) : y v = y' v := by
  have hk : Kernel E (fun i => y i - y' i) := by
    intro e he
    have := h e he
    linarith
  have := determined_of_odd hk hvu hu hL
  linarith

end OddCycle

/-! ## 4. Addable cells of the triangle's Young diagram -/

section Addable

open V19b

variable {p : ℕ → ℕ}

/-- `(d, i)` is an addable cell of `λ(X) = {(d, i) : T(d, i) ≤ X}`: outside `λ(X)`, with its
lower neighbours `(d - 1, i)` and `(d, i - 1)` inside (where they exist). -/
def Addable (p : ℕ → ℕ) (X d i : ℕ) : Prop :=
  X < T p d i ∧ (d = 0 ∨ T p (d - 1) i ≤ X) ∧ (i = 0 ∨ T p d (i - 1) ≤ X)

/-- For `d ≥ 1` the second condition implies the third. -/
theorem addable_iff_pos (hp : StrictMono p) {X d i : ℕ} (hd : 1 ≤ d) :
    Addable p X d i ↔ X < T p d i ∧ T p (d - 1) i ≤ X := by
  constructor
  · rintro ⟨h1, h2 | h2, _⟩
    · omega
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, Or.inr h2, ?_⟩
    rcases Nat.eq_zero_or_pos i with hi | hi
    · exact Or.inl hi
    · right
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := interlace_right hp e j
      simp only [Nat.add_sub_cancel] at h2 ⊢
      omega

/-- **One addable cell per column above the diagonal.** -/
theorem addable_unique (hp : StrictMono p) {X d d' i : ℕ} (hd : 1 ≤ d) (hd' : 1 ≤ d')
    (h : Addable p X d i) (h' : Addable p X d' i) : d = d' := by
  rw [addable_iff_pos hp hd] at h
  rw [addable_iff_pos hp hd'] at h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := GoldbachObservations.Triangle.T_mono_d hp i (show d ≤ d' - 1 by omega)
    omega
  · have := GoldbachObservations.Triangle.T_mono_d hp i (show d' ≤ d - 1 by omega)
    omega

theorem exists_gt_T (hp : StrictMono p) (X i : ℕ) : ∃ d, X < T p d i :=
  ⟨X + 1, by unfold T; have := hp.id_le (i + (X + 1)); simp at this; omega⟩

/-- **Existence.** Every column `i` with `2 p_i ≤ X` has an addable cell above the diagonal. -/
theorem addable_exists (hp : StrictMono p) {X i : ℕ} (hX : T p 0 i ≤ X) :
    ∃ d, 1 ≤ d ∧ Addable p X d i := by
  classical
  refine ⟨Nat.find (exists_gt_T hp X i), ?_, ?_⟩
  · by_contra h
    have h0 : Nat.find (exists_gt_T hp X i) = 0 := by omega
    have := Nat.find_spec (exists_gt_T hp X i)
    rw [h0] at this
    omega
  · have hpos : 1 ≤ Nat.find (exists_gt_T hp X i) := by
      by_contra h
      have h0 : Nat.find (exists_gt_T hp X i) = 0 := by omega
      have := Nat.find_spec (exists_gt_T hp X i)
      rw [h0] at this
      omega
    rw [addable_iff_pos hp hpos]
    exact ⟨Nat.find_spec (exists_gt_T hp X i),
      not_lt.mp (Nat.find_min (exists_gt_T hp X i) (by omega))⟩

/-- Conversely an addable cell above the diagonal sits in a column with `2 p_i ≤ X`. -/
theorem addable_column (hp : StrictMono p) {X d i : ℕ} (hd : 1 ≤ d) (h : Addable p X d i) :
    T p 0 i ≤ X := by
  rw [addable_iff_pos hp hd] at h
  have := GoldbachObservations.Triangle.T_mono_d hp i (Nat.zero_le (d - 1))
  omega

/-- **The diagonal.** There is exactly one addable cell on the diagonal `d = 0`: the cell
`(r, r)` with `r` the least prime with `2r > X`. -/
theorem addable_diag_exists (hp : StrictMono p) (X : ℕ) : ∃ i, Addable p X 0 i := by
  classical
  have hex : ∃ i, X < T p 0 i :=
    ⟨X + 1, by unfold T; have := hp.id_le (X + 1); simp at this; omega⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, Or.inl rfl, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · exact Or.inl h
  · exact Or.inr (not_lt.mp (Nat.find_min hex (by omega)))

theorem addable_diag_unique (hp : StrictMono p) {X i i' : ℕ} (h : Addable p X 0 i)
    (h' : Addable p X 0 i') : i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rcases h'.2.2 with h0 | h0
    · omega
    · have := GoldbachObservations.Triangle.T_mono_i hp 0 (show i ≤ i' - 1 by omega)
      have := h.1
      omega
  · rcases h.2.2 with h0 | h0
    · omega
    · have := GoldbachObservations.Triangle.T_mono_i hp 0 (show i' ≤ i - 1 by omega)
      have := h'.1
      omega

end Addable

/-! ## 5. Slide graph: a cut disconnects the window -/

/-- **Cut lemma** (Theorem D, "if" direction). Let `S` be any set of numbers (the primes),
`v` the least element of `S` with `v ≥ 2A - r`, and `r⁺` the least element of `S` above `r`.
If `r⁺ + v ≥ 2A + 2L`, then no cell `x < y` of the window `[2A, 2A + 2L)` joins the inside
`(r, v)` to the outside. When `r_min ≤ r < r_max` both sides hold a cell, so the slide graph is
disconnected. -/
theorem slide_cut (S : ℕ → Prop) {A L r v rp x y : ℕ}
    (hvmin : ∀ z, S z → 2 * A ≤ z + r → v ≤ z)
    (hrpmin : ∀ z, S z → r < z → rp ≤ z) (hcut : 2 * A + 2 * L ≤ rp + v)
    (hx : S x) (hy : S y) (hxy : x < y) (hw1 : 2 * A ≤ x + y) (hw2 : x + y < 2 * A + 2 * L) :
    (r < x ∧ x < v) ↔ (r < y ∧ y < v) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    by_contra h
    have := hrpmin x hx h1
    omega
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra h
      have := hvmin y hy (by omega)
      omega
    · omega


end GoldbachObservations.Harder
