import Mathlib

/-!
# v20 run (27 Dec 2026), lane T2: Theorem RX

A finite set of reals has *monotone differences* (De Carufel et al.) if its gap word is strictly
increasing (a cup) or strictly decreasing (a cap). A 3-term arithmetic progression is neither.

**Theorem RX.** For `k, l ≥ 3`, the largest set of reals with no `k`-cup and no `l`-cap has exactly
`C(k+l-4, k-2) + C(k+l-6, k-3)` points.

Here `k = a + 3` and `l = b + 3`, so the value is `C(a+b+2, a+1) + C(a+b, a)`.

* Upper bound: this is the Erdős–Szekeres recursion with one extra case for ties. In `split`, `T`
  is the set of right endpoints of `(k-1)`-cups. A flat triple `q, c₀, c₁` is absorbed by skipping
  `c₁`, since `q, c₀, c₂` is a cup.
* Lower bound: the doubling construction `A ∪ (D + B)`. The bases are `{0}` (no 2-cup or no
  2-cap) and the flat triple `{0, 1, 2}` (no 3-cup and no 3-cap).

The recursion `Hr` gives the sizes, and `Hr_closed` turns it into the binomial formula.
-/

namespace GoldbachObservations.RX

/-- `g 0 < g 1 < ⋯ < g (n-1)`. -/
def Inc (g : ℕ → ℝ) (n : ℕ) : Prop := ∀ i, i + 1 < n → g i < g (i + 1)

/-- An `n`-cup: strictly increasing gaps. -/
def Cup (g : ℕ → ℝ) (n : ℕ) : Prop :=
  Inc g n ∧ ∀ i, i + 2 < n → g (i + 1) - g i < g (i + 2) - g (i + 1)

/-- An `n`-cap: strictly decreasing gaps. -/
def Cap (g : ℕ → ℝ) (n : ℕ) : Prop :=
  Inc g n ∧ ∀ i, i + 2 < n → g (i + 2) - g (i + 1) < g (i + 1) - g i

def HasCup (S : Finset ℝ) (k : ℕ) : Prop := ∃ g, (∀ i, i < k → g i ∈ S) ∧ Cup g k
def HasCap (S : Finset ℝ) (k : ℕ) : Prop := ∃ g, (∀ i, i < k → g i ∈ S) ∧ Cap g k

/-! ### Elementary facts -/

lemma inc_le {g : ℕ → ℝ} {n : ℕ} (h : Inc g n) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    g i ≤ g j := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (h j hj).le

lemma cup_prefix {g : ℕ → ℝ} {n m : ℕ} (h : Cup g n) (hm : m ≤ n) : Cup g m :=
  ⟨fun i hi => h.1 i (by omega), fun i hi => h.2 i (by omega)⟩

lemma cap_prefix {g : ℕ → ℝ} {n m : ℕ} (h : Cap g n) (hm : m ≤ n) : Cap g m :=
  ⟨fun i hi => h.1 i (by omega), fun i hi => h.2 i (by omega)⟩

lemma cup_shift {g : ℕ → ℝ} {n : ℕ} (h : Cup g n) (c : ℝ) : Cup (fun i => g i - c) n :=
  ⟨fun i hi => by have := h.1 i hi; simp only; linarith,
   fun i hi => by have := h.2 i hi; simp only; linarith⟩

lemma cap_shift {g : ℕ → ℝ} {n : ℕ} (h : Cap g n) (c : ℝ) : Cap (fun i => g i - c) n :=
  ⟨fun i hi => by have := h.1 i hi; simp only; linarith,
   fun i hi => by have := h.2 i hi; simp only; linarith⟩

lemma cap_tail {g : ℕ → ℝ} {n : ℕ} (h : Cap g (n + 1)) : Cap (fun i => g (i + 1)) n :=
  ⟨fun i hi => h.1 (i + 1) (by omega), fun i hi => h.2 (i + 1) (by omega)⟩

lemma hasCup_mono {S S' : Finset ℝ} (hS : S ⊆ S') {k : ℕ} : HasCup S k → HasCup S' k :=
  fun ⟨g, hg, hc⟩ => ⟨g, fun i hi => hS (hg i hi), hc⟩

lemma hasCap_mono {S S' : Finset ℝ} (hS : S ⊆ S') {k : ℕ} : HasCap S k → HasCap S' k :=
  fun ⟨g, hg, hc⟩ => ⟨g, fun i hi => hS (hg i hi), hc⟩

/-- Append a point to a cup. -/
lemma cup_snoc {g : ℕ → ℝ} {n : ℕ} {z : ℝ} (hg : Cup g n) (hn : 2 ≤ n)
    (hz : g (n - 1) - g (n - 2) < z - g (n - 1)) :
    Cup (fun i => if i < n then g i else z) (n + 1) := by
  have h12 := hg.1 (n - 2) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at h12
  constructor
  · intro i hi
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · simp only [show i < n by omega, h, ite_true]; exact hg.1 i h
    · simp only [show i < n by omega, show ¬ i + 1 < n by omega, ite_true, ite_false]
      rw [show i = n - 1 by omega]; linarith
  · intro i hi
    rcases Nat.lt_or_ge (i + 2) n with h | h
    · simp only [show i < n by omega, show i + 1 < n by omega, h, ite_true]; exact hg.2 i h
    · simp only [show i < n by omega, show i + 1 < n by omega, show ¬ i + 2 < n by omega,
        ite_true, ite_false]
      rw [show i + 1 = n - 1 by omega, show i = n - 2 by omega]; exact hz

/-- Prepend a point to a cap. -/
lemma cap_cons {c : ℕ → ℝ} {m : ℕ} {q : ℝ} (hc : Cap c m) (hm : 2 ≤ m)
    (hq : c 1 - c 0 < c 0 - q) :
    Cap (fun i => if i = 0 then q else c (i - 1)) (m + 1) := by
  have h01 := hc.1 0 (by omega)
  constructor
  · intro i hi
    cases i with
    | zero => simp only [ite_true, show (0 + 1 : ℕ) ≠ 0 by omega, ite_false]; simp; linarith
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

/-- The points of a finite set in increasing order. -/
lemma sorted (S : Finset ℝ) : ∃ x : ℕ → ℝ, (∀ i, i < S.card → x i ∈ S) ∧
    (∀ i j, i < j → j < S.card → x i < x j) := by
  set e := S.orderEmbOfFin rfl
  refine ⟨fun i => if h : i < S.card then e ⟨i, h⟩ else 0, fun i hi => ?_, fun i j hij hj => ?_⟩
  · simp only [hi, dite_true]; exact Finset.orderEmbOfFin_mem S rfl _
  · simp only [show i < S.card by omega, hj, dite_true]
    exact e.strictMono (Fin.mk_lt_mk.2 hij)

/-! ### Upper bound -/

/-- Base `k = 3`: no 3-cup and no `l`-cap force at most `l` points. -/
lemma base_cup (S : Finset ℝ) (b : ℕ) (h3 : ¬ HasCup S 3) (hl : ¬ HasCap S (b + 3)) :
    S.card ≤ b + 3 := by
  obtain ⟨x, hxS, hx⟩ := sorted S
  by_contra hn
  push Not at hn
  apply hl
  refine ⟨x, fun i hi => hxS i (by omega), fun i hi => hx i (i + 1) (by omega) (by omega),
    fun i hi => ?_⟩
  have a1 := hx i (i + 1) (by omega) (by omega)
  have a2 := hx (i + 1) (i + 2) (by omega) (by omega)
  have a3 := hx (i + 2) (i + 3) (by omega) (by omega)
  rcases lt_trichotomy (x (i + 1) - x i) (x (i + 2) - x (i + 1)) with h | h | h
  · exfalso; apply h3
    refine ⟨fun j => x (i + j), fun j hj => hxS _ (by omega), fun j hj => ?_, fun j hj => ?_⟩
    · exact hx _ _ (by omega) (by omega)
    · rw [show j = 0 by omega]; simpa using h
  · exfalso; apply h3
    refine ⟨fun j => if j = 0 then x i else if j = 1 then x (i + 1) else x (i + 3),
      fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp <;>
        exact hxS _ (by omega)
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp <;> linarith
    · rw [show j = 0 by omega]; simp; linarith
  · linarith

/-- Base `l = 3`: no `k`-cup and no 3-cap force at most `k` points. -/
lemma base_cap (S : Finset ℝ) (a : ℕ) (hk : ¬ HasCup S (a + 3)) (h3 : ¬ HasCap S 3) :
    S.card ≤ a + 3 := by
  obtain ⟨x, hxS, hx⟩ := sorted S
  by_contra hn
  push Not at hn
  apply hk
  refine ⟨fun i => x (i + 1), fun i hi => hxS _ (by omega),
    fun i hi => hx _ _ (by omega) (by omega), fun i hi => ?_⟩
  have a0 := hx i (i + 1) (by omega) (by omega)
  have a1 := hx (i + 1) (i + 2) (by omega) (by omega)
  have a2 := hx (i + 2) (i + 3) (by omega) (by omega)
  simp only [show i + 1 + 1 = i + 2 by omega, show i + 2 + 1 = i + 3 by omega]
  rcases lt_trichotomy (x (i + 3) - x (i + 2)) (x (i + 2) - x (i + 1)) with h | h | h
  · exfalso; apply h3
    refine ⟨fun j => x (i + 1 + j), fun j hj => hxS _ (by omega), fun j hj => ?_, fun j hj => ?_⟩
    · exact hx _ _ (by omega) (by omega)
    · rw [show j = 0 by omega]
      simp only [show i + 1 + (0 + 2) = i + 3 by omega, show i + 1 + (0 + 1) = i + 2 by omega,
        add_zero]
      exact h
  · exfalso; apply h3
    refine ⟨fun j => if j = 0 then x i else if j = 1 then x (i + 2) else x (i + 3),
      fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp <;>
        exact hxS _ (by omega)
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp <;> linarith
    · rw [show j = 0 by omega]; simp; linarith
  · exact h

/-- Right endpoints of `m`-cups of `S`. -/
noncomputable def cupEnds (S : Finset ℝ) (m : ℕ) : Finset ℝ :=
  haveI := Classical.decPred
    (fun x : ℝ => ∃ g, (∀ i, i < m → g i ∈ S) ∧ Cup g m ∧ g (m - 1) = x)
  S.filter (fun x => ∃ g, (∀ i, i < m → g i ∈ S) ∧ Cup g m ∧ g (m - 1) = x)

lemma mem_cupEnds {S : Finset ℝ} {m : ℕ} {x : ℝ} :
    x ∈ cupEnds S m ↔ x ∈ S ∧ ∃ g, (∀ i, i < m → g i ∈ S) ∧ Cup g m ∧ g (m - 1) = x := by
  classical
  unfold cupEnds; exact Finset.mem_filter

lemma cupEnds_subset (S : Finset ℝ) (m : ℕ) : cupEnds S m ⊆ S :=
  fun _ hx => (mem_cupEnds.1 hx).1

/-- The Erdős–Szekeres split with ties (lemma 3 of the note), with `T` the right endpoints of
`(k-1)`-cups. -/
lemma split_cupEnds (S : Finset ℝ) (a b : ℕ) (hk : ¬ HasCup S (a + 4))
    (hl : ¬ HasCap S (b + 4)) :
    ¬ HasCup (S \ cupEnds S (a + 3)) (a + 3) ∧ ¬ HasCap (S \ cupEnds S (a + 3)) (b + 4) ∧
      ¬ HasCup (cupEnds S (a + 3)) (a + 4) ∧ ¬ HasCap (cupEnds S (a + 3)) (b + 3) := by
  refine ⟨?_, fun h => hl (hasCap_mono Finset.sdiff_subset h),
    fun h => hk (hasCup_mono (cupEnds_subset _ _) h), ?_⟩
  · rintro ⟨g, hgS, hg⟩
    have hm := Finset.mem_sdiff.1 (hgS (a + 2) (by omega))
    exact hm.2 (mem_cupEnds.2
      ⟨hm.1, g, fun i hi => (Finset.mem_sdiff.1 (hgS i hi)).1, hg, rfl⟩)
  · rintro ⟨c, hcT, hc⟩
    have hcS : ∀ i, i < b + 3 → c i ∈ S := fun i hi => (mem_cupEnds.1 (hcT i hi)).1
    obtain ⟨p, hpS, hp, hp0⟩ := (mem_cupEnds.1 (hcT 0 (by omega))).2
    have hp0' : p (a + 2) = c 0 := hp0
    have c01 := hc.1 0 (by omega)
    have c12 := hc.1 1 (by omega)
    rcases lt_trichotomy (c 1 - c 0) (c 0 - p (a + 1)) with h | h | h
    · apply hl
      refine ⟨_, fun i hi => ?_, cap_cons hc (by omega) h⟩
      cases i with
      | zero => simpa using hpS (a + 1) (by omega)
      | succ j => simpa using hcS j (by omega)
    · apply hk
      refine ⟨_, fun i hi => ?_, cup_snoc (z := c 2) hp (by omega) ?_⟩
      · by_cases hi' : i < a + 3
        · simp only [hi', ite_true]; exact hpS i hi'
        · simp only [hi', ite_false]; exact hcS 2 (by omega)
      · simp only [show a + 3 - 1 = a + 2 by omega, show a + 3 - 2 = a + 1 by omega, hp0']
        linarith
    · apply hk
      refine ⟨_, fun i hi => ?_, cup_snoc (z := c 1) hp (by omega) ?_⟩
      · by_cases hi' : i < a + 3
        · simp only [hi', ite_true]; exact hpS i hi'
        · simp only [hi', ite_false]; exact hcS 1 (by omega)
      · simp only [show a + 3 - 1 = a + 2 by omega, show a + 3 - 2 = a + 1 by omega, hp0']
        linarith

/-- The split in existential form, as used by `upper`. -/
lemma split (S : Finset ℝ) (a b : ℕ) (hk : ¬ HasCup S (a + 4)) (hl : ¬ HasCap S (b + 4)) :
    ∃ T ⊆ S, ¬ HasCup (S \ T) (a + 3) ∧ ¬ HasCap (S \ T) (b + 4) ∧
      ¬ HasCup T (a + 4) ∧ ¬ HasCap T (b + 3) :=
  ⟨cupEnds S (a + 3), cupEnds_subset _ _, split_cupEnds S a b hk hl⟩

/-! ### The size recursion -/

/-- `Hr a b` = the extremal size for `k = a + 2`, `l = b + 2`. -/
def Hr : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | a + 1, b + 1 => if a = 0 ∧ b = 0 then 3 else Hr a (b + 1) + Hr (a + 1) b

lemma Hr_succ_succ (a b : ℕ) :
    Hr (a + 1) (b + 1) = if a = 0 ∧ b = 0 then 3 else Hr a (b + 1) + Hr (a + 1) b := by
  rw [Hr]

lemma Hr_zero (b : ℕ) : Hr 0 b = 1 := by rw [Hr]
lemma Hr_succ_zero (a : ℕ) : Hr (a + 1) 0 = 1 := by rw [Hr]

lemma Hr_one_left (b : ℕ) : Hr 1 (b + 1) = b + 3 := by
  induction b with
  | zero => rw [Hr_succ_succ]; simp
  | succ b ih => rw [Hr_succ_succ, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Hr_zero, ih]; ring

lemma Hr_one_right (a : ℕ) : Hr (a + 1) 1 = a + 3 := by
  induction a with
  | zero => rw [Hr_succ_succ]; simp
  | succ a ih => rw [Hr_succ_succ, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Hr_succ_zero, ih]

/-- Closed form: `Hr (a+1) (b+1) = C(a+b+2, a+1) + C(a+b, a)`. -/
lemma Hr_closed (a b : ℕ) :
    Hr (a + 1) (b + 1) = Nat.choose (a + b + 2) (a + 1) + Nat.choose (a + b) a := by
  induction a generalizing b with
  | zero => rw [Hr_one_left]; simp
  | succ a iha =>
    induction b with
    | zero =>
      rw [Hr_one_right]
      simp only [add_zero, Nat.choose_self]
      rw [show a + 1 + 2 = (a + 2) + 1 by ring, Nat.choose_succ_self_right]
    | succ b ihb =>
      have p1 : Nat.choose (a + b + 4) (a + 1 + 1) =
          Nat.choose (a + b + 3) (a + 1) + Nat.choose (a + b + 3) (a + 1 + 1) :=
        Nat.choose_succ_succ _ _
      have p2 : Nat.choose (a + b + 2) (a + 1) =
          Nat.choose (a + b + 1) a + Nat.choose (a + b + 1) (a + 1) :=
        Nat.choose_succ_succ _ _
      rw [Hr_succ_succ, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), iha (b + 1), ihb]
      rw [show a + (b + 1) + 2 = a + b + 3 by ring, show a + (b + 1) = a + b + 1 by ring,
        show a + 1 + b + 2 = a + b + 3 by ring, show a + 1 + b = a + b + 1 by ring,
        show a + 1 + (b + 1) + 2 = a + b + 4 by ring, show a + 1 + (b + 1) = a + b + 2 by ring,
        p1, p2]
      ring

/-- **Upper bound.** No `(a+3)`-cup and no `(b+3)`-cap force at most `Hr (a+1) (b+1)` points. -/
theorem upper : ∀ (a b : ℕ) (S : Finset ℝ), ¬ HasCup S (a + 3) → ¬ HasCap S (b + 3) →
    S.card ≤ Hr (a + 1) (b + 1) := by
  intro a
  induction a with
  | zero => intro b S h1 h2; rw [Hr_one_left]; exact base_cup S b h1 h2
  | succ a iha =>
    intro b
    induction b with
    | zero => intro S h1 h2; rw [Hr_one_right]; exact base_cap S (a + 1) h1 h2
    | succ b ihb =>
      intro S h1 h2
      obtain ⟨T, hTS, c1, c2, c3, c4⟩ := split S a b h1 h2
      have e1 := iha (b + 1) (S \ T) c1 c2
      have e2 := ihb T c3 c4
      have e3 := Finset.card_sdiff_add_card_eq_card hTS
      rw [Hr_succ_succ, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      omega

/-! ### Lower bound -/

lemma single_noInc {g : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k) (hg : ∀ i, i < k → g i ∈ ({0} : Finset ℝ))
    (hi : Inc g k) : False := by
  have h0 := hg 0 (by omega)
  have h1 := hg 1 (by omega)
  have := hi 0 (by omega)
  simp only [Finset.mem_singleton] at h0 h1
  rw [h0, h1] at this
  exact lt_irrefl _ this

lemma three_flat {g : ℕ → ℝ} (hg : ∀ i, i < 3 → g i ∈ ({0, 1, 2} : Finset ℝ)) (hi : Inc g 3) :
    g 1 - g 0 = g 2 - g 1 := by
  have h0 := hg 0 (by omega)
  have h1 := hg 1 (by omega)
  have h2 := hg 2 (by omega)
  have i0 := hi 0 (by omega)
  have i1 := hi 1 (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    simp only [h0, h1, h2] at i0 i1 ⊢ <;> linarith

/-- The doubling construction (lemma 4 of the note). -/
lemma combine (A B : Finset ℝ) (a b : ℕ) (hA0 : ∀ x ∈ A, 0 ≤ x) (hB0 : ∀ x ∈ B, 0 ≤ x)
    (hA1 : ¬ HasCup A (a + 2)) (hA2 : ¬ HasCap A (b + 3))
    (hB1 : ¬ HasCup B (a + 3)) (hB2 : ¬ HasCap B (b + 2)) :
    ∃ S : Finset ℝ, S.card = A.card + B.card ∧ (∀ x ∈ S, 0 ≤ x) ∧
      ¬ HasCup S (a + 3) ∧ ¬ HasCap S (b + 3) := by
  classical
  set α := ∑ x ∈ A, x
  set β := ∑ x ∈ B, x
  have hα : ∀ x ∈ A, x ≤ α := fun x hx => Finset.single_le_sum (fun y hy => hA0 y hy) hx
  have hβ : ∀ x ∈ B, x ≤ β := fun x hx => Finset.single_le_sum (fun y hy => hB0 y hy) hx
  have hα0 : 0 ≤ α := Finset.sum_nonneg hA0
  have hβ0 : 0 ≤ β := Finset.sum_nonneg hB0
  set D := 2 * α + β + 1 with hD
  set S := A ∪ B.image (· + D)
  have hmem : ∀ x ∈ S, (x ∈ A ∧ 0 ≤ x ∧ x ≤ α) ∨ (x - D ∈ B ∧ D ≤ x ∧ x ≤ D + β) := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact Or.inl ⟨h, hA0 x h, hα x h⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      right
      refine ⟨by simpa using hy, by linarith [hB0 y hy], by linarith [hβ y hy]⟩
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (add_left_injective D)]
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxB
    linarith [hα _ hxA, hB0 y hy]
  · intro x hx
    rcases hmem x hx with h | h
    · exact h.2.1
    · linarith [h.2.1]
  · rintro ⟨g, hgS, hg⟩
    have hm : ∀ i, i < a + 3 → _ := fun i hi => hmem (g i) (hgS i hi)
    by_cases hlow : g (a + 1) < D
    · apply hA1
      refine ⟨g, fun i hi => ?_, cup_prefix hg (by omega)⟩
      have := inc_le hg.1 (show i ≤ a + 1 by omega) (by omega)
      rcases hm i (by omega) with h | h
      · exact h.1
      · linarith [h.2.1]
    · push Not at hlow
      have claim : ∀ j, j ≤ a + 1 → D ≤ g (a + 1 - j) := by
        intro j
        induction j with
        | zero => intro; simpa using hlow
        | succ j ih =>
          intro hj
          have h1 := ih (by omega)
          set t := a + 1 - (j + 1) with ht
          rw [show a + 1 - j = t + 1 by omega] at h1
          by_contra hcon
          push Not at hcon
          have h2 := hg.1 (t + 1) (by omega)
          have hgap := hg.2 t (by omega)
          rcases hm t (by omega) with ht0 | ht0
          · rcases hm (t + 2) (by omega) with ht2 | ht2
            · linarith [ht2.2.2]
            · linarith [ht0.2.2, ht2.2.2]
          · linarith [ht0.2.1]
      apply hB1
      refine ⟨fun i => g i - D, fun i hi => ?_, cup_shift hg D⟩
      have hDi : D ≤ g i := by
        rcases Nat.lt_or_ge i (a + 2) with h | h
        · have := claim (a + 1 - i) (by omega)
          rwa [show a + 1 - (a + 1 - i) = i by omega] at this
        · have := hg.1 (a + 1) (by omega)
          rw [show i = a + 2 by omega]; linarith
      rcases hm i hi with h | h
      · linarith [h.2.2]
      · exact h.1
  · rintro ⟨g, hgS, hg⟩
    have hm : ∀ i, i < b + 3 → _ := fun i hi => hmem (g i) (hgS i hi)
    by_cases hhigh : D ≤ g 1
    · apply hB2
      refine ⟨fun i => g (i + 1) - D, fun i hi => ?_, cap_shift (cap_tail hg) D⟩
      have := inc_le hg.1 (show 1 ≤ i + 1 by omega) (by omega)
      rcases hm (i + 1) (by omega) with h | h
      · linarith [h.2.2]
      · exact h.1
    · push Not at hhigh
      have h01 := hg.1 0 (by omega)
      have claim : ∀ i, i + 1 < b + 3 → g i < D ∧ g (i + 1) < D := by
        intro i
        induction i with
        | zero => intro; exact ⟨by linarith, hhigh⟩
        | succ i ih =>
          intro hi
          obtain ⟨c1, c2⟩ := ih (by omega)
          refine ⟨c2, ?_⟩
          by_contra hcon
          push Not at hcon
          have hgap := hg.2 i (by omega)
          rcases hm i (by omega) with hi0 | hi0
          · rcases hm (i + 1) (by omega) with hi1 | hi1
            · linarith [hi0.2.1, hi1.2.2]
            · linarith [hi1.2.1]
          · linarith [hi0.2.1]
      apply hA2
      refine ⟨g, fun i hi => ?_, hg⟩
      have hlt : g i < D := by
        rcases Nat.lt_or_ge (i + 1) (b + 3) with h | h
        · exact (claim i h).1
        · have := (claim (b + 1) (by omega)).2
          rwa [show i = b + 2 by omega]
      rcases hm i hi with h | h
      · exact h.1
      · linarith [h.2.1]

/-- **Lower bound.** Some set of `Hr a b` nonnegative reals has no `(a+2)`-cup and no
`(b+2)`-cap. -/
theorem lower : ∀ a b : ℕ, ∃ S : Finset ℝ, S.card = Hr a b ∧ (∀ x ∈ S, 0 ≤ x) ∧
    ¬ HasCup S (a + 2) ∧ ¬ HasCap S (b + 2) := by
  intro a
  induction a with
  | zero =>
    intro b
    refine ⟨{0}, by rw [Hr_zero]; rfl, by simp, fun ⟨g, hg, hc⟩ => single_noInc le_rfl hg hc.1,
      fun ⟨g, hg, hc⟩ => single_noInc (by omega) hg hc.1⟩
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      refine ⟨{0}, by rw [Hr_succ_zero]; rfl, by simp,
        fun ⟨g, hg, hc⟩ => single_noInc (by omega) hg hc.1,
        fun ⟨g, hg, hc⟩ => single_noInc le_rfl hg hc.1⟩
    | succ b ihb =>
      by_cases h00 : a = 0 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h00
        refine ⟨{0, 1, 2}, ?_, ?_, fun ⟨g, hg, hc⟩ => ?_, fun ⟨g, hg, hc⟩ => ?_⟩
        · rw [Hr_succ_succ]; norm_num
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> norm_num
        · have := three_flat hg hc.1; have := hc.2 0 (by omega); simp at this; linarith
        · have := three_flat hg hc.1; have := hc.2 0 (by omega); simp at this; linarith
      · obtain ⟨A, hAc, hA0, hA1, hA2⟩ := iha (b + 1)
        obtain ⟨B, hBc, hB0, hB1, hB2⟩ := ihb
        obtain ⟨S, hSc, hS0, hS1, hS2⟩ := combine A B a b hA0 hB0 hA1 hA2 hB1 hB2
        refine ⟨S, ?_, hS0, hS1, hS2⟩
        rw [Hr_succ_succ, ite_eq_right_of_eq_false _ _ (eq_false h00), hSc, hAc, hBc]

/-- **Theorem RX.** For `k = a + 3`, `l = b + 3`: every set of reals with no `k`-cup and no
`l`-cap has at most `C(k+l-4, k-2) + C(k+l-6, k-3)` points, and some set attains this. -/
theorem theoremRX (a b : ℕ) :
    (∀ S : Finset ℝ, ¬ HasCup S (a + 3) → ¬ HasCap S (b + 3) →
      S.card ≤ Nat.choose (a + b + 2) (a + 1) + Nat.choose (a + b) a) ∧
    ∃ S : Finset ℝ, S.card = Nat.choose (a + b + 2) (a + 1) + Nat.choose (a + b) a ∧
      ¬ HasCup S (a + 3) ∧ ¬ HasCap S (b + 3) := by
  rw [← Hr_closed]
  refine ⟨upper a b, ?_⟩
  obtain ⟨S, h1, -, h2, h3⟩ := lower (a + 1) (b + 1)
  exact ⟨S, h1, h2, h3⟩

/-- `R(m) = g(m,m) + 1`: the first values `g(3,3), g(4,4), g(5,5), g(6,6) = 3, 8, 26, 90`. -/
example : (List.range 4).map (fun a => Nat.choose (2 * a + 2) (a + 1) + Nat.choose (2 * a) a) =
    [3, 8, 26, 90] := by decide

end GoldbachObservations.RX
