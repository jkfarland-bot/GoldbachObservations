import Mathlib

/-!
# v20 run (27 Dec 2026), lane T2: an upper bound for 2-cups and 2-caps

A `t`-point 2-cup is `x₀ < x₁ < ⋯ < x_{t-1}` with `x_{i+2} - x_{i+1} ≥ 2 (x_{i+1} - x_i)`;
a 2-cap of `s` is a 2-cup of `-s`. We prove: every finite set of reals with more than
`C(2k+2l-8, 2k-4)` elements contains a `k`-point 2-cup or an `l`-point 2-cap. On the diagonal,
`g₂(m,m) ≤ C(4m-8, 2m-4)`, so `g₂(4,4) ≤ 70` (the lane had `1176`).

Route (found by blind prover BP33, checked by prosecutor PR9):
* Step A, the midpoint recursion of Bourgain-Moreira style for "weak doubling chains"
  `y_{j+1} - y_j ≥ y_j - y_0`: more than `C(a+b, a)` points contain such a chain of length `a+2`
  in `s` or of length `b+2` in `-s`.
* Step B: the points `y_0, y_1, y_3, …, y_{2m-3}` of a weak doubling chain of length `2m-2`
  form an `m`-point 2-cup.
-/

namespace GoldbachObservations.TwoCup

/-- `f 0 < ⋯ < f (n-1)` is a weak doubling chain: `f (j+1) - f j ≥ f j - f 0` for `j ≥ 1`. -/
def Chain (f : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i, i + 1 < n → f i < f (i + 1)) ∧ (∀ i, i + 2 < n → f (i + 1) - f 0 ≤ f (i + 2) - f (i + 1))

/-- `g 0 < ⋯ < g (n-1)` is an `n`-point 2-cup. -/
def Cup (g : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i, i + 1 < n → g i < g (i + 1)) ∧
    (∀ i, i + 2 < n → 2 * (g (i + 1) - g i) ≤ g (i + 2) - g (i + 1))

lemma chain_mono {f : ℕ → ℝ} {n : ℕ} (h : Chain f n) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.1 j hj).le

/-- Step B. -/
theorem cup_of_chain {f : ℕ → ℝ} {m : ℕ} (h : Chain f (2 * m - 2)) :
    Cup (fun i => if i = 0 then f 0 else f (2 * i - 1)) m := by
  constructor
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp only [ite_true, Nat.succ_ne_zero, ite_false]
      exact h.1 0 (by omega)
    · simp only [Nat.pos_iff_ne_zero.mp hpos, ite_false, Nat.succ_ne_zero]
      have e : 2 * (i + 1) - 1 = (2 * i - 1) + 1 + 1 := by omega
      rw [e]
      exact (h.1 _ (by omega)).trans (h.1 _ (by omega))
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp only [ite_true, Nat.succ_ne_zero, ite_false]
      norm_num
      have h1 := h.2 1 (by omega)
      have h01 := h.1 0 (by omega)
      have h12 := h.1 1 (by omega)
      have h0 := h.2 0 (by omega)
      norm_num at h1 h0 ⊢
      linarith
    · simp only [Nat.pos_iff_ne_zero.mp hpos, ite_false, Nat.succ_ne_zero]
      have e1 : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
      have e2 : 2 * (i + 2) - 1 = 2 * i + 3 := by omega
      rw [e1, e2]
      have ha := h.2 (2 * i + 1) (by omega)
      have hb := h.2 (2 * i) (by omega)
      have hc := h.1 (2 * i + 1) (by omega)
      have hd := chain_mono h (Nat.zero_le (2 * i - 1)) (by omega)
      have e3 : 2 * i + 1 + 1 = 2 * i + 2 := by omega
      have e4 : 2 * i + 1 + 2 = 2 * i + 3 := by omega
      rw [e3, e4] at ha
      rw [e3] at hc
      have e5 : 2 * i + 2 = 2 * i + 1 + 1 := by omega
      simp only [e5] at hb
      linarith

/-- Append one point to a chain. -/
lemma chain_snoc {f : ℕ → ℝ} {n : ℕ} (h : Chain f (n + 1)) (y : ℝ) (hy : f n < y)
    (hgap : 1 ≤ n → f n - f 0 ≤ y - f n) :
    Chain (fun i => if i ≤ n then f i else y) (n + 2) := by
  constructor
  · intro i hi
    by_cases h1 : i + 1 ≤ n
    · simp only [show i ≤ n by omega, h1, ite_true]; exact h.1 i (by omega)
    · have : i = n := by omega
      subst this; simp [hy]
  · intro i hi
    by_cases h1 : i + 2 ≤ n
    · simp only [show i + 1 ≤ n by omega, h1, ite_true, Nat.zero_le]
      exact h.2 i (by omega)
    · have : i + 1 = n := by omega
      simp only [Nat.zero_le, ite_true, show i + 1 ≤ n by omega, show ¬ i + 2 ≤ n by omega,
        ite_false]
      rw [this]; exact hgap (by omega)

/-- Two points of `s` make a chain of length `2` in `s` and one in `-s`. -/
lemma two_points (s : Finset ℝ) (hs : 2 ≤ s.card) :
    (∃ f : ℕ → ℝ, Chain f 2 ∧ ∀ i < 2, f i ∈ s) ∧ (∃ f : ℕ → ℝ, Chain f 2 ∧ ∀ i < 2, -f i ∈ s) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  rcases lt_or_gt_of_ne hxy with h | h
  · refine ⟨⟨fun i => if i = 0 then x else y, ⟨?_, ?_⟩, ?_⟩, ⟨fun i => if i = 0 then -y else -x, ⟨?_, ?_⟩, ?_⟩⟩
    · intro i hi; obtain rfl : i = 0 := by omega
      simpa using h
    · intro i hi; omega
    · intro i hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hx, hy]
    · intro i hi; obtain rfl : i = 0 := by omega
      simpa using h
    · intro i hi; omega
    · intro i hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hx, hy]
  · refine ⟨⟨fun i => if i = 0 then y else x, ⟨?_, ?_⟩, ?_⟩, ⟨fun i => if i = 0 then -x else -y, ⟨?_, ?_⟩, ?_⟩⟩
    · intro i hi; obtain rfl : i = 0 := by omega
      simpa using h
    · intro i hi; omega
    · intro i hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hx, hy]
    · intro i hi; obtain rfl : i = 0 := by omega
      simpa using h
    · intro i hi; omega
    · intro i hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hx, hy]

/-- Step A: more than `C(a+b, a)` points contain a chain of length `a+2` in `s` or of
length `b+2` in `-s`. -/
theorem stepA : ∀ (n a b : ℕ), a + b = n → ∀ (s : Finset ℝ), Nat.choose (a + b) a + 1 ≤ s.card →
    (∃ f : ℕ → ℝ, Chain f (a + 2) ∧ ∀ i < a + 2, f i ∈ s) ∨
    (∃ f : ℕ → ℝ, Chain f (b + 2) ∧ ∀ i < b + 2, -f i ∈ s) := by
  intro n
  induction n with
  | zero =>
    intro a b hab s hs
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact Or.inl (two_points s (by simpa using hs)).1
  | succ n ih =>
    intro a b hab s hs
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact Or.inl (two_points s (by simpa using hs)).1
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact Or.inr (two_points s (by simp at hs; omega)).2
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hpas : Nat.choose (a' + 1 + (b' + 1)) (a' + 1) =
        Nat.choose (a' + (b' + 1)) a' + Nat.choose (a' + 1 + b') (a' + 1) := by
      rw [show a' + 1 + (b' + 1) = (a' + (b' + 1)) + 1 by omega, Nat.choose_succ_succ,
        show a' + (b' + 1) = a' + 1 + b' by omega]
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    set lo := s.min' hne
    set hi := s.max' hne
    have hlohi : lo < hi := Finset.min'_lt_max'_of_card s (by
      have := Nat.choose_pos (show a' + 1 ≤ a' + 1 + (b' + 1) by omega); omega)
    set mid := (lo + hi) / 2 with hmid
    set L := s.filter (fun x => x ≤ mid)
    set R := s.filter (fun x => ¬ x ≤ mid)
    have hcard : L.card + R.card = s.card := Finset.card_filter_add_card_filter_not _
    have hLs : L ⊆ s := Finset.filter_subset _ _
    have hRs : R ⊆ s := Finset.filter_subset _ _
    by_cases hL : Nat.choose (a' + (b' + 1)) a' + 1 ≤ L.card
    · rcases ih a' (b' + 1) (by omega) L hL with ⟨f, hf, hfL⟩ | ⟨f, hf, hfL⟩
      · left
        refine ⟨fun i => if i ≤ a' + 1 then f i else hi, chain_snoc hf hi ?_ ?_, ?_⟩
        · have h1 := (Finset.mem_filter.mp (hfL (a' + 1) (by omega))).2
          linarith [hmid]
        · intro _
          have h1 := (Finset.mem_filter.mp (hfL (a' + 1) (by omega))).2
          have h0 := Finset.min'_le s (f 0) (hLs (hfL 0 (by omega)))
          linarith [hmid]
        · intro i hi'
          by_cases hia : i ≤ a' + 1
          · simp only [hia, ite_true]; exact hLs (hfL i (by omega))
          · simp only [hia, ite_false]; exact Finset.max'_mem s hne
      · right; exact ⟨f, hf, fun i hi' => hLs (hfL i hi')⟩
    · have hR : Nat.choose (a' + 1 + b') (a' + 1) + 1 ≤ R.card := by omega
      rcases ih (a' + 1) b' (by omega) R hR with ⟨f, hf, hfR⟩ | ⟨f, hf, hfR⟩
      · left; exact ⟨f, hf, fun i hi' => hRs (hfR i hi')⟩
      · right
        refine ⟨fun i => if i ≤ b' + 1 then f i else -lo, chain_snoc hf (-lo) ?_ ?_, ?_⟩
        · have h1 := (Finset.mem_filter.mp (hfR (b' + 1) (by omega))).2
          linarith [hmid]
        · intro _
          have h1 := (Finset.mem_filter.mp (hfR (b' + 1) (by omega))).2
          have h0 := Finset.le_max' s (-f 0) (hRs (hfR 0 (by omega)))
          linarith [hmid]
        · intro i hi'
          by_cases hib : i ≤ b' + 1
          · simp only [hib, ite_true]; exact hRs (hfR i (by omega))
          · simp only [hib, ite_false, neg_neg]; exact Finset.min'_mem s hne

/-- **Off-diagonal bound.** For `k, l ≥ 2`, every finite set of more than
`C(2k+2l-8, 2k-4)` reals contains a `k`-point 2-cup or an `l`-point 2-cap
(a 2-cup of `-s`). -/
theorem cup_or_cap (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (s : Finset ℝ)
    (hs : Nat.choose (2 * k + 2 * l - 8) (2 * k - 4) + 1 ≤ s.card) :
    (∃ g : ℕ → ℝ, Cup g k ∧ ∀ i < k, g i ∈ s) ∨ (∃ g : ℕ → ℝ, Cup g l ∧ ∀ i < l, -g i ∈ s) := by
  have e : 2 * k + 2 * l - 8 = (2 * k - 4) + (2 * l - 4) := by omega
  rw [e] at hs
  rcases stepA _ (2 * k - 4) (2 * l - 4) rfl s hs with ⟨f, hf, hfs⟩ | ⟨f, hf, hfs⟩
  · left
    have hf' : Chain f (2 * k - 2) := by rwa [show 2 * k - 2 = 2 * k - 4 + 2 by omega]
    refine ⟨_, cup_of_chain hf', fun i hi => ?_⟩
    split_ifs
    · exact hfs 0 (by omega)
    · exact hfs _ (by omega)
  · right
    have hf' : Chain f (2 * l - 2) := by rwa [show 2 * l - 2 = 2 * l - 4 + 2 by omega]
    refine ⟨_, cup_of_chain hf', fun i hi => ?_⟩
    split_ifs
    · exact hfs 0 (by omega)
    · exact hfs _ (by omega)

/-- **Diagonal case, `m = 4`:** any `71` reals contain a 4-point 2-cup or a 4-point 2-cap,
so `g₂(4,4) ≤ 70`. -/
theorem g2_four_four (s : Finset ℝ) (hs : 71 ≤ s.card) :
    (∃ g : ℕ → ℝ, Cup g 4 ∧ ∀ i < 4, g i ∈ s) ∨ (∃ g : ℕ → ℝ, Cup g 4 ∧ ∀ i < 4, -g i ∈ s) :=
  cup_or_cap 4 4 (by norm_num) (by norm_num) s (by
    rw [show 2 * 4 + 2 * 4 - 8 = 8 by rfl, show 2 * 4 - 4 = 4 by rfl,
      show Nat.choose 8 4 = 70 by decide]
    omega)

end GoldbachObservations.TwoCup
