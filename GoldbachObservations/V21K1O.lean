import Mathlib

/-!
# v21 run (28 Dec 2026), skunk K1: Theorem K1-O (the ODD model)

Colour `i ∈ [1, m]` with two colours (`i` stands for the odd number `2i + 1`). Column `s ∈ [3, m + 1]`
is *mono* if some `i < j` in `[1, m]` with `i + j = s` have the same colour. The minimum number of mono
columns is `⌊(m - 1)/2⌋` for every `m ≥ 1` except `m = 3` (minimum `0`) and `m = 5` (minimum `1`);
the parity colouring attains it. (Blind check: BP4.)

Our proof of the lower bound is an induction `m → m + 2` (bases `m = 6, 7` by `decide`): columns
`≤ m + 1` do not see the colours of `m + 1, m + 2`; and if the two new columns `m + 2, m + 3` are both
non-mono, the colour is constant on `[1, ⌊(m+2)/2⌋]`, which makes all columns `3, …, 2⌊(m+2)/2⌋ - 1`
mono.
-/

namespace GoldbachObservations.V21K1O

open Finset

/-- Column `s` is mono under `c` (indices in `[1, m]`). -/
def MonoCol (m : ℕ) (c : ℕ → Bool) (s : ℕ) : Prop :=
  ∃ i ∈ Icc 1 m, ∃ j ∈ Icc 1 m, i < j ∧ i + j = s ∧ c i = c j

instance (m : ℕ) (c : ℕ → Bool) (s : ℕ) : Decidable (MonoCol m c s) := by
  unfold MonoCol; infer_instance

/-- Number of mono columns. -/
def monoCount (m : ℕ) (c : ℕ → Bool) : ℕ := #((Icc 3 (m + 1)).filter (MonoCol m c))

/-- The parity colouring. -/
def parity (i : ℕ) : Bool := decide (i % 2 = 1)

/-! ## Reduction to finitely many colourings -/

lemma monoCol_congr {m : ℕ} {c c' : ℕ → Bool} (h : ∀ i, 1 ≤ i → i ≤ m → c i = c' i) (s : ℕ) :
    MonoCol m c s ↔ MonoCol m c' s := by
  unfold MonoCol
  constructor <;> rintro ⟨i, hi, j, hj, hij, hs, hc⟩ <;> simp only [mem_Icc] at hi hj <;>
    refine ⟨i, mem_Icc.mpr hi, j, mem_Icc.mpr hj, hij, hs, ?_⟩
  · rw [← h i hi.1 hi.2, ← h j hj.1 hj.2]; exact hc
  · rw [h i hi.1 hi.2, h j hj.1 hj.2]; exact hc

lemma monoCount_congr {m : ℕ} {c c' : ℕ → Bool} (h : ∀ i, 1 ≤ i → i ≤ m → c i = c' i) :
    monoCount m c = monoCount m c' := by
  unfold monoCount; congr 1; exact filter_congr fun s _ => monoCol_congr h s

/-- All Boolean lists of length `n`. -/
def allLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allLists n).flatMap (fun L => [L ++ [false], L ++ [true]])

lemma map_range_mem (c : ℕ → Bool) : ∀ n, (List.range n).map c ∈ allLists n
  | 0 => by simp [allLists]
  | n + 1 => by
    rw [List.range_succ, List.map_append, allLists, List.mem_flatMap]
    refine ⟨_, map_range_mem c n, ?_⟩
    cases c n <;> simp

lemma reduce (m : ℕ) (P : ℕ → Prop)
    (h : ∀ L ∈ allLists (m + 1), P (monoCount m (fun i => L.getD i false))) (c : ℕ → Bool) :
    P (monoCount m c) := by
  have hc : ∀ i, 1 ≤ i → i ≤ m → ((List.range (m + 1)).map c).getD i false = c i := by
    intro i _ hi
    have him : i < m + 1 := by omega
    simp [List.getD_eq_getElem?_getD, him]
  have := h _ (map_range_mem c (m + 1))
  rwa [monoCount_congr hc] at this

/-! ## Base cases by computation -/

set_option maxRecDepth 100000 in
lemma base6 : ∀ c, 2 ≤ monoCount 6 c := reduce 6 _ (by decide +kernel)
set_option maxRecDepth 100000 in
lemma base7 : ∀ c, 3 ≤ monoCount 7 c := reduce 7 _ (by decide +kernel)
lemma small4 : ∀ c, 1 ≤ monoCount 4 c := reduce 4 _ (by decide)
lemma small5 : ∀ c, 1 ≤ monoCount 5 c := reduce 5 _ (by decide)

/-- `m = 3`: a colouring with no mono column (`A B B`). -/
lemma exc3 : monoCount 3 (fun i => decide (i = 1)) = 0 := by decide
/-- `m = 5`: a colouring with one mono column (`A B B A B`). -/
lemma exc5 : monoCount 5 (fun i => decide (i = 1 ∨ i = 4)) = 1 := by decide

/-! ## The induction step -/

lemma monoCount_step (m : ℕ) (hm : 1 ≤ m) (c : ℕ → Bool) :
    monoCount (m + 2) c = monoCount m c + (if MonoCol (m + 2) c (m + 2) then 1 else 0)
      + (if MonoCol (m + 2) c (m + 3) then 1 else 0) := by
  have hlow : ∀ s ≤ m + 1, MonoCol (m + 2) c s ↔ MonoCol m c s := by
    intro s hs
    unfold MonoCol
    constructor <;> rintro ⟨i, hi, j, hj, hij, his, hc⟩ <;> simp only [mem_Icc] at hi hj <;>
      exact ⟨i, mem_Icc.mpr ⟨hi.1, by omega⟩, j, mem_Icc.mpr ⟨hj.1, by omega⟩, hij, his, hc⟩
  unfold monoCount
  have hI : Icc 3 (m + 2 + 1) = insert (m + 3) (insert (m + 2) (Icc 3 (m + 1))) := by
    ext s; simp only [mem_insert, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (by omega : s = m + 3 ∨ s = m + 2 ∨ s ≤ m + 1) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h1, h⟩)
    · rintro (h | h | ⟨h1, h2⟩) <;> constructor <;> omega
  rw [hI, filter_insert, filter_insert]
  have h1 : m + 2 ∉ Icc 3 (m + 1) := by simp
  have h2 : m + 3 ∉ insert (m + 2) (Icc 3 (m + 1)) := by simp
  have hcongr : (Icc 3 (m + 1)).filter (MonoCol (m + 2) c) = (Icc 3 (m + 1)).filter (MonoCol m c) :=
    filter_congr fun s hs => hlow s (mem_Icc.mp hs).2
  split_ifs with hA hB hB
  · rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp [h1]), hcongr]
  · rw [card_insert_of_notMem (by simp), hcongr]
  · rw [card_insert_of_notMem (by simp [h1]), hcongr]
  · simp only [hcongr, add_zero]

/-- Two adjacent non-mono columns `s, s + 1` force `c` constant on `[1, ⌊s/2⌋]`. -/
lemma const_of_two_nonmono (n : ℕ) (c : ℕ → Bool) (s : ℕ) (hs : s ≤ n + 1)
    (h1 : ¬ MonoCol n c s) (h2 : ¬ MonoCol n c (s + 1)) :
    ∀ i, 1 ≤ i → i ≤ s / 2 → c i = c 1 := by
  intro i hi1 hi2
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rfl
    have hpi := ih hi (by omega)
    -- pairs (i, s - i) in column s and (i + 1, s - i) in column s + 1
    have a1 : c i ≠ c (s - i) := fun h => h1 ⟨i, mem_Icc.mpr ⟨hi, by omega⟩, s - i,
      mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega, h⟩
    have a2 : c (i + 1) ≠ c (s - i) := fun h => h2 ⟨i + 1, mem_Icc.mpr ⟨by omega, by omega⟩, s - i,
      mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega, h⟩
    rw [← hpi]
    revert a1 a2; cases c i <;> cases c (i + 1) <;> cases c (s - i) <;> simp

/-- If `c` is constant on `[1, h]`, the columns `3, …, 2h - 1` are mono. -/
lemma mono_of_const (n : ℕ) (c : ℕ → Bool) (h : ℕ) (hn : h ≤ n)
    (hc : ∀ i, 1 ≤ i → i ≤ h → c i = c 1) (t : ℕ) (ht3 : 3 ≤ t) (ht : t ≤ 2 * h - 1) :
    MonoCol n c t := by
  refine ⟨t - min h (t - 1), mem_Icc.mpr ⟨by omega, by omega⟩, min h (t - 1),
    mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega, ?_⟩
  rw [hc (t - min h (t - 1)) (by omega) (by omega), hc (min h (t - 1)) (by omega) (by omega)]

lemma card_Icc_filter_ge (n : ℕ) (c : ℕ → Bool) (h : ℕ) (hn : h ≤ n) (h2 : 2 * h - 1 ≤ n + 1)
    (hc : ∀ i, 1 ≤ i → i ≤ h → c i = c 1) : 2 * h - 4 ≤ monoCount n c := by
  unfold monoCount
  calc 2 * h - 4 ≤ #(Icc 3 (2 * h - 1)) := by simp; omega
    _ ≤ _ := by
      apply card_le_card
      intro t ht
      simp only [mem_Icc] at ht
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨ht.1, by omega⟩, mono_of_const n c h hn hc t ht.1 ht.2⟩

/-- **Lower bound.** For `m ≥ 6` every colouring has at least `⌊(m-1)/2⌋` mono columns. -/
theorem K1O_lower : ∀ m, 6 ≤ m → ∀ c : ℕ → Bool, (m - 1) / 2 ≤ monoCount m c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm c
    rcases (by omega : m = 6 ∨ m = 7 ∨ 8 ≤ m) with rfl | rfl | h8
    · exact base6 c
    · exact base7 c
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    rw [monoCount_step n (by omega) c]
    by_cases hA : MonoCol (n + 2) c (n + 2)
    · have := ih n (by omega) (by omega) c
      simp only [hA, ite_true]; omega
    by_cases hB : MonoCol (n + 2) c (n + 3)
    · have := ih n (by omega) (by omega) c
      simp only [hB, ite_true]; omega
    -- both new columns non-mono
    have hc := const_of_two_nonmono (n + 2) c (n + 2) (by omega) hA hB
    have := card_Icc_filter_ge (n + 2) c ((n + 2) / 2) (by omega) (by omega) hc
    rw [monoCount_step n (by omega) c] at this
    simp only [hA, hB, ite_false, add_zero] at this ⊢
    omega

/-- **Attained** by the parity colouring, for every `m ≥ 1`. -/
theorem K1O_attained (m : ℕ) : monoCount m parity = (m - 1) / 2 := by
  have hmono : ∀ s ∈ Icc 3 (m + 1), MonoCol m parity s ↔ s % 2 = 0 := by
    intro s hs
    simp only [mem_Icc] at hs
    constructor
    · rintro ⟨i, _, j, _, _, hij, hc⟩
      simp only [parity, decide_eq_decide] at hc
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one j with h' | h' <;> simp [h, h'] at hc <;> omega
    · intro he
      exact ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, s - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega,
        by omega, by simp only [parity]; rw [show (s - 1) % 2 = 1 by omega]; rfl⟩
  unfold monoCount
  rw [filter_congr hmono, ← card_range ((m - 1) / 2)]
  apply card_nbij' (fun s => (s - 4) / 2) (fun k => 2 * k + 4)
  · intro s hs; simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hs
    simp only [coe_range, Set.mem_Iio]; omega
  · intro k hk; simp only [coe_range, Set.mem_Iio] at hk
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]; omega
  · intro s hs; simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hs
    show 2 * ((s - 4) / 2) + 4 = s; omega
  · intro k _; show (2 * k + 4 - 4) / 2 = k; omega

/-- **Theorem K1-O.** The minimum number of mono columns is `⌊(m-1)/2⌋` for `m ≥ 1`, `m ≠ 3, 5`;
it is `0` at `m = 3` and `1` at `m = 5`. -/
theorem K1O (m : ℕ) (hm : 1 ≤ m) (h3 : m ≠ 3) (h5 : m ≠ 5) :
    (∀ c, (m - 1) / 2 ≤ monoCount m c) ∧ monoCount m parity = (m - 1) / 2 := by
  refine ⟨fun c => ?_, K1O_attained m⟩
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 4 ∨ 6 ≤ m) with rfl | rfl | rfl | h6
  · simp
  · simp
  · exact small4 c
  · exact K1O_lower m h6 c

theorem K1O_exceptions :
    (∃ c, monoCount 3 c = 0) ∧ (∀ c, 1 ≤ monoCount 5 c) ∧ (∃ c, monoCount 5 c = 1) :=
  ⟨⟨_, exc3⟩, small5, ⟨_, exc5⟩⟩

end GoldbachObservations.V21K1O
