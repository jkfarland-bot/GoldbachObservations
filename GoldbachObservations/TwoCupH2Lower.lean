import Mathlib
import GoldbachObservations.TwoCupH2

/-!
# v20 run (27 Dec 2026), lane T2: Theorem H2, lower bound (BP24's construction)

`TwoCupH2.upper` shows that every `3l - 4` increasing reals contain a 3-point 2-cup or an
`l`-point 2-cap. Here is the matching construction: `3l - 5` reals with neither. With `l = k + 2`
it has `3k + 1` points, so the threshold `3l - 4` is exact.

The construction is blind prover BP24's block family, with the parameters changed to integers
(BP24 used `a = 31/20`, `s = 961/100`; here `a = 8/5`, `s = 16`). The points are read through
their tails `y = c - x` from the right end. The tails are
`0` and `16^u * (25, 40, 64)` for `u = 0, 1, …`. Consecutive tails grow by a factor `> 3/2`,
which rules out every 2-cup. Two cap points in the same block of three stop the cap, so a cap
takes at most one point per block. Each block is one level of `bt j = (j + 2) / 3`, and that
count gives at most `k + 1` points.
-/

namespace GoldbachObservations.TwoCupH2

/-- Block values `25, 40, 64` (ratio `8/5`). -/
def d : ℕ → ℕ
  | 0 => 25
  | 1 => 40
  | _ => 64

/-- Tails: `Y 0 = 0`, `Y (3u+1) = 25·16^u`, `Y (3u+2) = 40·16^u`, `Y (3u+3) = 64·16^u`. -/
def Y : ℕ → ℕ
  | 0 => 0
  | j + 1 => 16 ^ (j / 3) * d (j % 3)

lemma Y1 (u : ℕ) : Y (3 * u + 1) = 25 * 16 ^ u := by
  simp only [Y]
  rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_mod_right]
  simp [d, mul_comm]

lemma Y2 (u : ℕ) : Y (3 * u + 2) = 40 * 16 ^ u := by
  show 16 ^ ((3 * u + 1) / 3) * d ((3 * u + 1) % 3) = _
  rw [show (3 * u + 1) / 3 = u by omega, show (3 * u + 1) % 3 = 1 by omega]
  simp [d, mul_comm]

lemma Y3 (u : ℕ) : Y (3 * u + 3) = 64 * 16 ^ u := by
  show 16 ^ ((3 * u + 2) / 3) * d ((3 * u + 2) % 3) = _
  rw [show (3 * u + 2) / 3 = u by omega, show (3 * u + 2) % 3 = 2 by omega]
  simp [d, mul_comm]

lemma Y0' (u : ℕ) : 16 * Y (3 * u) ≤ 64 * 16 ^ u := by
  cases u with
  | zero => simp [Y]
  | succ w =>
    rw [show 3 * (w + 1) = 3 * w + 3 by ring, Y3, pow_succ]
    nlinarith [pow_pos (show (0 : ℕ) < 16 by norm_num) w]

lemma Y_succ_lt (j : ℕ) : Y j < Y (j + 1) := by
  obtain ⟨u, rfl | rfl | rfl⟩ : ∃ u, j = 3 * u ∨ j = 3 * u + 1 ∨ j = 3 * u + 2 := ⟨j / 3, by omega⟩
  · cases u with
    | zero => simp [Y, d]
    | succ w =>
      rw [show 3 * (w + 1) = 3 * w + 3 by ring, Y3, show 3 * w + 3 + 1 = 3 * (w + 1) + 1 by ring,
        Y1, pow_succ]
      nlinarith [pow_pos (show (0 : ℕ) < 16 by norm_num) w]
  · rw [Y1, show 3 * u + 1 + 1 = 3 * u + 2 by ring, Y2]
    nlinarith [pow_pos (show (0 : ℕ) < 16 by norm_num) u]
  · rw [Y2, show 3 * u + 2 + 1 = 3 * u + 3 by ring, Y3]
    nlinarith [pow_pos (show (0 : ℕ) < 16 by norm_num) u]

lemma Y_strictMono : StrictMono Y := strictMono_nat_of_lt_succ Y_succ_lt

lemma Y_mono {a b : ℕ} (h : a ≤ b) : Y a ≤ Y b := Y_strictMono.monotone h

/-- Consecutive tails grow by a factor `> 3/2`. -/
lemma Y_ratio (j : ℕ) : 3 * Y j < 2 * Y (j + 1) := by
  obtain ⟨u, rfl | rfl | rfl⟩ : ∃ u, j = 3 * u ∨ j = 3 * u + 1 ∨ j = 3 * u + 2 := ⟨j / 3, by omega⟩
  · cases u with
    | zero => simp [Y, d]
    | succ w =>
      rw [show 3 * (w + 1) = 3 * w + 3 by ring, Y3, show 3 * w + 3 + 1 = 3 * (w + 1) + 1 by ring,
        Y1, pow_succ]
      nlinarith [pow_pos (show (0 : ℕ) < 16 by norm_num) w]
  · rw [Y1, show 3 * u + 1 + 1 = 3 * u + 2 by ring, Y2]
    nlinarith [pow_pos (show (0 : ℕ) < 16 by norm_num) u]
  · rw [Y2, show 3 * u + 2 + 1 = 3 * u + 3 by ring, Y3]
    nlinarith [pow_pos (show (0 : ℕ) < 16 by norm_num) u]

/-- Block index of a tail: `0 ↦ 0`, `1,2,3 ↦ 1`, `4,5,6 ↦ 2`, … -/
def bt (j : ℕ) : ℕ := (j + 2) / 3

/-- Two cap points in one block stop the cap: a cap triple of tails `A > B > C` has `A` in a
higher block than `B`. -/
lemma cap_block {A B C : ℕ} (hAB : B < A) (hBC : C < B)
    (h : 2 * ((Y B : ℝ) - Y C) ≤ (Y A : ℝ) - Y B) : bt B < bt A := by
  by_contra hcon
  push Not at hcon
  unfold bt at hcon
  have hp := pow_pos (show (0 : ℝ) < 16 by norm_num)
  obtain ⟨u, rfl | rfl | rfl⟩ : ∃ u, B = 3 * u + 1 ∨ B = 3 * u + 2 ∨ B = 3 * u + 3 := by
    refine ⟨(B - 1) / 3, by omega⟩
  · have hA : Y A ≤ Y (3 * u + 3) := Y_mono (by omega)
    have hC : Y C ≤ Y (3 * u) := Y_mono (by omega)
    have h0 := Y0' u
    rw [Y3] at hA; rw [Y1] at h
    have hA' : (Y A : ℝ) ≤ 64 * 16 ^ u := by exact_mod_cast hA
    have h0' : 16 * (Y (3 * u) : ℝ) ≤ 64 * 16 ^ u := by exact_mod_cast h0
    have hC' : (Y C : ℝ) ≤ Y (3 * u) := by exact_mod_cast hC
    push_cast at h
    nlinarith [hp u]
  · have hA : Y A ≤ Y (3 * u + 3) := Y_mono (by omega)
    have hC : Y C ≤ Y (3 * u + 1) := Y_mono (by omega)
    rw [Y3] at hA; rw [Y1] at hC; rw [Y2] at h
    have hA' : (Y A : ℝ) ≤ 64 * 16 ^ u := by exact_mod_cast hA
    have hC' : (Y C : ℝ) ≤ 25 * 16 ^ u := by exact_mod_cast hC
    push_cast at h
    nlinarith [hp u]
  · omega

/-- The construction: `3k + 1` points `X k 0 < ⋯ < X k (3k)`, `X k i = -Y (3k - i)`. -/
noncomputable def X (k i : ℕ) : ℝ := -(Y (3 * k - i) : ℝ)

theorem X_strictMono (k : ℕ) : ∀ i, i < 3 * k → X k i < X k (i + 1) := by
  intro i hi
  unfold X
  have := Y_succ_lt (3 * k - (i + 1))
  rw [show 3 * k - (i + 1) + 1 = 3 * k - i by omega] at this
  have : (Y (3 * k - (i + 1)) : ℝ) < Y (3 * k - i) := by exact_mod_cast this
  linarith

/-- No 3-point 2-cup (not even with `≤`). -/
theorem X_no_cup (k : ℕ) :
    ∀ i j l, i < j → j < l → l ≤ 3 * k → X k l - X k j < 2 * (X k j - X k i) := by
  intro i j l hij hjl hl
  unfold X
  set B := 3 * k - j
  have hr := Y_ratio B
  have hA : Y (B + 1) ≤ Y (3 * k - i) := Y_mono (by omega)
  have hr' : 3 * (Y B : ℝ) < 2 * Y (B + 1) := by exact_mod_cast hr
  have hA' : (Y (B + 1) : ℝ) ≤ Y (3 * k - i) := by exact_mod_cast hA
  have hC : (0 : ℝ) ≤ Y (3 * k - l) := by positivity
  linarith

/-- No `(k+2)`-point 2-cap: every 2-cap chosen from the points has at most `k + 1` points. -/
theorem X_cap_le (k n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i + 1 < n → f i < f (i + 1))
    (hk : ∀ i, i < n → f i ≤ 3 * k) (hcap : Cap (X k ∘ f) n) : n ≤ k + 1 := by
  by_contra hn
  push Not at hn
  set T : ℕ → ℕ := fun i => 3 * k - f i with hT
  have hTlt : ∀ i, i + 1 < n → T (i + 1) < T i := by
    intro i hi
    have := hf i hi
    have := hk (i + 1) hi
    simp only [hT]; omega
  have step : ∀ i, i + 2 < n → bt (T (i + 1)) < bt (T i) := by
    intro i hi
    have h2 := hcap.2 i hi
    simp only [Function.comp, X] at h2
    exact cap_block (hTlt i (by omega)) (hTlt (i + 1) hi) (by
      simp only [hT]; linarith)
  have chain : ∀ i, i + 2 ≤ n → bt (T i) + i ≤ bt (T 0) := by
    intro i
    induction i with
    | zero => intro; simp
    | succ i ih =>
      intro hi
      have := step i (by omega)
      have := ih (by omega)
      omega
  have c := chain (n - 2) (by omega)
  have top : bt (T 0) ≤ k := by
    simp only [bt, hT]; omega
  have pos : 1 ≤ bt (T (n - 2)) := by
    have := hTlt (n - 2) (by omega)
    simp only [bt]; omega
  omega

/-- **Theorem H2 (exact).** For `l = k + 2 ≥ 3`, the `3l - 5 = 3k + 1` reals `X k 0 < ⋯ < X k (3k)`
contain no 3-point 2-cup and no `l`-point 2-cap. With `TwoCupH2.upper` (every `3l - 4` reals
contain one or the other), the threshold `3l - 4` is exact. -/
theorem lower (k : ℕ) :
    (∀ i, i < 3 * k → X k i < X k (i + 1)) ∧
    (∀ i j l, i < j → j < l → l ≤ 3 * k → ¬ (2 * (X k j - X k i) ≤ X k l - X k j)) ∧
    (∀ f : ℕ → ℕ, (∀ i, i + 1 < k + 2 → f i < f (i + 1)) → (∀ i, i < k + 2 → f i ≤ 3 * k) →
      ¬ Cap (X k ∘ f) (k + 2)) := by
  refine ⟨X_strictMono k, fun i j l h1 h2 h3 h => ?_, fun f hf hk hc => ?_⟩
  · have := X_no_cup k i j l h1 h2 h3; linarith
  · have := X_cap_le k (k + 2) f hf hk hc; omega

end GoldbachObservations.TwoCupH2
