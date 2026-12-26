import Mathlib

/-! V19b (run_1226b, seat G3): combination-triangle facts for an ARBITRARY strictly
increasing sequence `p : ℕ → ℕ` (no primality used).  `T d i = p i + p (i + d)` is the
entry in sheet row `d+2`, column `i` of GoldbachCombo.ods when `p` enumerates odd primes. -/

namespace V19b

/-- Triangle entry: row `d` (index difference), column `i`. -/
def T (p : ℕ → ℕ) (d i : ℕ) : ℕ := p i + p (i + d)

/-- (a1) interlacing, left half: `T(d,i) < T(d+1,i)`. -/
theorem interlace_left {p : ℕ → ℕ} (hp : StrictMono p) (d i : ℕ) :
    T p d i < T p (d + 1) i := by
  unfold T
  have : p (i + d) < p (i + (d + 1)) := hp (by omega)
  omega

/-- (a2) interlacing, right half: `T(d+1,i) < T(d,i+1)`. -/
theorem interlace_right {p : ℕ → ℕ} (hp : StrictMono p) (d i : ℕ) :
    T p (d + 1) i < T p d (i + 1) := by
  unfold T
  have h1 : p i < p (i + 1) := hp (by omega)
  have h2 : i + (d + 1) = i + 1 + d := by omega
  rw [h2]
  omega

/-- (a) full interlacing `T(d,i) < T(d+1,i) < T(d,i+1)`. -/
theorem interlace {p : ℕ → ℕ} (hp : StrictMono p) (d i : ℕ) :
    T p d i < T p (d + 1) i ∧ T p (d + 1) i < T p d (i + 1) :=
  ⟨interlace_left hp d i, interlace_right hp d i⟩

/-- (b) 2x2 identity, written with `d = e + 1 ≥ 1`:
`T(d,i) + T(d,i+1) = T(d+1,i) + T(d-1,i+1)`.  (Holds for any `p`.) -/
theorem two_by_two (p : ℕ → ℕ) (e i : ℕ) :
    T p (e + 1) i + T p (e + 1) (i + 1) = T p (e + 2) i + T p e (i + 1) := by
  unfold T
  have h1 : i + 1 + (e + 1) = i + (e + 2) := by omega
  have h2 : i + 1 + e = i + (e + 1) := by omega
  rw [h1, h2]
  ring

/-- Slot count: number of columns `i < M` in row `d` with entry below `N`. -/
def slot (p : ℕ → ℕ) (M N d : ℕ) : ℕ :=
  ((Finset.range M).filter (fun i => T p d i < N)).card

/-- (c1) slot step law, upper half: `s(d+1) ≤ s(d)`. -/
theorem slot_succ_le {p : ℕ → ℕ} (hp : StrictMono p) (M N d : ℕ) :
    slot p M N (d + 1) ≤ slot p M N d := by
  unfold slot
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1, lt_trans (interlace_left hp d i) hi.2⟩

/-- (c2) slot step law, lower half: `s(d) ≤ s(d+1) + 1`. -/
theorem slot_le_succ_add_one {p : ℕ → ℕ} (hp : StrictMono p) (M N d : ℕ) :
    slot p M N d ≤ slot p M N (d + 1) + 1 := by
  unfold slot
  set A := (Finset.range M).filter (fun i => T p d i < N)
  set B := (Finset.range M).filter (fun i => T p (d + 1) i < N)
  have hsub : A ⊆ insert (0:ℕ) (B.image (fun j : ℕ => j + 1)) := by
    intro i hi
    simp only [A, Finset.mem_filter, Finset.mem_range] at hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · simp [h0]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨j, ?_, rfl⟩
      simp only [B, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, lt_trans (interlace_right hp d j) hi.2⟩
  calc A.card ≤ (insert (0:ℕ) (B.image (fun j : ℕ => j + 1))).card := Finset.card_le_card hsub
    _ ≤ (B.image (fun j : ℕ => j + 1)).card + 1 := Finset.card_insert_le _ _
    _ ≤ B.card + 1 := Nat.add_le_add_right Finset.card_image_le 1

/-- (c) slot step law: `s(d+1) ≤ s(d) ≤ s(d+1) + 1`, for every bound `M` and every `N`. -/
theorem slot_step {p : ℕ → ℕ} (hp : StrictMono p) (M N d : ℕ) :
    slot p M N (d + 1) ≤ slot p M N d ∧ slot p M N d ≤ slot p M N (d + 1) + 1 :=
  ⟨slot_succ_le hp M N d, slot_le_succ_add_one hp M N d⟩

/-- 3x3 contiguous block: rows `d, d+1, d+2`, columns `i, i+1, i+2` (integer-valued `q`). -/
def block (q : ℕ → ℤ) (d i : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun a b => q (i + b) + q (i + b + (d + a))

/-- (d) 3x3 determinant formula: with `s = i + d`, gaps `g k = q (s+k+1) - q (s+k)`,
top row `P = (q(i+b) + q(s+b))_b`, `G = (g0,g1,g2)`, `G' = (g1,g2,g3)`:
`det = P · (G × G')`. Holds for any `q : ℕ → ℤ`. -/
theorem block_det (q : ℕ → ℤ) (d i : ℕ) :
    let s := i + d
    let g : ℕ → ℤ := fun k => q (s + k + 1) - q (s + k)
    let P0 := q i + q s
    let P1 := q (i + 1) + q (s + 1)
    let P2 := q (i + 2) + q (s + 2)
    (block q d i).det =
      P0 * (g 1 * g 3 - g 2 * g 2) + P1 * (g 1 * g 2 - g 0 * g 3) + P2 * (g 0 * g 2 - g 1 * g 1) := by
  intro s g P0 P1 P2
  rw [Matrix.det_fin_three]
  simp only [block, g, P0, P1, P2, s, Fin.val_zero, Fin.val_one, Fin.val_two]
  have e1 : i + 0 + (d + 0) = i + d := by omega
  have e2 : i + 0 + (d + 1) = i + d + 0 + 1 := by omega
  have e3 : i + 0 + (d + 2) = i + d + 1 + 1 := by omega
  have e4 : i + 1 + (d + 0) = i + d + 1 := by omega
  have e5 : i + 1 + (d + 1) = i + d + 1 + 1 := by omega
  have e6 : i + 1 + (d + 2) = i + d + 2 + 1 := by omega
  have e7 : i + 2 + (d + 0) = i + d + 2 := by omega
  have e8 : i + 2 + (d + 1) = i + d + 2 + 1 := by omega
  have e9 : i + 2 + (d + 2) = i + d + 3 + 1 := by omega
  have f0 : i + d + 0 = i + d := by omega
  have f3 : i + d + 3 = i + d + 2 + 1 := by omega
  have f2 : i + d + 2 = i + d + 1 + 1 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, f0, f3]
  simp only [add_zero]
  ring

end V19b

#print axioms V19b.slot_step
#print axioms V19b.interlace
#print axioms V19b.two_by_two
#print axioms V19b.block_det
