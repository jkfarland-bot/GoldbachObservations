import Mathlib

/-!
# Six-hour v19.2 run: window decoding and index differences (Z2, P1)

* **Z2 Theorem A.** In the combination triangle, `d + 1` consecutive entries of row `d + 2`
  (the sums `p_i + p_(i+d)`) determine the window of `2d + 1` terms, even against decodings by
  any increasing elements of the set (not assumed consecutive). Order-only: holds for any strictly
  increasing enumeration `p` of a set `S`.
* **P1 Lemma 1.** If `p` has gaps `≥ 2`, `p_a + p_(a+d) = N < N' = p_a' + p_(a'+d)` forces
  `a < a'` and `N' - N ≥ 4 (a' - a)`.
* **P1 Lemma 3 (via Corollary 2).** The index-difference set `D(N)` together with the least lower
  index of a partition of `N` determines `N`.
* **P1 Theorem 4 (a).** The rule R2 ("`D` determines `N` except `{8,12}`, `{24,30}`") implies at
  most one Goldbach exception (abstract form).
-/

namespace GoldbachObservations.SixHourDecode

/-! ## Z2 Theorem A -/

section Decode

variable {p x : ℕ → ℤ}

/-- Sign monotonicity, positive case: if `x_j > p_j` and `x_j < x_(j+1)` are values of `p`, then
`x_(j+1) > p_(j+1)` (otherwise `x_j` would be a value strictly between `p_j` and `p_(j+1)`). -/
theorem pos_step (hp : StrictMono p) {j : ℕ} (hxj : x j < x (j + 1))
    (hm : ∃ k, x j = p k) (hm' : ∃ k, x (j + 1) = p k) (h : p j < x j) : p (j + 1) < x (j + 1) := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨k, hk⟩ := hm'
  rw [hm] at h hxj
  rw [hk] at hxj ⊢
  have h1 : j < m := hp.lt_iff_lt.1 h
  have h2 : m < k := hp.lt_iff_lt.1 hxj
  exact hp (by omega)

/-- Sign monotonicity, nonnegative case. -/
theorem nonneg_step (hp : StrictMono p) {j : ℕ} (hxj : x j < x (j + 1))
    (hm : ∃ k, x j = p k) (hm' : ∃ k, x (j + 1) = p k) (h : p j ≤ x j) :
    p (j + 1) ≤ x (j + 1) := by
  rcases h.lt_or_eq with h | h
  · exact (pos_step hp hxj hm hm' h).le
  · obtain ⟨k, hk⟩ := hm'
    rw [hk] at hxj ⊢
    rw [← h] at hxj
    exact hp.monotone (by have := hp.lt_iff_lt.1 hxj; omega)

/-- Window hypotheses: `x` is increasing on `[j0, j0 + n]` with values in the range of `p`. -/
structure Window (p x : ℕ → ℤ) (j0 n : ℕ) : Prop where
  inc : ∀ i, j0 ≤ i → i < j0 + n → x i < x (i + 1)
  mem : ∀ i, j0 ≤ i → i ≤ j0 + n → ∃ k, x i = p k

theorem pos_prop (hp : StrictMono p) {j0 n : ℕ} (hw : Window p x j0 n) {a : ℕ} (ha : j0 ≤ a)
    (h : p a < x a) : ∀ b, a ≤ b → b ≤ j0 + n → p b < x b := by
  intro b hab hb
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b hab ih =>
    exact pos_step hp (hw.inc b (by omega) (by omega)) (hw.mem b (by omega) (by omega))
      (hw.mem (b + 1) (by omega) hb) (ih (by omega))

theorem nonneg_prop (hp : StrictMono p) {j0 n : ℕ} (hw : Window p x j0 n) {a : ℕ} (ha : j0 ≤ a)
    (h : p a ≤ x a) : ∀ b, a ≤ b → b ≤ j0 + n → p b ≤ x b := by
  intro b hab hb
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b hab ih =>
    exact nonneg_step hp (hw.inc b (by omega) (by omega)) (hw.mem b (by omega) (by omega))
      (hw.mem (b + 1) (by omega) hb) (ih (by omega))

/-- **Z2 Theorem A.** If `x` is increasing on the window `[j0, j0 + 2d]` with values in the range
of the strictly increasing `p`, and `x_i + x_(i+d) = p_i + p_(i+d)` for the `d + 1` row entries
`i ∈ [j0, j0 + d]`, then `x = p` on the whole window. -/
theorem window_decoding (hp : StrictMono p) {j0 d : ℕ} (hw : Window p x j0 (2 * d))
    (hrow : ∀ i, j0 ≤ i → i ≤ j0 + d → x i + x (i + d) = p i + p (i + d)) :
    ∀ i, j0 ≤ i → i ≤ j0 + 2 * d → x i = p i := by
  have hfirst : x j0 = p j0 := by
    rcases lt_trichotomy (x j0) (p j0) with h | h | h
    · exfalso
      have r0 := hrow j0 le_rfl (by omega)
      have hd : p (j0 + d) < x (j0 + d) := by linarith
      have hpos := pos_prop hp hw (by omega) hd (j0 + d + d) (by omega) (by omega)
      have r1 := hrow (j0 + d) (by omega) le_rfl
      linarith
    · exact h
    · exfalso
      have r0 := hrow j0 le_rfl (by omega)
      have hpos := pos_prop hp hw le_rfl h (j0 + d) (by omega) (by omega)
      linarith
  have hnn := nonneg_prop hp hw le_rfl hfirst.ge
  intro i hi hi'
  by_cases hid : i ≤ j0 + d
  · have r := hrow i hi hid
    have h1 := hnn i hi hi'
    have h2 := hnn (i + d) (by omega) (by omega)
    linarith
  · have r := hrow (i - d) (by omega) (by omega)
    have e : i - d + d = i := by omega
    rw [e] at r
    have h1 := hnn (i - d) (by omega) (by omega)
    have h2 := hnn i hi hi'
    linarith

end Decode

/-! ## P1: index differences of Goldbach partitions -/

section IndexDifference

variable {p : ℕ → ℤ}

theorem gap_sum (hgap : ∀ n, p n + 2 ≤ p (n + 1)) (a s : ℕ) : p a + 2 * s ≤ p (a + s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have := hgap (a + s)
    rw [← add_assoc]
    push_cast
    linarith

/-- **P1 Lemma 1 (monotone shift).** For a sequence with gaps `≥ 2`, if
`p_a + p_(a+d) = N < N' = p_a' + p_(a'+d)`, then `a < a'` and `4 (a' - a) ≤ N' - N`. -/
theorem shift_lemma (hgap : ∀ n, p n + 2 ≤ p (n + 1)) {a a' d : ℕ} {N N' : ℤ}
    (hN : p a + p (a + d) = N) (hN' : p a' + p (a' + d) = N') (hlt : N < N') :
    a < a' ∧ 4 * ((a' : ℤ) - a) ≤ N' - N := by
  have hlt' : a < a' := by
    by_contra h
    replace h := not_lt.mp h
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := gap_sum hgap a' s
    have h2 := gap_sum hgap (a' + d) s
    have e : a' + s + d = a' + d + s := by omega
    rw [e] at hN
    linarith
  refine ⟨hlt', ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hlt'.le
  have h1 := gap_sum hgap a s
  have h2 := gap_sum hgap (a + d) s
  have e : a + s + d = a + d + s := by omega
  rw [e] at hN'
  push_cast
  linarith

/-- `d ∈ D(N)`: `N` has a partition `p_a + p_(a+d)` with index difference `d`. -/
def InD (p : ℕ → ℤ) (N : ℤ) (d : ℕ) : Prop := ∃ a, p a + p (a + d) = N

/-- **P1 Lemma 3 (via Corollary 2).** If `D(N) = D(N')` and `a0` is the least lower index of a
partition of `N` and of `N'`, then `N = N'`. -/
theorem D_and_least_index_determine (hgap : ∀ n, p n + 2 ≤ p (n + 1)) {N N' : ℤ} {a0 : ℕ}
    (hD : ∀ d, InD p N d ↔ InD p N' d)
    (h0 : ∃ d, p a0 + p (a0 + d) = N) (h0' : ∃ d, p a0 + p (a0 + d) = N')
    (hmin : ∀ a d, p a + p (a + d) = N → a0 ≤ a)
    (hmin' : ∀ a d, p a + p (a + d) = N' → a0 ≤ a) : N = N' := by
  rcases lt_trichotomy N N' with hlt | heq | hgt
  · exfalso
    obtain ⟨d, hd⟩ := h0'
    obtain ⟨a, ha⟩ := (hD d).2 ⟨a0, hd⟩
    have := (shift_lemma hgap ha hd hlt).1
    have := hmin a d ha
    omega
  · exact heq
  · exfalso
    obtain ⟨d, hd⟩ := h0
    obtain ⟨a, ha⟩ := (hD d).1 ⟨a0, hd⟩
    have := (shift_lemma hgap ha hd hgt).1
    have := hmin' a d ha
    omega

/-- **P1 Corollary 2 (b).** Two distinct `N < N'` with the same nonempty `D` differ by at
least 4. -/
theorem collision_gap (hgap : ∀ n, p n + 2 ≤ p (n + 1)) {N N' : ℤ} (hlt : N < N')
    (hD : ∀ d, InD p N d ↔ InD p N' d) (hne : ∃ d, InD p N d) : N + 4 ≤ N' := by
  obtain ⟨d, a, ha⟩ := hne
  obtain ⟨a', ha'⟩ := (hD d).1 ⟨a, ha⟩
  have h := shift_lemma hgap ha ha' hlt
  have : (1 : ℤ) ≤ (a' : ℤ) - a := by have := h.1; omega
  linarith [h.2]

end IndexDifference

/-- **P1 Theorem 4 (a), abstract form.** Let `D N` be the index-difference set of `N`. If `D`
separates even `N ≥ 6` except the pairs `{8, 12}` and `{24, 30}`, and these four have partitions,
then at most one even `N ≥ 6` has no partition. -/
theorem R2_at_most_one_exception (D : ℕ → Set ℕ)
    (hR2 : ∀ N N', 6 ≤ N → 6 ≤ N' → Even N → Even N' → D N = D N' →
      N = N' ∨ ({N, N'} : Set ℕ) = {8, 12} ∨ ({N, N'} : Set ℕ) = {24, 30})
    (h8 : (D 8).Nonempty) (h12 : (D 12).Nonempty) (h24 : (D 24).Nonempty)
    (h30 : (D 30).Nonempty) :
    {N | 6 ≤ N ∧ Even N ∧ D N = ∅}.Subsingleton := by
  rintro N ⟨hN, hNe, hND⟩ N' ⟨hN', hN'e, hN'D⟩
  have hmem : ∀ M, D M = ∅ → M ≠ 8 ∧ M ≠ 12 ∧ M ≠ 24 ∧ M ≠ 30 := by
    intro M hM
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp_all
  rcases hR2 N N' hN hN' hNe hN'e (hND.trans hN'D.symm) with h | h | h
  · exact h
  · exfalso
    have : N ∈ ({8, 12} : Set ℕ) := h ▸ Set.mem_insert N {N'}
    rcases this with rfl | rfl
    · exact (hmem 8 hND).1 rfl
    · exact (hmem 12 hND).2.1 rfl
  · exfalso
    have : N ∈ ({24, 30} : Set ℕ) := h ▸ Set.mem_insert N {N'}
    rcases this with rfl | rfl
    · exact (hmem 24 hND).2.2.1 rfl
    · exact (hmem 30 hND).2.2.2 rfl

end GoldbachObservations.SixHourDecode
