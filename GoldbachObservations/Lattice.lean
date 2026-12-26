import Mathlib

/-!
# Fermat lattice (Goldbach.ods): easy-tier theorems from the v19 pilot (26 Dec 2026)

A cell `(a, b)` of the Fermat lattice with `0 < b < a` carries `p = a - b` and `q = a + b`;
it is a *pp cell* when both are prime. Column `a` holds the Goldbach pairs of `2a`.

Sections:
1. Cone order and the pp-cell poset (seats O2, P2): chains meet a column at most once,
   antichains meet a row at most once, and the pp set is a shifted Young diagram.
   Nothing here uses primality: it holds for any strictly increasing sequence.
2. Farey forest (seats O5, P3): a pp cell has at most one linked cell in a lower column.
3. Value classes mod 72 / 36 / 24 / 12 (seats O13, P7).
4. Dilation theorem, full form with the exact exception set (seats O1, P5).
5. Mod-3 rigidity (seat P5, Theorem B): half of OEIS A343974.
6. Slide graph: crossing lemma and the chord lemma (seats O7, P5).
-/

namespace GoldbachObservations.Lattice

/-! ## 1. Cone order and the shifted Young diagram -/

/-- The lattice order `a ≤ a', b ≤ b'` is the *cone* order in `(p, q) = (a - b, a + b)`. -/
theorem cone_order (a b a' b' : ℤ) :
    (a ≤ a' ∧ b ≤ b') ↔ |(a' - b') - (a - b)| ≤ (a' + b') - (a + b) := by
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- Cone order on cells written as `(p, q)`. -/
def ConeLE (c c' : ℤ × ℤ) : Prop := |c'.1 - c.1| ≤ c'.2 - c.2

/-- Two comparable cells in the same column `q` are equal: a chain meets a column at most once. -/
theorem coneLE_same_column {c c' : ℤ × ℤ} (h : ConeLE c c') (hq : c.2 = c'.2) : c = c' := by
  unfold ConeLE at h
  rw [hq, sub_self] at h
  have : c'.1 - c.1 = 0 := abs_nonpos_iff.mp h
  exact Prod.ext (by linarith) hq

/-- Two cells in the same row `p` are comparable: an antichain meets a row at most once. -/
theorem coneLE_same_row {c c' : ℤ × ℤ} (hp : c.1 = c'.1) (hq : c.2 ≤ c'.2) : ConeLE c c' := by
  unfold ConeLE
  rw [hp, sub_self, abs_zero]
  linarith

/-- A chain (pairwise comparable finite set of cells) has at most as many cells as there
are columns it lives in. -/
theorem chain_card_le_columns (S : Finset (ℤ × ℤ))
    (hS : ∀ c ∈ S, ∀ c' ∈ S, ConeLE c c' ∨ ConeLE c' c) (Q : Finset ℤ)
    (hQ : ∀ c ∈ S, c.2 ∈ Q) : S.card ≤ Q.card := by
  apply Finset.card_le_card_of_injOn Prod.snd (fun c hc => hQ c hc)
  intro c hc c' hc' heq
  rcases hS c hc c' hc' with h | h
  · exact coneLE_same_column h heq
  · exact (coneLE_same_column h heq.symm).symm

/-- An antichain (pairwise incomparable distinct cells) has at most as many cells as there
are rows it lives in. -/
theorem antichain_card_le_rows (S : Finset (ℤ × ℤ))
    (hS : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → ¬ ConeLE c c') (P : Finset ℤ)
    (hP : ∀ c ∈ S, c.1 ∈ P) : S.card ≤ P.card := by
  apply Finset.card_le_card_of_injOn Prod.fst (fun c hc => hP c hc)
  intro c hc c' hc' heq
  by_contra hne
  rcases le_total c.2 c'.2 with h | h
  · exact hS c hc c' hc' hne (coneLE_same_row heq h)
  · exact hS c' hc' c hc (Ne.symm hne) (coneLE_same_row heq.symm h)

section Shifted

variable {q : ℕ → ℕ} (A : ℕ)

/-- Cell `(i, j)` of the pp diagram cut off at `2A`: indices into an increasing sequence `q`
(the odd primes in the application), `i < j` and `q i + q j ≤ 2A`. -/
def Cell (q : ℕ → ℕ) (A i j : ℕ) : Prop := i < j ∧ q i + q j ≤ 2 * A

instance (q : ℕ → ℕ) (A i j : ℕ) : Decidable (Cell q A i j) := by
  unfold Cell; infer_instance

/-- Rows are intervals starting just right of the diagonal. -/
theorem row_interval (hq : StrictMono q) {i j j' : ℕ} (h : Cell q A i j) (h1 : i < j')
    (h2 : j' ≤ j) : Cell q A i j' :=
  ⟨h1, le_trans (by have := hq.monotone h2; omega) h.2⟩

/-- Columns are initial segments of rows. -/
theorem column_initial (hq : StrictMono q) {i i' j : ℕ} (h : Cell q A i j) (h1 : i' ≤ i) :
    Cell q A i' j :=
  ⟨lt_of_le_of_lt h1 h.1, le_trans (by have := hq.monotone h1; omega) h.2⟩

/-- Row `i` of the diagram, restricted to columns `< n`. -/
def row (q : ℕ → ℕ) (A n i : ℕ) : Finset ℕ := (Finset.range n).filter (Cell q A i)

/-- Shifted shape: every non-empty row is strictly shorter than the row above it. -/
theorem row_card_strict (hq : StrictMono q) {n i : ℕ} (hne : (row q A n (i + 1)).Nonempty) :
    (row q A n (i + 1)).card < (row q A n i).card := by
  apply Finset.card_lt_card
  obtain ⟨j, hj⟩ := hne
  simp only [row, Finset.mem_filter, Finset.mem_range] at hj
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i + 1, ?_, ?_⟩
    · simp only [row, Finset.mem_filter, Finset.mem_range]
      refine ⟨by have := hj.2.1; omega, ?_⟩
      exact row_interval A hq (column_initial A hq hj.2 (Nat.le_succ i)) (by omega)
        (by have := hj.2.1; omega)
    · simp [row, Cell]
  · intro j hj
    simp only [row, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1, column_initial A hq hj.2 (Nat.le_succ i)⟩

end Shifted

/-! ## 2. Farey forest -/

/-- A pp cell `(a, b)` (with `0 < b < a`, `a - b` and `a + b` prime) has coprime coordinates. -/
theorem pp_coprime {a b : ℕ} (hb : 0 < b) (hab : b < a) (hq : (a + b).Prime) :
    Nat.Coprime a b := by
  have hg : Nat.gcd a b ∣ a + b := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  rcases hq.eq_one_or_self_of_dvd _ hg with h | h
  · exact h
  · have : Nat.gcd a b ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
    omega

/-- **Farey forest.** Fix `(a, b)` with `gcd(a, b) = 1` and `a + b` odd. Among cells `(x, y)`
in lower columns `0 < x < a` with odd coordinate sum, at most one satisfies `|a y - x b| = 1`.
So every pp cell has at most one linked pp cell in a lower column, and the link graph
is a forest. -/
theorem farey_unique_parent {a b x y x' y' : ℤ} (hcop : IsCoprime a b) (hodd : (a + b) % 2 = 1)
    (hx : 0 < x) (hxa : x < a) (hx' : 0 < x') (hx'a : x' < a)
    (h : |a * y - x * b| = 1) (h' : |a * y' - x' * b| = 1)
    (ho : (x + y) % 2 = 1) (ho' : (x' + y') % 2 = 1) : x = x' ∧ y = y' := by
  have ha : 0 < a := by linarith
  rcases (abs_eq (zero_le_one)).mp h with e | e <;>
  rcases (abs_eq (zero_le_one)).mp h' with e' | e'
  rotate_left
  -- opposite signs: x + x' = a and y + y' = b, contradicting parity
  · have hd : a ∣ b * (x + x') := ⟨y + y', by linarith⟩
    obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_left hd
    have hc1 : c = 1 := by
      have h1 : 0 < a * c := by linarith
      have h2 : a * c < a * 2 := by linarith
      have : 0 < c := pos_of_mul_pos_right h1 ha.le
      have : c < 2 := lt_of_mul_lt_mul_left h2 ha.le
      omega
    subst hc1
    have hy : a * (y + y') = a * b := by linear_combination e + e' + b * hc
    have hy' : y + y' = b := mul_left_cancel₀ ha.ne' hy
    omega
  · have hd : a ∣ b * (x + x') := ⟨y + y', by linarith⟩
    obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_left hd
    have hc1 : c = 1 := by
      have h1 : 0 < a * c := by linarith
      have h2 : a * c < a * 2 := by linarith
      have : 0 < c := pos_of_mul_pos_right h1 ha.le
      have : c < 2 := lt_of_mul_lt_mul_left h2 ha.le
      omega
    subst hc1
    have hy : a * (y + y') = a * b := by linear_combination e + e' + b * hc
    have hy' : y + y' = b := mul_left_cancel₀ ha.ne' hy
    omega
  -- same sign: a ∣ x - x', so x = x' and then y = y'
  all_goals
    have hd : a ∣ b * (x - x') := ⟨y - y', by linarith⟩
    have hxx : x - x' = 0 :=
      Int.eq_zero_of_abs_lt_dvd (hcop.dvd_of_dvd_mul_left hd) (by rw [abs_lt]; constructor <;> linarith)
    have hyy : a * (y - y') = 0 := by linear_combination e - e' + b * hxx
    rcases mul_eq_zero.mp hyy with h0 | h0
    · omega
    · exact ⟨by linarith, by linarith⟩

/-- Two linked cells never share a column (`a ≥ 2`). -/
theorem farey_not_same_column {a b b' : ℤ} (ha : 2 ≤ a) (h : |a * b' - a * b| = 1) : False := by
  have : |a * (b' - b)| = 1 := by rw [mul_sub]; exact h
  rw [abs_mul, abs_of_pos (by linarith : (0:ℤ) < a)] at this
  rcases lt_trichotomy (b' - b) 0 with h0 | h0 | h0
  · have : |b' - b| ≥ 1 := by rw [abs_of_neg h0]; omega
    nlinarith
  · rw [h0] at this; simp at this
  · have : |b' - b| ≥ 1 := by rw [abs_of_pos h0]; omega
    nlinarith

/-! ## 3. Value classes mod 72 / 36 / 24 / 12 -/

theorem prime_mod_two {n : ℕ} (hn : n.Prime) (h : 2 < n) : n % 2 = 1 :=
  Nat.odd_iff.mp (hn.odd_of_ne_two (by omega))

theorem prime_mod_three {n : ℕ} (hn : n.Prime) (h : 3 < n) : n % 3 ≠ 0 := by
  intro h0
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hn).mp (Nat.dvd_of_mod_eq_zero h0)
  omega

/-- **Value classes.** For a pp cell `(a, b)` with both primes `> 3`, the value
`v = a² - b²` lies in one residue class per column, fixed by `a mod 6`:
`b² ≡ 9 (mod 72)`, `b² ≡ 0 (mod 36)`, `b² ≡ 1 (mod 24)` or `b² ≡ 4 (mod 12)`. -/
theorem value_class {a b : ℕ} (hab : b < a) (hp : (a - b).Prime) (hq : (a + b).Prime)
    (hp3 : 3 < a - b) :
    (a % 2 = 0 → a % 3 ≠ 0 → b ^ 2 % 72 = 9) ∧
    (a % 2 = 1 → a % 3 ≠ 0 → b ^ 2 % 36 = 0) ∧
    (a % 2 = 0 → a % 3 = 0 → b ^ 2 % 24 = 1) ∧
    (a % 2 = 1 → a % 3 = 0 → b ^ 2 % 12 = 4) := by
  have p2 := prime_mod_two hp (by omega)
  have p3 := prime_mod_three hp hp3
  have q2 := prime_mod_two hq (by omega)
  have q3 := prime_mod_three hq (by omega)
  have hp3' : (a - b) % 3 = 1 ∨ (a - b) % 3 = 2 := by omega
  have hq3' : (a + b) % 3 = 1 ∨ (a + b) % 3 = 2 := by omega
  have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have h72 : b % 72 < 72 := Nat.mod_lt _ (by norm_num)
  have h36 : b % 36 < 36 := Nat.mod_lt _ (by norm_num)
  have h24 : b % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have h12 : b % 12 < 12 := Nat.mod_lt _ (by norm_num)
  refine ⟨fun h2 h3 => ?_, fun h2 h3 => ?_, fun h2 h3 => ?_, fun h2 h3 => ?_⟩
  · have hb : b % 72 % 6 = 3 := by omega
    rw [Nat.pow_mod]
    generalize b % 72 = r at hb h72 ⊢
    interval_cases r <;> simp_all
  · have hb : b % 36 % 6 = 0 := by omega
    rw [Nat.pow_mod]
    generalize b % 36 = r at hb h36 ⊢
    interval_cases r <;> simp_all
  · have hb : b % 24 % 2 = 1 ∧ b % 24 % 3 ≠ 0 := by omega
    rw [Nat.pow_mod]
    generalize b % 24 = r at hb h24 ⊢
    interval_cases r <;> simp_all
  · have hb : b % 12 % 2 = 0 ∧ b % 12 % 3 ≠ 0 := by omega
    rw [Nat.pow_mod]
    generalize b % 12 = r at hb h12 ⊢
    interval_cases r <;> simp_all

/-! ## 4. Dilation theorem (full form) -/

/-- If `l` divides a number whose absolute value is prime, that number is `±l`. -/
theorem eq_of_dvd_prime {l : ℕ} {z : ℤ} (hl : l.Prime) (hz : z.natAbs.Prime) (h : (l : ℤ) ∣ z) :
    z.natAbs = l :=
  ((Nat.prime_dvd_prime_iff_eq hl hz).mp (Int.natCast_dvd.mp h)).symm

/-- **Dilation theorem, sharp form.** Suppose the cells `(j a, b)`, `1 ≤ j ≤ m`, are all pp,
written as: `|b + j a|` is prime for every `0 < |j| ≤ m`. Let `l ≤ 2m + 1` be a prime that is
*not* one of these `2m` primes. Then `l` does not divide both `a` and `b`; if `l ≤ m` then
`l ∣ a`; and if `l ∤ a` then `l ∣ b`. So `l ∣ a` for `l ≤ m`, and `l` divides exactly one of
`a, b` for `m < l ≤ 2m + 1`. -/
theorem dilation_full {a b : ℤ} {m l : ℕ} (hm : 1 ≤ m) (hl : l.Prime) (hlm : l ≤ 2 * m + 1)
    (hT : ∀ j : ℤ, j ≠ 0 → |j| ≤ m → (b + j * a).natAbs.Prime)
    (hnot : ∀ j : ℤ, j ≠ 0 → |j| ≤ m → (b + j * a).natAbs ≠ l) :
    ¬ ((l : ℤ) ∣ a ∧ (l : ℤ) ∣ b) ∧ (l ≤ m → (l : ℤ) ∣ a) ∧ (¬ (l : ℤ) ∣ a → (l : ℤ) ∣ b) := by
  have key : ∀ j : ℤ, j ≠ 0 → |j| ≤ m → ¬ (l : ℤ) ∣ b + j * a := fun j hj hjm hd =>
    hnot j hj hjm (eq_of_dvd_prime hl (hT j hj hjm) hd)
  have := Fact.mk hl
  have hl1 : (1 : ℤ) < l := by exact_mod_cast hl.one_lt
  -- the residue r with l ∣ b + r a, when l ∤ a
  have resid : ¬ (l : ℤ) ∣ a → ∃ r : ℕ, r < l ∧ ∀ j : ℤ, (l : ℤ) ∣ j - r → (l : ℤ) ∣ b + j * a := by
    intro hna
    have ha0 : (a : ZMod l) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨((-(b : ZMod l)) * (a : ZMod l)⁻¹).val, ZMod.val_lt _, fun j hj => ?_⟩
    have h1 : (l : ℤ) ∣ b + (((-(b : ZMod l)) * (a : ZMod l)⁻¹).val : ℤ) * a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      field_simp
      ring
    have : b + j * a = (b + (((-(b : ZMod l)) * (a : ZMod l)⁻¹).val : ℤ) * a)
        + (j - (((-(b : ZMod l)) * (a : ZMod l)⁻¹).val : ℤ)) * a := by ring
    rw [this]
    exact dvd_add h1 (dvd_mul_of_dvd_left hj a)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ha, hb⟩
    apply key (-1) (by norm_num) (by simp; exact_mod_cast hm)
    have : b + -1 * a = b - a := by ring
    rw [this]; exact dvd_sub hb ha
  · intro hlm'
    by_contra hna
    obtain ⟨r, hr, hdiv⟩ := resid hna
    by_cases hr0 : r = 0
    · apply key l (by exact_mod_cast hl.ne_zero) (by rw [abs_of_pos (by omega)]; exact_mod_cast hlm')
      exact hdiv l (by rw [hr0]; simp)
    · apply key r (by exact_mod_cast hr0) (by rw [abs_of_nonneg (by omega)]; exact_mod_cast (by omega : r ≤ m))
      exact hdiv r (by simp)
  · intro hna
    obtain ⟨r, hr, hdiv⟩ := resid hna
    by_cases hrm : r ≤ m
    · by_cases hr0 : r = 0
      · have := hdiv 0 (by rw [hr0]; simp)
        simpa using this
      · exact absurd (hdiv r (by simp)) (key r (by exact_mod_cast hr0)
          (by rw [abs_of_nonneg (by omega)]; exact_mod_cast hrm))
    · exfalso
      apply key ((r : ℤ) - l) (by omega)
        (by rw [abs_of_neg (by omega)]; omega)
      exact hdiv _ (by simp)

/-- When `a - b > 2m + 1`, none of the `2m` primes `|b + j a|` is `≤ 2m + 1`, so
`dilation_full` applies to every prime `l ≤ 2m + 1`. The exception set is exactly the cells
with `a - b ≤ 2m + 1`. -/
theorem dilation_primes_large {a b : ℤ} {m : ℕ} (hb : 0 ≤ b) (hab : (2 * m + 1 : ℤ) < a - b)
    (j : ℤ) (hj : j ≠ 0) : 2 * m + 1 < (b + j * a).natAbs := by
  have ha : 0 < a := by linarith
  rcases lt_or_gt_of_ne hj with h | h
  · have : b + j * a ≤ b - a := by nlinarith
    omega
  · have : a ≤ b + j * a := by nlinarith
    omega

/-- At the exceptional cells, `p = a - b ≤ 2m + 1` divides neither `a` nor `b`
(for `0 < b`, `a ± b` prime). -/
theorem dilation_exception {a b : ℕ} (hb : 0 < b) (hab : b < a) (hp : (a - b).Prime)
    (hq : (a + b).Prime) : ¬ (a - b) ∣ a ∧ ¬ (a - b) ∣ b := by
  have hp1 := hp.one_lt
  constructor
  · intro h
    have hbd : (a - b) ∣ b := by
      have := Nat.dvd_sub h (dvd_refl (a - b)); rwa [Nat.sub_sub_self hab.le] at this
    have hd : (a - b) ∣ a + b := Nat.dvd_add h hbd
    rcases hq.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
  · intro h
    have had : (a - b) ∣ a := by
      have := Nat.dvd_add h (dvd_refl (a - b)); rwa [Nat.add_sub_cancel' hab.le] at this
    have hd : (a - b) ∣ a + b := Nat.dvd_add had h
    rcases hq.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega

/-! ## 5. Mod-3 rigidity -/

theorem prime_of_mod_three_zero {n : ℕ} (hn : n.Prime) (h : n % 3 = 0) : n = 3 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hn).mp (Nat.dvd_of_mod_eq_zero h)).symm

/-- **Mod-3 rigidity (Theorem B).** If `3 ∤ k`, `k ≥ 1` and `a ≡ k (mod 3)`, a prime `s` that is
a summand of both `2a` and `2a + 2k` is `3` or `2a - 3`. -/
theorem mod_three_rigidity {a k s : ℕ} (hk : 1 ≤ k) (hk3 : k % 3 ≠ 0) (hak : a % 3 = k % 3)
    (hs : s.Prime) (hs2 : s < 2 * a) (hu : (2 * a - s).Prime) (hw : (2 * a + 2 * k - s).Prime) :
    s = 3 ∨ s = 2 * a - 3 := by
  have hu2 := hu.two_le
  have hk' : k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hs' : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  have : s % 3 = 0 ∨ (2 * a - s) % 3 = 0 ∨ (2 * a + 2 * k - s) % 3 = 0 := by omega
  rcases this with h | h | h
  · exact Or.inl (prime_of_mod_three_zero hs h)
  · have := prime_of_mod_three_zero hu h; omega
  · have := prime_of_mod_three_zero hw h; omega

/-- Consequence for OEIS A343974 (case `k = 1`): for `n = 2a ≡ 2 (mod 6)`, the only primes that can
be summands of both `n` and `n + 2` are `3` and `n - 3`. -/
theorem a343974_half {a s : ℕ} (ha : a % 3 = 1) (hs : s.Prime) (hs2 : s < 2 * a)
    (hu : (2 * a - s).Prime) (hw : (2 * a + 2 - s).Prime) : s = 3 ∨ s = 2 * a - 3 :=
  mod_three_rigidity (k := 1) le_rfl (by norm_num) (by omega) hs hs2 hu hw

/-! ## 6. Slide graph -/

/-- A cell of the window `[L, R)` on any set of integers: two distinct numbers with sum in `[L, R)`. -/
def WCell (L R u v : ℤ) : Prop := u ≠ v ∧ L ≤ u + v ∧ u + v < R

/-- **Crossing lemma.** Two crossing cells `p < p'`, `q < q'` are joined through the cell `(p', q)`. -/
theorem crossing {L R p q p' q' : ℤ} (h : WCell L R p q) (h' : WCell L R p' q') (hp : p < p')
    (hq : q < q') (hne : p' ≠ q) : WCell L R p' q :=
  ⟨hne, by linarith [h.2.1], by linarith [h'.2.2]⟩

/-- **Chord lemma.** If `m ~ x`, `m ~ y`, `x < y`, `y ~ z`, `z > m` and `z ≠ x`, then `x ~ z`.
In a cycle through at least 5 numbers, with `m` its least vertex, this gives a chord; so the
sum graph of any window has no chordless cycle of length `≥ 5`. No primality is used. -/
theorem chord {L R m x y z : ℤ} (hmx : WCell L R m x) (hxy : x < y) (hyz : WCell L R y z)
    (hzm : m < z) (hzx : z ≠ x) : WCell L R x z :=
  ⟨hzx.symm, by linarith [hmx.2.1], by linarith [hyz.2.2]⟩

end GoldbachObservations.Lattice
