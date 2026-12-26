import GoldbachObservations.Harder

/-!
# More exact rules from the v19 runs (26 Dec 2026)

1. Farey links (seat P3, claims 3 and 4): linked cells lie in columns of opposite parity, and
   when no prime of the two cells is 3, both `Vd = (p - p')(q - q')` and `Vs = (p + p')(q + q')`
   are divisible by 24.
2. New sums at a stage (seat B5 (3)): `p_k + p_(k-j)` is an old sum iff a prefix of the last `j`
   gaps equals a disjoint suffix; `j = 1` is always new; an old `j = 2` sum forces a 3-term AP.
3. Product-order width (seat P2, criterion (C)): the exchange lemma.
4. Young growth (seat T7, I4): the cells of value `N` are addable corners of `λ(N - 2)`, and no two
   of them touch, not even diagonally.
-/

namespace GoldbachObservations.More

/-! ## 1. Farey links: parity and 24 -/

/-- **Claim 3.** Linked cells (`|ab' - a'b| = 1`, both coordinate sums odd) lie in columns
of opposite parity. -/
theorem farey_opposite_parity {a b a' b' : ℤ} (h : |a * b' - a' * b| = 1)
    (ho : (a + b) % 2 = 1) (ho' : (a' + b') % 2 = 1) : (a + a') % 2 = 1 := by
  have key : ∀ x y x' y' : ZMod 2, x + y = 1 → x' + y' = 1 →
      (x * y' - x' * y = 1 ∨ x * y' - x' * y = -1) → x + x' = 1 := by decide
  have hD : a * b' - a' * b = 1 ∨ a * b' - a' * b = -1 := by
    rcases abs_eq (zero_le_one) |>.mp h with h1 | h1 <;> simp [h1]
  have c1 : ((a + b : ℤ) : ZMod 2) = 1 := by
    have := ZMod.intCast_mod (a + b) 2
    push_cast at this ⊢
    rw [← this, ho]; rfl
  have c2 : ((a' + b' : ℤ) : ZMod 2) = 1 := by
    have := ZMod.intCast_mod (a' + b') 2
    push_cast at this ⊢
    rw [← this, ho']; rfl
  have hk := key a b a' b' (by exact_mod_cast c1) (by exact_mod_cast c2)
    (by rcases hD with h1 | h1
        · left; exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 2)) h1
        · right; have := congrArg (fun z : ℤ => (z : ZMod 2)) h1; push_cast at this; exact this)
  have : ((a + a' : ℤ) : ZMod 2) = 1 := by push_cast; exact hk
  have h2 := (ZMod.intCast_eq_intCast_iff' (a + a') 1 2).mp (by simpa using this)
  simpa using h2

theorem eight_dvd_sq_sub_sq {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) : 8 ∣ x ^ 2 - y ^ 2 := by
  have h8 : ∀ z : ℤ, z % 2 = 1 → z ^ 2 % 8 = 1 := by
    intro z hz
    have : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have := h8 x hx
  have := h8 y hy
  omega

/-- **Claim 4.** Let `(a, b)` and `(a', b')` be linked (`|ab' - a'b| = 1`) with odd coordinate
sums, and suppose none of `p = a - b`, `q = a + b`, `p' = a' - b'`, `q' = a' + b'` is divisible by 3
(true for primes other than 3). Then `24 ∣ Vd = (a-a')² - (b-b')² = (p - p')(q - q')` and
`24 ∣ Vs = (a+a')² - (b+b')² = (p + p')(q + q')`. -/
theorem farey_24 {a b a' b' : ℤ} (h : |a * b' - a' * b| = 1)
    (ho : (a + b) % 2 = 1) (ho' : (a' + b') % 2 = 1)
    (h1 : (a - b) % 3 ≠ 0) (h2 : (a + b) % 3 ≠ 0) (h3 : (a' - b') % 3 ≠ 0) (h4 : (a' + b') % 3 ≠ 0) :
    24 ∣ (a - a') ^ 2 - (b - b') ^ 2 ∧ 24 ∣ (a + a') ^ 2 - (b + b') ^ 2 := by
  have hpar := farey_opposite_parity h ho ho'
  -- mod 8
  have e1 : 8 ∣ (a - a') ^ 2 - (b - b') ^ 2 := eight_dvd_sq_sub_sq (by omega) (by omega)
  have e2 : 8 ∣ (a + a') ^ 2 - (b + b') ^ 2 := eight_dvd_sq_sub_sq (by omega) (by omega)
  -- mod 3, in the coordinates p, q, p', q'
  have key : ∀ p q p' q' : ZMod 3, p ≠ 0 → q ≠ 0 → p' ≠ 0 → q' ≠ 0 →
      (p * q' - p' * q = 2 ∨ p * q' - p' * q = -2) →
      (p - p') * (q - q') = 0 ∧ (p + p') * (q + q') = 0 := by decide
  have nz : ∀ z : ℤ, z % 3 ≠ 0 → (z : ZMod 3) ≠ 0 := by
    intro z hz h0
    exact hz (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp h0))
  have hD : (a - b) * (a' + b') - (a' - b') * (a + b) = 2 ∨
      (a - b) * (a' + b') - (a' - b') * (a + b) = -2 := by
    rcases abs_eq (zero_le_one) |>.mp h with h1 | h1
    · left; linear_combination 2 * h1
    · right; linear_combination 2 * h1
  have hk := key _ _ _ _ (nz _ h1) (nz _ h2) (nz _ h3) (nz _ h4) (by
    rcases hD with h5 | h5
    · left; have := congrArg (fun z : ℤ => (z : ZMod 3)) h5; push_cast at this ⊢; exact this
    · right; have := congrArg (fun z : ℤ => (z : ZMod 3)) h5; push_cast at this ⊢; exact this)
  have t1 : ((3 : ℕ) : ℤ) ∣ (a - a') ^ 2 - (b - b') ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := hk.1
    push_cast at this ⊢
    linear_combination this
  have t2 : ((3 : ℕ) : ℤ) ∣ (a + a') ^ 2 - (b + b') ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := hk.2
    push_cast at this ⊢
    linear_combination this
  push_cast at t1 t2
  constructor <;> omega

/-! ## 2. New sums at a stage -/

section Stage

variable {p : ℕ → ℕ}

/-- **New-sum criterion.** The sum `p_k + p_(k-j)` equals a sum `p_a + p_b` with
`a ≤ b < k` iff it does so with `k - j < a ≤ b < k`, i.e. iff the prefix `p_a - p_(k-j)` of the
last `j` gaps equals the disjoint suffix `p_k - p_b`. -/
theorem old_sum_iff (hp : StrictMono p) {k j : ℕ} :
    (∃ a b, a ≤ b ∧ b < k ∧ p k + p (k - j) = p a + p b) ↔
      (∃ a b, k - j < a ∧ a ≤ b ∧ b < k ∧ p a - p (k - j) = p k - p b) := by
  constructor
  · rintro ⟨a, b, hab, hbk, he⟩
    have h1 := hp hbk
    have h2 : p (k - j) < p a := by omega
    have h3 := hp.lt_iff_lt.mp h2
    exact ⟨a, b, h3, hab, hbk, by omega⟩
  · rintro ⟨a, b, h1, hab, hbk, he⟩
    have e1 := hp h1
    have e2 := hp hbk
    exact ⟨a, b, hab, hbk, by omega⟩

/-- `j = 1`: the sum `p_k + p_(k-1)` is always new. -/
theorem new_sum_one (hp : StrictMono p) {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ a b, a ≤ b ∧ b < k ∧ p k + p (k - 1) = p a + p b := by
  rw [old_sum_iff hp]
  rintro ⟨a, b, h1, hab, hbk, _⟩
  omega

/-- **Corollary.** If `p_k + p_(k-2)` is an old sum, then `p_(k-2), p_(k-1), p_k` are in
arithmetic progression. So `|S_k| = 2` forces a 3-term AP. -/
theorem old_sum_two_ap (hp : StrictMono p) {k : ℕ} (hk : 2 ≤ k)
    (h : ∃ a b, a ≤ b ∧ b < k ∧ p k + p (k - 2) = p a + p b) :
    p k + p (k - 2) = 2 * p (k - 1) := by
  rw [old_sum_iff hp] at h
  obtain ⟨a, b, h1, hab, hbk, he⟩ := h
  have ha : a = k - 1 := by omega
  have hb : b = k - 1 := by omega
  subst ha hb
  have e1 := hp (show k - 2 < k - 1 by omega)
  have e2 := hp (show k - 1 < k by omega)
  omega

end Stage

/-! ## 3. Product-order width: the exchange lemma -/

/-- **Exchange lemma (criterion (C)).** Let `q` be increasing. If indices
`u 0 < u 1 < ⋯ < u (k-1) < w (k-1) < ⋯ < w 0` satisfy `q (u i) + q (w i) ≤ 2A`, then already
`q i + q (2k - 1 - i) ≤ 2A` for every `i < k`. Conversely those indices themselves form such a
family. So the product-order width is `max {k : q_i + q_(2k-1-i) ≤ 2A for all i < k}`. -/
theorem exchange {q u w : ℕ → ℕ} (hq : Monotone q) {k A : ℕ}
    (hu : ∀ i, i + 1 < k → u i < u (i + 1)) (hw : ∀ i, i + 1 < k → w (i + 1) < w i)
    (hmid : 0 < k → u (k - 1) < w (k - 1)) (hsum : ∀ i, i < k → q (u i) + q (w i) ≤ 2 * A) :
    ∀ i, i < k → q i + q (2 * k - 1 - i) ≤ 2 * A := by
  -- u i ≥ i
  have hu' : ∀ i, i < k → i ≤ u i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have := hu i hi
      have := ih (by omega)
      omega
  -- w i ≥ w (k-1) + (k - 1 - i)
  have hw' : ∀ t, t < k → w (k - 1) + t ≤ w (k - 1 - t) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hw (k - 1 - (t + 1)) (by omega)
      rw [show k - 1 - (t + 1) + 1 = k - 1 - t by omega] at h2
      omega
  intro i hi
  have h1 := hu' i hi
  have h2 := hw' (k - 1 - i) (by omega)
  rw [show k - 1 - (k - 1 - i) = i by omega] at h2
  have h3 := hu' (k - 1) (by omega)
  have h4 := hmid (by omega)
  have h5 : 2 * k - 1 - i ≤ w i := by omega
  have := hsum i hi
  have := hq h1
  have := hq h5
  omega

/-! ## 4. Young growth -/

section Growth

open V19b

variable {p : ℕ → ℕ}

/-- **Growth step.** If all entries are even (true for sums of two odd primes), every cell of
value `N` is an addable corner of `λ(N - 2)`. -/
theorem growth_addable (hp : StrictMono p) (heven : ∀ d i, T p d i % 2 = 0) {N d i : ℕ}
    (hN : T p d i = N) (hN0 : 0 < N) : Harder.Addable p (N - 2) d i := by
  unfold Harder.Addable
  refine ⟨by rw [hN]; omega, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos d with h | h
    · exact Or.inl h
    · right
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have h1 := interlace_left hp e i
      have h2 := heven e i
      have h3 := heven (e + 1) i
      simp only [Nat.add_sub_cancel]
      omega
  · rcases Nat.eq_zero_or_pos i with h | h
    · exact Or.inl h
    · right
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h1 : T p d j < T p d (j + 1) := by
        unfold T
        have := hp (show j < j + 1 by omega)
        have := hp (show j + d < j + 1 + d by omega)
        omega
      have h2 := heven d j
      have h3 := heven d (j + 1)
      simp only [Nat.add_sub_cancel]
      omega

/-- **Isolated cells.** Two different cells with the same value are in different rows and
columns, and their rows differ by at least 2: they never touch, not even diagonally. -/
theorem growth_isolated (hp : StrictMono p) {d i d' i' : ℕ} (h : T p d i = T p d' i')
    (hne : (d, i) ≠ (d', i')) : i ≠ i' ∧ d ≠ d' ∧ (d' + 2 ≤ d ∨ d + 2 ≤ d') := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · have := Triangle.leaper hp h hlt
    omega
  · subst heq
    exfalso
    apply hne
    rcases lt_trichotomy d d' with hd | hd | hd
    · have := (show T p d i < T p d' i by
        unfold T; have := hp (show i + d < i + d' by omega); omega)
      omega
    · rw [hd]
    · have := (show T p d' i < T p d i by
        unfold T; have := hp (show i + d' < i + d by omega); omega)
      omega
  · have := Triangle.leaper hp h.symm hgt
    omega

end Growth

end GoldbachObservations.More
