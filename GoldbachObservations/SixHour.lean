import Mathlib

/-!
# Six-hour v19.2 run (26 Dec 2026): elementary exact rules

Formal versions of the elementary S3 statements of the v19.2 run (run folder `run_1226c`,
VERDICT section "Lean candidates"). The analytic results of the run (k-term progressions in
`P(N)`, local-maximum densities, primitive-root Theorem B, Theorem M) rest on Green-Tao,
Maynard or Montgomery-Vaughan and are not formalized here.

* Block determinants of the combination triangle (Z1 / B15): the `2 × 2` and `3 × 3` Schur-form
  identities, valid for any integer sequence, and the one-directional sign rule.
* Mod-3 rules of the Fermat lattice (Z9 R2, Z5 L1, Z3 I.4, B15(4)) and the parity rule for
  rows shared by columns.
* Prime triples in progression (Z7-B), the Y3 residue rule, the Y4 shared-summand theorem.
* Every prime `l ≤ k` divides the common difference of a `k`-term progression of primes `> k`
  (V5 / B10(4)).
* Squares and cubes are never primitive roots (Y3 L2, the core of the K1 law).
-/

namespace GoldbachObservations.SixHour

/-! ## Block determinants (Z1 / B15) -/

/-- Gaps of an integer sequence. -/
def gap (p : ℕ → ℤ) (n : ℕ) : ℤ := p (n + 1) - p n

/-- The `2 × 2` block of the combination triangle: entry `(r, c)` is `p (i + c) + p (i + d + r + c)`. -/
def block2 (p : ℕ → ℤ) (i d : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![p i + p (i + d), p (i + 1) + p (i + d + 1);
     p i + p (i + d + 1), p (i + 1) + p (i + d + 2)]

theorem block2_apply (p : ℕ → ℤ) (i d : ℕ) (r c : Fin 2) :
    block2 p i d r c = p (i + c) + p (i + d + (r + c)) := by
  fin_cases r <;> fin_cases c <;> simp [block2, add_assoc]

/-- **Z1 / B15 (1), k = 2.** `det = (p_i + p_(i+d)) (g_(i+d+1) - g_(i+d)) - g_(i+d) (g_i + g_(i+d))`
for every integer sequence (order-only). -/
theorem block2_det (p : ℕ → ℤ) (i d : ℕ) :
    (block2 p i d).det = (p i + p (i + d)) * (gap p (i + d + 1) - gap p (i + d))
      - gap p (i + d) * (gap p i + gap p (i + d)) := by
  simp only [block2, Matrix.det_fin_two_of, gap]
  ring_nf

/-- **B15 (1), sign rule, unconditional direction.** For a strictly increasing sequence of
nonnegative integers, if the gap does not grow (`g_(i+d+1) ≤ g_(i+d)`), the block determinant is
negative. In particular `det = 0` forces `g_(i+d+1) > g_(i+d)`. -/
theorem block2_det_neg (p : ℕ → ℤ) (hp : StrictMono p) (h0 : ∀ n, 0 ≤ p n) (i d : ℕ)
    (hg : gap p (i + d + 1) ≤ gap p (i + d)) : (block2 p i d).det < 0 := by
  rw [block2_det]
  have h1 : 0 < gap p i := by unfold gap; linarith [hp (Nat.lt_succ_self i)]
  have h2 : 0 < gap p (i + d) := by unfold gap; linarith [hp (Nat.lt_succ_self (i + d))]
  have hA : 0 ≤ p i + p (i + d) := by linarith [h0 i, h0 (i + d)]
  have : (p i + p (i + d)) * (gap p (i + d + 1) - gap p (i + d)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hA (by linarith)
  nlinarith

/-- The `3 × 3` block of the combination triangle. -/
def block3 (p : ℕ → ℤ) (i d : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![p i + p (i + d), p (i + 1) + p (i + d + 1), p (i + 2) + p (i + d + 2);
     p i + p (i + d + 1), p (i + 1) + p (i + d + 2), p (i + 2) + p (i + d + 3);
     p i + p (i + d + 2), p (i + 1) + p (i + d + 3), p (i + 2) + p (i + d + 4)]

theorem block3_apply (p : ℕ → ℤ) (i d : ℕ) (r c : Fin 3) :
    block3 p i d r c = p (i + c) + p (i + d + (r + c)) := by
  fin_cases r <;> fin_cases c <;> simp [block3, add_assoc]

/-- Second differences used in the Schur form: `Δh_m = g_(i+d+m+1) - g_(i+d+m)`. -/
def dh (p : ℕ → ℤ) (i d m : ℕ) : ℤ := gap p (i + d + m + 1) - gap p (i + d + m)

/-- **Z1 A2 / B15 (1), k = 3 (Schur form).** `det = (p_i + p_(i+d)) S_3 + R` with
`S_3 = Δ0 Δ2 - Δ1²` the Hankel determinant of the first differences of the gaps and
`R = -[(G + h0)(Δ2 h0 - Δ1 h1) + (G' + h1)(Δ0 h1 - Δ1 h0)]`. Any integer sequence. -/
theorem block3_det (p : ℕ → ℤ) (i d : ℕ) :
    (block3 p i d).det =
      (p i + p (i + d)) * (dh p i d 0 * dh p i d 2 - dh p i d 1 ^ 2)
      - ((gap p i + gap p (i + d)) * (dh p i d 2 * gap p (i + d) - dh p i d 1 * gap p (i + d + 1))
        + (gap p (i + 1) + gap p (i + d + 1)) *
          (dh p i d 0 * gap p (i + d + 1) - dh p i d 1 * gap p (i + d))) := by
  rw [Matrix.det_fin_three]
  simp [block3, dh, gap]
  ring_nf

/-! ## Mod-3 rules of the Fermat lattice -/

theorem prime_dvd_three {n : ℕ} (hn : n.Prime) (h : 3 ∣ n) : n = 3 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hn).1 h).symm

/-- **Z9 R2 / Z5 L1 / B15 (3).** If `a - b` and `a + b` are both prime and `a - b ≠ 3`, then
exactly one of `a`, `b` is divisible by 3. -/
theorem pp_cell_xor_three (a b : ℕ) (hba : b < a) (h1 : (a - b).Prime) (h2 : (a + b).Prime)
    (h3 : a - b ≠ 3) : (3 ∣ a ∧ ¬ 3 ∣ b) ∨ (¬ 3 ∣ a ∧ 3 ∣ b) := by
  have t1 := h1.two_le
  have hsub : ¬ 3 ∣ (a - b) := fun h => h3 (prime_dvd_three h1 h)
  have hadd : 3 ∣ (a + b) → a + b = 3 := prime_dvd_three h2
  have ra : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have rb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ra with ra | ra | ra <;> rcases rb with rb | rb | rb <;> omega

/-- **Z3 I.4 / B15 (4)(ii).** Two distinct positive multiples of 3 never form a pp cell:
`m + k` is a multiple of 3 larger than 3. -/
theorem not_pp_of_three_dvd (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (h3m : 3 ∣ m) (h3k : 3 ∣ k) :
    ¬ (m + k).Prime := by
  intro h
  have := prime_dvd_three h (Nat.dvd_add h3m h3k)
  omega

/-- **B15 (4)(iii).** If `3 ∤ a`, `3 ∤ b` and `(a, b)` is a pp cell, then `b = a - 3`. -/
theorem pp_cell_both_coprime (a b : ℕ) (hba : b < a) (h1 : (a - b).Prime) (h2 : (a + b).Prime)
    (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) : a - b = 3 := by
  by_contra h
  rcases pp_cell_xor_three a b hba h1 h2 h with ⟨h', _⟩ | ⟨_, h'⟩
  · exact ha h'
  · exact hb h'

/-- The rows of column `a`: `B(a) = {b : 0 < b < a, a - b and a + b prime}`. -/
def rows (a : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 a).filter fun b => (a - b).Prime ∧ (a + b).Prime

/-- **B15 (4), parity.** A row of column `a` has the opposite parity to `a`. -/
theorem rows_parity {a b : ℕ} (hb : b ∈ rows a) : (a + b) % 2 = 1 := by
  simp only [rows, Finset.mem_filter, Finset.mem_Ioo] at hb
  obtain ⟨⟨hb0, hba⟩, h1, h2⟩ := hb
  rcases h2.eq_two_or_odd with h | h
  · omega
  · rcases h1.eq_two_or_odd with h' | h'
    · exfalso
      have : (a + b) = 2 * (b + 1) := by omega
      rw [this] at h2
      exact (Nat.not_prime_mul (by norm_num) (by omega)) h2
    · exact h

/-- **B15 (4).** The two base columns of the eccentricity argument. -/
theorem rows_six : rows 6 = {1} := by decide

theorem rows_nine : rows 9 = {2, 4} := by decide

/-- **B15 (4)(i).** If `3 ∤ v` and `2v - 3` is composite, every row of `v` is a multiple of 3. -/
theorem rows_three_dvd {v b : ℕ} (hv : ¬ 3 ∣ v) (hc : ¬ (2 * v - 3).Prime) (hb : b ∈ rows v) :
    3 ∣ b := by
  simp only [rows, Finset.mem_filter, Finset.mem_Ioo] at hb
  obtain ⟨⟨_, hba⟩, h1, h2⟩ := hb
  by_contra h3
  have := pp_cell_both_coprime v b hba h1 h2 hv h3
  apply hc
  have : 2 * v - 3 = v + b := by omega
  rw [this]; exact h2

/-! ## Prime triples and residues -/

/-- **Z7-B.** If `p > 3` and `p`, `p + g`, `p + 2g` are prime, then `6 ∣ g`. -/
theorem six_dvd_of_prime_triple (p g : ℕ) (hp3 : 3 < p) (h0 : p.Prime) (h1 : (p + g).Prime)
    (h2 : (p + 2 * g).Prime) : 6 ∣ g := by
  have e0 : ¬ 3 ∣ p := fun h => by have := prime_dvd_three h0 h; omega
  have e1 : ¬ 3 ∣ p + g := fun h => by have := prime_dvd_three h1 h; omega
  have e2 : ¬ 3 ∣ p + 2 * g := fun h => by have := prime_dvd_three h2 h; omega
  have o0 : p % 2 = 1 := (h0.eq_two_or_odd).resolve_left (by omega)
  have o1 : (p + g) % 2 = 1 := (h1.eq_two_or_odd).resolve_left (by omega)
  have rp : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have rg : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
  rcases rp with rp | rp <;> rcases rg with rg | rg | rg <;> omega

/-- **Y3 parity rule.** If `3 ∤ p`, `3 ∤ q` and `p + q ≡ 2 (mod 3)`, then `p ≡ q ≡ 1 (mod 3)`. -/
theorem residue_rule (p q : ℕ) (hp : ¬ 3 ∣ p) (hq : ¬ 3 ∣ q) (h : (p + q) % 3 = 2) :
    p % 3 = 1 ∧ q % 3 = 1 := by
  omega

/-- **Y4 T1, core.** If `3 ∤ h`, `h > 0` and `x`, `x + h`, `x + 2h` are prime, then `x = 3`. -/
theorem three_term_eq_three (x h : ℕ) (hh : 0 < h) (h3 : ¬ 3 ∣ h) (h0 : x.Prime)
    (h1 : (x + h).Prime) (h2 : (x + 2 * h).Prime) : x = 3 := by
  have t0 := h0.two_le
  have hx : x % 3 = 0 ∨ (x + h) % 3 = 0 ∨ (x + 2 * h) % 3 = 0 := by
    have rx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have rh : h % 3 = 1 ∨ h % 3 = 2 := by omega
    rcases rx with rx | rx | rx <;> rcases rh with rh | rh <;> omega
  rcases hx with hx | hx | hx
  · exact prime_dvd_three h0 (Nat.dvd_of_mod_eq_zero hx)
  · have := prime_dvd_three h1 (Nat.dvd_of_mod_eq_zero hx)
    have hx2 : x = 2 := by omega
    have hh1 : h = 1 := by omega
    subst hx2; subst hh1; norm_num at h2
  · have := prime_dvd_three h2 (Nat.dvd_of_mod_eq_zero hx)
    omega

/-- **Y4 T1.** If `3 ∤ h`, a summand `p` shared by Goldbach partitions of `N`, `N + h` and
`N + 2h` must be `N - 3`; and `p = N - 3` is shared iff `N - 3`, `h + 3`, `2h + 3` are prime. -/
theorem shared_summand_iff (N h p : ℕ) (hh : 0 < h) (h3 : ¬ 3 ∣ h) (hpN : p ≤ N) :
    (p.Prime ∧ (N - p).Prime ∧ (N + h - p).Prime ∧ (N + 2 * h - p).Prime) ↔
      (3 ≤ N ∧ p = N - 3 ∧ (N - 3).Prime ∧ (h + 3).Prime ∧ (2 * h + 3).Prime) := by
  constructor
  · rintro ⟨hp, h0, h1, h2⟩
    have e1 : N + h - p = (N - p) + h := by omega
    have e2 : N + 2 * h - p = (N - p) + 2 * h := by omega
    rw [e1] at h1; rw [e2] at h2
    have hx := three_term_eq_three (N - p) h hh h3 h0 h1 h2
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · have : N - 3 = p := by omega
      rw [this]; exact hp
    · rw [hx, add_comm] at h1; exact h1
    · rw [hx, add_comm] at h2; exact h2
  · rintro ⟨hN, rfl, hp, h1, h2⟩
    refine ⟨hp, ?_, ?_, ?_⟩
    · have : N - (N - 3) = 3 := by omega
      rw [this]; exact Nat.prime_three
    · have : N + h - (N - 3) = h + 3 := by omega
      rw [this]; exact h1
    · have : N + 2 * h - (N - 3) = 2 * h + 3 := by omega
      rw [this]; exact h2

/-! ## Progressions of primes (V5 / B10(4)) -/

/-- **V5 / B10 (4).** If `a, a + r, …, a + (k - 1) r` are all prime and all `> k`, then every
prime `l ≤ k` divides `r`. -/
theorem prime_dvd_common_difference (a r k l : ℕ) (hl : l.Prime) (hlk : l ≤ k)
    (hprime : ∀ j < k, (a + j * r).Prime) (hbig : ∀ j < k, k < a + j * r) : l ∣ r := by
  have := Fact.mk hl
  by_contra hr
  have hr0 : (r : ZMod l) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  set t : ZMod l := -(a : ZMod l) * (r : ZMod l)⁻¹
  have hj : t.val < k := lt_of_lt_of_le (ZMod.val_lt t) hlk
  have hzero : ((a + t.val * r : ℕ) : ZMod l) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr0]
    ring
  rw [ZMod.natCast_eq_zero_iff] at hzero
  have heq := (Nat.prime_dvd_prime_iff_eq hl (hprime _ hj)).1 hzero
  have := hbig _ hj
  omega

/-! ## Squares and cubes are never primitive roots (Y3 L2, K1 core) -/

theorem orderOf_zero_ne {q : ℕ} [Fact q.Prime] : orderOf (0 : ZMod q) = 0 :=
  orderOf_eq_zero_iff'.2 fun n hn => by simp [zero_pow hn.ne']

/-- **Y3 L2.** A square is never a primitive root modulo an odd prime. -/
theorem sq_not_primitive_root {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (y : ZMod q) :
    orderOf (y ^ 2) ≠ q - 1 := by
  have h3 : 3 ≤ q := by have := hq.out.two_le; omega
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow two_ne_zero, orderOf_zero_ne]; omega
  · have hodd : q % 2 = 1 := (hq.out.eq_two_or_odd).resolve_left hq2
    have hmul : 2 * ((q - 1) / 2) = q - 1 := by omega
    have hpow : (y ^ 2) ^ ((q - 1) / 2) = 1 := by
      rw [← pow_mul, hmul, ZMod.pow_card_sub_one_eq_one hy]
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-- **Y3 L2 / K1.** A cube is never a primitive root modulo a prime `q ≡ 1 (mod 3)`. -/
theorem cube_not_primitive_root {q : ℕ} [hq : Fact q.Prime] (hq3 : q % 3 = 1) (y : ZMod q) :
    orderOf (y ^ 3) ≠ q - 1 := by
  have h4 : 4 ≤ q := by have := hq.out.two_le; omega
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow three_ne_zero, orderOf_zero_ne]; omega
  · have hmul : 3 * ((q - 1) / 3) = q - 1 := by omega
    have hpow : (y ^ 3) ^ ((q - 1) / 3) = 1 := by
      rw [← pow_mul, hmul, ZMod.pow_card_sub_one_eq_one hy]
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

end GoldbachObservations.SixHour
