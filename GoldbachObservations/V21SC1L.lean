import Mathlib

/-!
# v21 run (28 Dec 2026), standing seat SC1: Prop SC1-L (line height of a Goldbach column)

For even `N`, `h(N) ≤ H` means: `N = p + q` with odd primes `p, q` and integers `a, u ≥ 0`,
`(a, u) ≠ (0, 0)`, `b = u q - a p`, all of `a, u, |b|` at most `H`. Then there is an absolute `C` with
`#{even N ≤ X : h(N) ≤ H} ≤ C H² X / log X` for `1 ≤ H ≤ √X`; so `max_{N ≤ X} h(N) ≥ c √(log X)`.
Unconditional here: the only prime input is Chebyshev's `θ(y) ≤ y log 4` (Mathlib), through the
uniform bound `π(y) ≤ √X + 2 log 4 · y / log X`. The proof never uses that `q` is prime.
(Blind check: BP7.)
-/

namespace GoldbachObservations.V21SC1L

open Finset Real

/-- `h(N) ≤ H`. -/
def lineHeightLE (N H : ℕ) : Prop :=
  ∃ p q a u : ℕ, ∃ b : ℤ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p + q = N ∧ (a ≠ 0 ∨ u ≠ 0) ∧
    (u : ℤ) * q - a * p = b ∧ a ≤ H ∧ u ≤ H ∧ |b| ≤ H

/-! ## A uniform Chebyshev bound -/

lemma card_primesLE_le_self (n : ℕ) : #(Nat.primesLE n) ≤ n := by
  calc #(Nat.primesLE n) ≤ #(Icc 1 n) := card_le_card fun p hp => by
        have := Nat.mem_primesLE.mp hp; simp only [mem_Icc]; exact ⟨this.2.one_lt.le, this.1⟩
    _ = n := by simp

/-- `π(y) ≤ √X + 2 log 4 · y / log X` for all `y` and `X ≥ 2`. -/
lemma pi_le_uniform (X : ℕ) (hX : 2 ≤ X) (y : ℕ) :
    (Nat.primeCounting y : ℝ) ≤ √(X : ℝ) + 2 * log 4 * y / log X := by
  have hlX : 0 < log (X : ℝ) := log_pos (by exact_mod_cast hX)
  set s := Nat.sqrt X
  rw [← Nat.primesLE_card_eq_primeCounting,
    ← card_filter_add_card_filter_not (s := Nat.primesLE y) (fun p => p ≤ s)]
  push_cast
  have hsmall : (#((Nat.primesLE y).filter (fun p => p ≤ s)) : ℝ) ≤ √(X : ℝ) := by
    calc (#((Nat.primesLE y).filter (fun p => p ≤ s)) : ℝ) ≤ s := by
          have hsub : (Nat.primesLE y).filter (fun p => p ≤ s) ⊆ Icc 1 s := fun p hp => by
            simp only [mem_filter] at hp; simp only [mem_Icc]
            exact ⟨(Nat.mem_primesLE.mp hp.1).2.one_lt.le, hp.2⟩
          have := (card_le_card hsub).trans (by simp : #(Icc 1 s) ≤ s)
          exact_mod_cast this
      _ ≤ √(X : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hbig : (#((Nat.primesLE y).filter (fun p => ¬ p ≤ s)) : ℝ) * (log X / 2) ≤ log 4 * y := by
    calc (#((Nat.primesLE y).filter (fun p => ¬ p ≤ s)) : ℝ) * (log X / 2)
        = ∑ _p ∈ (Nat.primesLE y).filter (fun p => ¬ p ≤ s), log (X : ℝ) / 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ (Nat.primesLE y).filter (fun p => ¬ p ≤ s), log (p : ℝ) := by
          apply sum_le_sum
          intro p hp
          simp only [mem_filter, not_le] at hp
          have h1 : X < p ^ 2 := Nat.sqrt_lt'.mp hp.2
          have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp.1).2.pos
          have : log (X : ℝ) < log ((p : ℝ) ^ 2) :=
            log_lt_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast h1)
          rw [log_pow] at this; push_cast at this; linarith
      _ ≤ ∑ p ∈ Nat.primesLE y, log (p : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro p hp _
          exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
      _ = Chebyshev.theta y := (Chebyshev.theta_eq_sum_primesLE_log y).symm
      _ ≤ log 4 * y := Chebyshev.theta_le_log4_mul_x (by positivity)
  have : (#((Nat.primesLE y).filter (fun p => ¬ p ≤ s)) : ℝ) ≤ 2 * log 4 * y / log X := by
    rw [le_div_iff₀ hlX]; linarith
  linarith

/-! ## Counting lemmas -/

/-- At most `2H/u + 1` integers `b ∈ [-H, H]` in one residue class mod `u`. -/
lemma card_cong_le (H u : ℕ) (hu : 0 < u) (r : ℤ) :
    #((Icc (-(H : ℤ)) H).filter (fun b => (u : ℤ) ∣ r + b)) ≤ 2 * H / u + 1 := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  calc #((Icc (-(H : ℤ)) H).filter (fun b => (u : ℤ) ∣ r + b))
      ≤ #(range (2 * H / u + 1)) := by
        apply card_le_card_of_injOn (fun b : ℤ => ((b + H) / u).toNat)
        · intro b hb
          simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hb
          simp only [coe_range, Set.mem_Iio]
          have h1 : 0 ≤ (b + H) / u := Int.ediv_nonneg (by omega) hu'.le
          have h2 : (b + H) / u ≤ (2 * H : ℤ) / u := Int.ediv_le_ediv hu' (by omega)
          have h3 : (2 * (H : ℤ)) / (u : ℤ) = ((2 * H / u : ℕ) : ℤ) := by norm_cast
          omega
        · intro b hb b' hb' h
          simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hb hb'
          have h1 : 0 ≤ (b + H) / u := Int.ediv_nonneg (by omega) hu'.le
          have h1' : 0 ≤ (b' + H) / u := Int.ediv_nonneg (by omega) hu'.le
          have hq : (b + H) / u = (b' + H) / u := by
            have := congrArg (fun n : ℕ => (n : ℤ)) h
            simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h1'] at this
            exact this
          have hmod : (b + H) % u = (b' + H) % u := by
            have : (b + H) ≡ (b' + H) [ZMOD u] := by
              apply Int.modEq_iff_dvd.mpr
              have := dvd_sub hb'.2 hb.2
              rw [show r + b' - (r + b) = b' + H - (b + H) by ring] at this
              exact this
            exact this
          have e1 := Int.emod_add_mul_ediv (b + H) u
          have e2 := Int.emod_add_mul_ediv (b' + H) u
          rw [hq, hmod] at e1
          linarith
    _ = 2 * H / u + 1 := card_range _

/-- `Σ_{a, u ∈ [1, H]} 1/(a + u) ≤ 2H`. -/
lemma sum_inv_add_le (H : ℕ) :
    ∑ a ∈ Icc 1 H, ∑ u ∈ Icc 1 H, (1 : ℝ) / (a + u) ≤ 2 * H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_Icc_succ_top (by omega)]
    simp only [sum_Icc_succ_top (by omega : 1 ≤ H + 1)]
    rw [sum_add_distrib]
    have hA : ∑ a ∈ Icc 1 H, (1 : ℝ) / (a + (H + 1 : ℕ)) ≤ 1 := by
      calc ∑ a ∈ Icc 1 H, (1 : ℝ) / (a + (H + 1 : ℕ)) ≤ ∑ _a ∈ Icc 1 H, (1 : ℝ) / (H + 1) := by
            apply sum_le_sum; intro a _
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity); push_cast; linarith [(a.cast_nonneg : (0:ℝ) ≤ a)]
        _ = H / (H + 1) := by rw [sum_const]; simp; ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hB : ∑ u ∈ Icc 1 (H + 1), (1 : ℝ) / ((H + 1 : ℕ) + u) ≤ 1 := by
      calc ∑ u ∈ Icc 1 (H + 1), (1 : ℝ) / ((H + 1 : ℕ) + u) ≤ ∑ _u ∈ Icc 1 (H + 1), (1 : ℝ) / (H + 2) := by
            apply sum_le_sum; intro u hu
            simp only [mem_Icc] at hu
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            have : (1 : ℝ) ≤ u := by exact_mod_cast hu.1
            push_cast; linarith
        _ = (H + 1) / (H + 2) := by rw [sum_const]; simp; ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [sum_Icc_succ_top (by omega)] at hB
    push_cast at ih hA hB ⊢
    linarith

/-! ## The covering sets -/

/-- Columns `p + q` with a prime `p ≤ H` (the cases `a = 0` or `u = 0`). -/
def S0 (X H : ℕ) : Finset ℕ := (Nat.primesLE H ×ˢ Nat.primesLE X).image (fun x => x.1 + x.2)

/-- The size bound for `p` when `a, u ≥ 1`. -/
def Y (X H a u : ℕ) : ℕ := (u * X + H) / (a + u)

/-- Columns `N = (p (a + u) + b) / u` from `(p, b)` with `u ∣ a p + b`. -/
def Sau (X H a u : ℕ) : Finset ℕ :=
  (Nat.primesLE (Y X H a u)).biUnion (fun p =>
    ((Icc (-(H : ℤ)) H).filter (fun b => (u : ℤ) ∣ a * p + b)).image
      (fun b => (((p : ℤ) * (a + u) + b) / u).toNat))

lemma mem_cover {X H N : ℕ} (hN : N ≤ X) (h : lineHeightLE N H) :
    N ∈ S0 X H ∪ (Icc 1 H ×ˢ Icc 1 H).biUnion (fun au => Sau X H au.1 au.2) := by
  obtain ⟨p, q, a, u, b, hp, hq, _, _, hs, hau, hb, ha, hu, hbH⟩ := h
  have habs := abs_le.mp hbH
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · -- u = 0: a p = -b ≤ H, so p ≤ H
    have ha0 : 1 ≤ a := by omega
    have hpH : p ≤ H := by
      have : (a : ℤ) * p ≤ H := by push_cast at hb; linarith
      have : (p : ℤ) ≤ a * p := le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha0)
      omega
    refine mem_union_left _ (mem_image.mpr ⟨(p, q), mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hpH, hp⟩, Nat.mem_primesLE.mpr ⟨by omega, hq⟩⟩, hs⟩)
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · -- a = 0: u q = b ≤ H, so q ≤ H
    have hqH : q ≤ H := by
      have : (u : ℤ) * q ≤ H := by push_cast at hb; linarith
      have : (q : ℤ) ≤ u * q := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hu0)
      omega
    refine mem_union_left _ (mem_image.mpr ⟨(q, p), mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hqH, hq⟩, Nat.mem_primesLE.mpr ⟨by omega, hp⟩⟩, by simp only; omega⟩)
  -- a, u ≥ 1
  refine mem_union_right _ (mem_biUnion.mpr ⟨(a, u), mem_product.mpr
    ⟨mem_Icc.mpr ⟨ha0, ha⟩, mem_Icc.mpr ⟨hu0, hu⟩⟩, ?_⟩)
  have hkey : (p : ℤ) * (a + u) + b = u * N := by rw [← hb, ← hs]; push_cast; ring
  have hpY : p ≤ Y X H a u := by
    unfold Y
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : (p : ℤ) * (a + u) ≤ u * X + H := by
      have : (u : ℤ) * N ≤ u * X := by gcongr
      linarith
    exact_mod_cast this
  refine mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hpY, hp⟩, mem_image.mpr ⟨b, ?_, ?_⟩⟩
  · simp only [mem_filter, mem_Icc]
    refine ⟨⟨habs.1, habs.2⟩, ⟨q, ?_⟩⟩
    rw [← hb]; ring
  · rw [hkey, Int.mul_ediv_cancel_left _ (by exact_mod_cast hu0.ne')]; simp

open Classical in
/-- The count, in natural numbers. -/
lemma card_le_nat (X H : ℕ) :
    #((range (X + 1)).filter (fun N => Even N ∧ lineHeightLE N H)) ≤
      Nat.primeCounting H * Nat.primeCounting X +
        ∑ au ∈ Icc 1 H ×ˢ Icc 1 H, Nat.primeCounting (Y X H au.1 au.2) * (2 * H / au.2 + 1) := by
  calc #((range (X + 1)).filter (fun N => Even N ∧ lineHeightLE N H))
      ≤ #(S0 X H ∪ (Icc 1 H ×ˢ Icc 1 H).biUnion (fun au => Sau X H au.1 au.2)) := by
        apply card_le_card; intro N hN
        simp only [mem_filter, mem_range] at hN
        exact mem_cover (by omega) hN.2.2
    _ ≤ #(S0 X H) + #((Icc 1 H ×ˢ Icc 1 H).biUnion (fun au => Sau X H au.1 au.2)) := card_union_le _ _
    _ ≤ _ := by
      apply Nat.add_le_add
      · unfold S0
        refine card_image_le.trans ?_
        rw [card_product, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
      · refine card_biUnion_le.trans (sum_le_sum fun au hau => ?_)
        simp only [mem_product, mem_Icc] at hau
        unfold Sau
        refine card_biUnion_le.trans ?_
        rw [← Nat.primesLE_card_eq_primeCounting, mul_comm, ← smul_eq_mul, smul_eq_mul, mul_comm,
          ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun p _ => card_image_le.trans (card_cong_le H au.2 (by omega) _)

/-! ## The estimate -/

lemma log_sq_le (X : ℝ) (hX1 : 1 ≤ X) : log X ^ 2 ≤ 16 * √X := by
  have hX : 0 ≤ X := by linarith
  have hlog0 := Real.log_nonneg hX1
  have h := log_le_rpow_div hX (by norm_num : (0 : ℝ) < 1 / 4)
  have h0 : 0 ≤ X ^ (1 / 4 : ℝ) := rpow_nonneg hX _
  have hsq : (X ^ (1 / 4 : ℝ)) ^ 2 = √X := by
    rw [← rpow_natCast, ← rpow_mul hX, sqrt_eq_rpow]; norm_num
  rcases le_or_gt (log X) 0 with hl | hl
  · nlinarith [sqrt_nonneg X]
  · have : log X ≤ 4 * X ^ (1 / 4 : ℝ) := by linarith [show X ^ (1/4 : ℝ) / (1/4) = 4 * X ^ (1/4 : ℝ) by ring]
    nlinarith

lemma sum_harm (H : ℕ) : ∑ u ∈ Icc 1 H, (1 : ℝ) / u ≤ 1 + log H := by
  have := harmonic_le_one_add_log H
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  simpa [one_div] using this

open Classical in
/-- **Prop SC1-L.** `#{even N ≤ X : h(N) ≤ H} ≤ C H² X / log X` for `1 ≤ H ≤ √X`. -/
theorem SC1L : ∃ C : ℝ, ∀ X H : ℕ, 1 ≤ H → H * H ≤ X → 3 ≤ X →
    (#((range (X + 1)).filter (fun N => Even N ∧ lineHeightLE N H)) : ℝ) ≤
      C * H ^ 2 * X / log X := by
  set K : ℝ := 2 * log 4
  have hK : 0 ≤ K := by positivity
  refine ⟨80 + 13 * K, fun X H hH hHX hX3 => ?_⟩
  set A : ℝ := √(X : ℝ)
  set ℓ : ℝ := log X
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hℓ1 : 1 ≤ ℓ := by
    rw [show (1 : ℝ) = log (exp 1) by simp]
    apply log_le_log (exp_pos 1)
    have := exp_one_lt_d9; have : (3 : ℝ) ≤ X := by exact_mod_cast hX3
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hA0 : 0 ≤ A := sqrt_nonneg _
  have hAA : A * A = X := mul_self_sqrt hX0.le
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHX' : (H : ℝ) * H ≤ X := by exact_mod_cast hHX
  have hHleX : (H : ℝ) ≤ X := by nlinarith
  have hpi : ∀ y : ℕ, (Nat.primeCounting y : ℝ) ≤ A + K * y / ℓ := fun y => by
    have := pi_le_uniform X (by omega) y; simp only [K, A, ℓ] at this ⊢; linarith
  -- step 1: the natural-number bound
  have h1 := card_le_nat X H
  have h1' : (#((range (X + 1)).filter (fun N => Even N ∧ lineHeightLE N H)) : ℝ) ≤
      (Nat.primeCounting H : ℝ) * Nat.primeCounting X +
        ∑ au ∈ Icc 1 H ×ˢ Icc 1 H, (Nat.primeCounting (Y X H au.1 au.2) : ℝ) *
          ((2 * H / au.2 : ℕ) + 1) := by exact_mod_cast h1
  -- step 2: the S0 part
  have hS0 : (Nat.primeCounting H : ℝ) * Nat.primeCounting X ≤ H * (A + K * X / ℓ) := by
    have a1 : (Nat.primeCounting H : ℝ) ≤ H := by
      rw [← Nat.primesLE_card_eq_primeCounting]; exact_mod_cast card_primesLE_le_self H
    exact mul_le_mul a1 (hpi X) (by positivity) (by positivity)
  -- step 3: each term
  have hterm : ∀ au ∈ Icc 1 H ×ˢ Icc 1 H,
      (Nat.primeCounting (Y X H au.1 au.2) : ℝ) * ((2 * H / au.2 : ℕ) + 1) ≤
        A * (2 * H * (1 / (au.2 : ℝ)) + 1) + 6 * K * H * X / ℓ * (1 / ((au.1 : ℝ) + au.2)) := by
    intro au hau
    simp only [mem_product, mem_Icc] at hau
    obtain ⟨⟨ha1, haH⟩, ⟨hu1, huH⟩⟩ := hau
    set a := au.1; set u := au.2
    have hu : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have huH' : (u : ℝ) ≤ H := by exact_mod_cast huH
    have hdiv : ((2 * H / u : ℕ) : ℝ) ≤ 2 * H * (1 / u) := by
      have := Nat.cast_div_le (α := ℝ) (m := 2 * H) (n := u); push_cast at this
      rw [mul_one_div]; exact this
    have hY : (Y X H a u : ℝ) ≤ (u * X + H) / (a + u) := by
      have := Nat.cast_div_le (α := ℝ) (m := u * X + H) (n := a + u); push_cast at this
      exact this
    have hc0 : (0 : ℝ) ≤ ((2 * H / u : ℕ) : ℝ) + 1 := by positivity
    calc (Nat.primeCounting (Y X H a u) : ℝ) * ((2 * H / u : ℕ) + 1)
        ≤ (A + K * (Y X H a u : ℝ) / ℓ) * ((2 * H / u : ℕ) + 1) :=
          mul_le_mul_of_nonneg_right (hpi _) hc0
      _ = A * ((2 * H / u : ℕ) + 1) + K / ℓ * ((Y X H a u : ℝ) * ((2 * H / u : ℕ) + 1)) := by ring
      _ ≤ A * (2 * H * (1 / u) + 1) + K / ℓ * ((u * X + H) / (a + u) * (2 * H * (1 / u) + 1)) := by
          gcongr
      _ ≤ A * (2 * H * (1 / u) + 1) + K / ℓ * (6 * H * X * (1 / (a + u))) := by
          apply add_le_add le_rfl
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hu0 : (u : ℝ) ≠ 0 := by positivity
          rw [mul_one_div (2 * (H : ℝ)), div_add_one hu0, div_mul_div_comm, mul_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have b1 : (u : ℝ) * X + H ≤ 2 * u * X := by nlinarith
          have b2 : 2 * (H : ℝ) + u ≤ 3 * H := by linarith
          have key : ((u : ℝ) * X + H) * (2 * H + u) ≤ (2 * u * X) * (3 * H) :=
            mul_le_mul b1 b2 (by positivity) (by positivity)
          have hau : (0 : ℝ) ≤ a + u := by positivity
          nlinarith [mul_le_mul_of_nonneg_right key hau]
      _ = _ := by ring
  -- step 4: sum the terms
  have hsum : ∑ au ∈ Icc 1 H ×ˢ Icc 1 H,
      (Nat.primeCounting (Y X H au.1 au.2) : ℝ) * ((2 * H / au.2 : ℕ) + 1) ≤
        A * H * (2 * H * (1 + log H) + H) + 6 * K * H * X / ℓ * (2 * H) := by
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib]
    have s1 : ∑ au ∈ Icc 1 H ×ˢ Icc 1 H, A * (2 * H * (1 / (au.2 : ℝ)) + 1) =
        A * (H * (2 * H * ∑ u ∈ Icc 1 H, (1 : ℝ) / u + H)) := by
      rw [← mul_sum, sum_product]
      simp only []
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc,
        nsmul_eq_mul]
      simp
    have s2 : ∑ au ∈ Icc 1 H ×ˢ Icc 1 H, 6 * K * H * X / ℓ * (1 / ((au.1 : ℝ) + au.2)) =
        6 * K * H * X / ℓ * ∑ a ∈ Icc 1 H, ∑ u ∈ Icc 1 H, (1 : ℝ) / (a + u) := by
      rw [← mul_sum, sum_product]
    rw [s1, s2]
    have h1 := sum_harm H
    have h2 := sum_inv_add_le H
    have c0 : 0 ≤ 6 * K * H * X / ℓ := by positivity
    have t1 : A * (H * (2 * H * ∑ u ∈ Icc 1 H, (1 : ℝ) / u + H)) ≤ A * H * (2 * H * (1 + log H) + H) := by
      rw [← mul_assoc]; gcongr
    have t2 : 6 * K * H * X / ℓ * ∑ a ∈ Icc 1 H, ∑ u ∈ Icc 1 H, (1 : ℝ) / (a + u) ≤
        6 * K * H * X / ℓ * (2 * H) := mul_le_mul_of_nonneg_left h2 c0
    linarith
  -- step 5: combine
  have hlogH : 2 * log (H : ℝ) ≤ ℓ := by
    have e : log ((H : ℝ) ^ 2) = 2 * log H := by rw [log_pow]; norm_num
    rw [← e]; exact log_le_log (by positivity) (by nlinarith)
  have hA : A * (4 + ℓ) ≤ 80 * X / ℓ := by
    rw [le_div_iff₀ hℓ0]
    have hsq := log_sq_le X (by exact_mod_cast (by omega : 1 ≤ X))
    have hll : ℓ ≤ ℓ ^ 2 := by nlinarith
    calc A * (4 + ℓ) * ℓ = A * (4 * ℓ + ℓ ^ 2) := by ring
      _ ≤ A * (5 * ℓ ^ 2) := by gcongr; linarith
      _ ≤ A * (5 * (16 * A)) := by gcongr
      _ = 80 * X := by rw [show A * (5 * (16 * A)) = 80 * (A * A) by ring, hAA]
  have hHH : (H : ℝ) ≤ H ^ 2 := by nlinarith
  rw [show (80 + 13 * K) * H ^ 2 * X / ℓ = H ^ 2 * (80 * X / ℓ) + 13 * K * H ^ 2 * X / ℓ by ring]
  have e1 : A * H * (2 * H * (1 + log H) + H) ≤ H ^ 2 * (A * (3 + ℓ)) := by
    have : A * H * (2 * H * (1 + log H) + H) = H ^ 2 * (A * (3 + 2 * log H)) := by ring
    rw [this]; gcongr
  have e2 : H * (A + K * X / ℓ) ≤ H ^ 2 * A + K * H ^ 2 * X / ℓ := by
    have : 0 ≤ K * X / ℓ := by positivity
    have h' : H * (K * X / ℓ) ≤ H ^ 2 * (K * X / ℓ) := by gcongr
    calc H * (A + K * X / ℓ) = H * A + H * (K * X / ℓ) := by ring
      _ ≤ H ^ 2 * A + H ^ 2 * (K * X / ℓ) := by gcongr
      _ = _ := by ring
  have e3 : H ^ 2 * (A * (3 + ℓ)) + H ^ 2 * A ≤ H ^ 2 * (80 * X / ℓ) := by
    rw [← mul_add]; gcongr; linarith
  have e4 : 6 * K * H * X / ℓ * (2 * H) = 12 * K * H ^ 2 * X / ℓ := by ring
  have e5 : 0 ≤ K * H ^ 2 * X / ℓ := by positivity
  have e6 : 13 * K * H ^ 2 * X / ℓ = 12 * K * H ^ 2 * X / ℓ + K * H ^ 2 * X / ℓ := by ring
  linarith

open Classical in
/-- **Corollary.** If every even `N ∈ [6, X]` has `h(N) ≤ H` (with `1 ≤ H ≤ √X`), then
`X/2 - 3 ≤ C H² X / log X`; so `max_{N ≤ X} h(N) ≥ c √(log X)`. -/
theorem SC1L_height : ∃ C : ℝ, ∀ X H : ℕ, 1 ≤ H → H * H ≤ X → 3 ≤ X →
    (∀ N, 6 ≤ N → N ≤ X → Even N → lineHeightLE N H) →
      (X : ℝ) / 2 - 3 ≤ C * H ^ 2 * X / log X := by
  obtain ⟨C, hC⟩ := SC1L
  refine ⟨C, fun X H hH hHX hX3 hall => ?_⟩
  have hlow : (X - 4) / 2 ≤ #((range (X + 1)).filter (fun N => Even N ∧ lineHeightLE N H)) := by
    have := card_le_card_of_injOn (s := range ((X - 4) / 2))
      (t := (range (X + 1)).filter (fun N => Even N ∧ lineHeightLE N H)) (fun i => 2 * i + 6)
      (fun i hi => by
        simp only [coe_range, Set.mem_Iio] at hi
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨i + 3, by ring⟩, hall _ (by omega) (by omega) ⟨i + 3, by ring⟩⟩)
      (fun i _ j _ h => by simp only at h; omega)
    simpa using this
  have h1 : ((X : ℝ) / 2 - 3) ≤ (((X - 4) / 2 : ℕ) : ℝ) := by
    have : X ≤ 2 * ((X - 4) / 2) + 5 := by omega
    have : (X : ℝ) ≤ 2 * (((X - 4) / 2 : ℕ) : ℝ) + 5 := by exact_mod_cast this
    linarith
  have h2 : (((X - 4) / 2 : ℕ) : ℝ) ≤ #((range (X + 1)).filter (fun N => Even N ∧ lineHeightLE N H)) := by
    exact_mod_cast hlow
  exact h1.trans (h2.trans (hC X H hH hHX hX3))

end GoldbachObservations.V21SC1L
