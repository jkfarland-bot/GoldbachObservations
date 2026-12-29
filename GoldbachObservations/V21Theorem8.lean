import Mathlib

/-!
# v21 run (28 Dec 2026), Theorem 8: the capacity of polynomial terms

An even `N` is *covered* by `t₁, …, t_k ∈ ℤ[x]` if `N = p + q` with primes `p, q` both dividing
`∏ tⱼ(N)`. With `dⱼ = deg tⱼ`, `Hⱼ` the largest absolute coefficient and
`Lⱼ = ⌈log₂(Hⱼ (dⱼ + 1))⌉`, for every `X`
`#{even N ≤ X covered} ≤ Σ dⱼ + π(X) · (1 + Σ (2 dⱼ + Lⱼ))`.
No prime-number estimate is used. The proof is four injections:
(a) `tⱼ(N) = 0` for some `j`: `N` is a root (`≤ Σ dⱼ`);
(b) `N = 2p` (`≤ π(X)`);
(c) `p < q`, `q ∣ tⱼ(N)` forces `q ∣ tⱼ(p)` (as `N ≡ p mod q`); if `tⱼ(p) = 0`, `N` is fixed by
    `(j, root p, q)` (`≤ dⱼ π(X)`);
(d) if `m = tⱼ(p) ≠ 0`, the primes `q > p` dividing `m` number at most `dⱼ + Lⱼ`, since
    `p^s ≤ |m| ≤ Hⱼ (dⱼ+1) p^{dⱼ}` (`≤ (dⱼ + Lⱼ) π(X)`).
(Blind check: BP3.)
-/

namespace GoldbachObservations.V21Theorem8

open Finset Polynomial

/-! ## Heights and the size lemma -/

/-- Largest absolute coefficient. -/
def height (f : ℤ[X]) : ℕ := f.support.sup (fun i => (f.coeff i).natAbs)

lemma natAbs_coeff_le (f : ℤ[X]) (i : ℕ) : (f.coeff i).natAbs ≤ height f := by
  by_cases h : i ∈ f.support
  · exact Finset.le_sup (f := fun i => (f.coeff i).natAbs) h
  · rw [Polynomial.notMem_support_iff.mp h]; simp

lemma natAbs_eval_le (f : ℤ[X]) (p : ℕ) (hp : 1 ≤ p) :
    (f.eval (p : ℤ)).natAbs ≤ height f * (f.natDegree + 1) * p ^ f.natDegree := by
  have h : |f.eval (p : ℤ)| ≤ ((height f * (f.natDegree + 1) * p ^ f.natDegree : ℕ) : ℤ) := by
    rw [eval_eq_sum_range]
    calc |∑ i ∈ range (f.natDegree + 1), f.coeff i * (p : ℤ) ^ i|
        ≤ ∑ i ∈ range (f.natDegree + 1), |f.coeff i * (p : ℤ) ^ i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range (f.natDegree + 1), ((height f : ℤ) * (p : ℤ) ^ f.natDegree) := by
          apply sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow, Nat.abs_cast]
          have h1 : |f.coeff i| ≤ (height f : ℤ) := by
            rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_coeff_le f i
          have h2 : (p : ℤ) ^ i ≤ (p : ℤ) ^ f.natDegree :=
            pow_le_pow_right₀ (by exact_mod_cast hp) (by simp at hi; omega)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by rw [sum_const, card_range]; push_cast; ring
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- At most `d + ⌈log₂ M⌉` distinct primes `q > p ≥ 2` divide a nonzero `m` with `|m| ≤ M p^d`. -/
lemma card_prime_divisors_le (m : ℤ) (hm : m ≠ 0) (p : ℕ) (hp : 2 ≤ p) (M d : ℕ)
    (hsize : m.natAbs ≤ M * p ^ d) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ p < q ∧ (q : ℤ) ∣ m) : #Q ≤ d + Nat.clog 2 M := by
  have hdvd : ∏ q ∈ Q, q ∣ m.natAbs :=
    Finset.prod_primes_dvd _ (fun q hq => (hQ q hq).1.prime)
      (fun q hq => Int.ofNat_dvd_left.mp (hQ q hq).2.2)
  have hprod : ∏ q ∈ Q, q ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hdvd
  have hpow : p ^ #Q ≤ ∏ q ∈ Q, q := Finset.pow_card_le_prod _ _ _ (fun q hq => (hQ q hq).2.1.le)
  have hM : M ≤ p ^ Nat.clog 2 M :=
    (Nat.le_pow_clog (by norm_num) M).trans (Nat.pow_le_pow_left hp _)
  have : p ^ #Q ≤ p ^ (d + Nat.clog 2 M) := by
    calc p ^ #Q ≤ M * p ^ d := hpow.trans (hprod.trans hsize)
      _ ≤ p ^ Nat.clog 2 M * p ^ d := Nat.mul_le_mul_right _ hM
      _ = p ^ (d + Nat.clog 2 M) := by rw [← pow_add, add_comm]
  exact (Nat.pow_le_pow_iff_right (by omega)).mp this

/-! ## The covering count -/

variable {k : ℕ} (t : Fin k → ℤ[X])

/-- `N = p + q`, primes `p, q`, both dividing `∏ tⱼ(N)`. -/
def Covered (N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧
    (p : ℤ) ∣ ∏ j, (t j).eval (N : ℤ) ∧ (q : ℤ) ∣ ∏ j, (t j).eval (N : ℤ)

/-- `dⱼ`. -/
def d (j : Fin k) : ℕ := (t j).natDegree

/-- `Lⱼ = ⌈log₂(Hⱼ (dⱼ + 1))⌉`. -/
def L (j : Fin k) : ℕ := Nat.clog 2 (height (t j) * (d t j + 1))

/-- Primes `≤ X`. -/
def P (X : ℕ) : Finset ℕ := (range (X + 1)).filter Nat.Prime

lemma card_P (X : ℕ) : #(P X) = Nat.primeCounting X := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_eq_card_filter_range, P]

/-- Natural roots of `tⱼ`. -/
noncomputable def R (j : Fin k) : Finset ℕ := ((t j).roots.toFinset).image Int.toNat

lemma card_R (j : Fin k) : #(R t j) ≤ d t j :=
  card_image_le.trans (le_trans (Multiset.toFinset_card_le _) (card_roots' _))

lemma mem_R {j : Fin k} (ht : t j ≠ 0) {n : ℕ} (h : (t j).eval (n : ℤ) = 0) : n ∈ R t j :=
  mem_image.mpr ⟨n, Multiset.mem_toFinset.mpr ((mem_roots ht).mpr h), by simp⟩

/-- Primes `q ≤ X`, `q > p`, dividing `tⱼ(p) ≠ 0`. -/
def Q (X : ℕ) (j : Fin k) (p : ℕ) : Finset ℕ :=
  if (t j).eval (p : ℤ) = 0 then ∅ else
    (P X).filter (fun q => p < q ∧ (q : ℤ) ∣ (t j).eval (p : ℤ))

lemma card_Q (X : ℕ) (j : Fin k) (p : ℕ) (hp : 2 ≤ p) : #(Q t X j p) ≤ d t j + L t j := by
  unfold Q
  split_ifs with h
  · simp
  · apply card_prime_divisors_le _ h p hp _ _ (natAbs_eval_le (t j) p (by omega))
    intro q hq
    simp only [P, mem_filter, mem_range] at hq
    exact ⟨hq.1.2, hq.2.1, hq.2.2⟩

open Classical in
/-- **Theorem 8.** -/
theorem theorem8 (ht : ∀ j, t j ≠ 0) (X : ℕ) :
    #((range (X + 1)).filter (fun N => Even N ∧ Covered t N))
      ≤ ∑ j, d t j + Nat.primeCounting X * (1 + ∑ j, (2 * d t j + L t j)) := by
  set A := (univ : Finset (Fin k)).biUnion (R t)
  set B := (P X).image (2 * ·)
  set C := (univ : Finset (Fin k)).biUnion (fun j => (R t j ×ˢ P X).image (fun x => x.1 + x.2))
  set D := (univ : Finset (Fin k)).biUnion
    (fun j => (P X).biUnion (fun p => (Q t X j p).image (p + ·)))
  have hsub : (range (X + 1)).filter (fun N => Even N ∧ Covered t N) ⊆ A ∪ B ∪ C ∪ D := by
    intro N hN
    simp only [mem_filter, mem_range] at hN
    obtain ⟨hNX, _, p0, q0, hp0, hq0, hs0, hdp0, hdq0⟩ := hN
    by_cases hz : ∃ j, (t j).eval (N : ℤ) = 0
    · obtain ⟨j, hj⟩ := hz
      exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨j, mem_univ _, mem_R t (ht j) hj⟩)))
    push Not at hz
    -- order the pair: a ≤ b, b divides the product
    obtain ⟨a, b, ha, hb, hab, hs, hdb⟩ : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = N ∧
        (b : ℤ) ∣ ∏ j, (t j).eval (N : ℤ) := by
      rcases le_total p0 q0 with h | h
      · exact ⟨p0, q0, hp0, hq0, h, hs0, hdq0⟩
      · exact ⟨q0, p0, hq0, hp0, h, by omega, hdp0⟩
    have hbX : b ∈ P X := by simp only [P, mem_filter, mem_range]; exact ⟨by omega, hb⟩
    have haX : a ∈ P X := by simp only [P, mem_filter, mem_range]; exact ⟨by omega, ha⟩
    rcases hab.lt_or_eq with hlt | heq
    · obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp hb) _).mp hdb
      have hja : (b : ℤ) ∣ (t j).eval (a : ℤ) := by
        have h := sub_dvd_eval_sub (N : ℤ) (a : ℤ) (t j)
        rw [show (N : ℤ) - a = b by omega] at h
        have := dvd_sub hj h
        rwa [sub_sub_cancel] at this
      by_cases h0 : (t j).eval (a : ℤ) = 0
      · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩))
        exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨mem_R t (ht j) h0, hbX⟩, hs⟩
      · refine mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_biUnion.mpr ⟨a, haX, ?_⟩⟩)
        refine mem_image.mpr ⟨b, ?_, hs⟩
        unfold Q; simp only [h0, ↓reduceIte]
        simp only [P, mem_filter, mem_range] at hbX ⊢
        exact ⟨hbX, hlt, hja⟩
    · subst heq
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨a, haX, by omega⟩)))
  have hA : #A ≤ ∑ j, d t j := card_biUnion_le.trans (sum_le_sum fun j _ => card_R t j)
  have hB : #B ≤ Nat.primeCounting X := card_image_le.trans (card_P X).le
  have hC : #C ≤ ∑ j, d t j * Nat.primeCounting X := by
    refine card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le.trans ?_)
    rw [card_product, card_P]; exact Nat.mul_le_mul_right _ (card_R t j)
  have hD : #D ≤ ∑ j, Nat.primeCounting X * (d t j + L t j) := by
    refine card_biUnion_le.trans (sum_le_sum fun j _ => card_biUnion_le.trans ?_)
    rw [← card_P X, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => card_image_le.trans (card_Q t X j p ?_)
    simp only [P, mem_filter] at hp; exact hp.2.two_le
  have key : ∑ j, d t j * Nat.primeCounting X + ∑ j, Nat.primeCounting X * (d t j + L t j) =
      Nat.primeCounting X * ∑ j, (2 * d t j + L t j) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  calc #((range (X + 1)).filter (fun N => Even N ∧ Covered t N))
      ≤ #(A ∪ B ∪ C ∪ D) := card_le_card hsub
    _ ≤ #A + #B + #C + #D := by
        refine (card_union_le _ _).trans ?_
        refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
        exact Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ ∑ j, d t j + Nat.primeCounting X * (1 + ∑ j, (2 * d t j + L t j)) := by
        rw [mul_add, mul_one, ← key]; omega

/-! ## Corollaries (unconditional: Mathlib's Chebyshev bound `π(x) ≤ (log 4 + ε) x / log x`) -/

open Classical in
/-- The covered count `Cov(X)`. -/
noncomputable def Cov (X : ℕ) : ℕ := #((range (X + 1)).filter (fun N => Even N ∧ Covered t N))

open Filter Topology in
/-- **Density zero.** `Cov(X) / X → 0`. -/
theorem cov_density_zero (ht : ∀ j, t j ≠ 0) :
    Tendsto (fun X : ℕ => (Cov t X : ℝ) / X) atTop (𝓝 0) := by
  set S : ℝ := ∑ j, d t j
  set T : ℝ := 1 + ∑ j, (2 * d t j + L t j)
  set c : ℝ := Real.log 4 + 1
  have hcheb : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ c * n / Real.log n := by
    have := tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le one_pos)
    filter_upwards [this] with n hn
    simpa using hn
  have hlog : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hup : Tendsto (fun n : ℕ => S / n + T * c * (Real.log n)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat S).add (hlog.const_mul (T * c))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [hcheb, eventually_gt_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    have h8 : (Cov t n : ℝ) ≤ S + T * Nat.primeCounting n := by
      have := theorem8 t ht n
      unfold Cov; simp only [S, T]; rw [mul_comm]; exact_mod_cast this
    have hT : 0 ≤ T := by positivity
    rw [div_le_iff₀ hn0]
    calc (Cov t n : ℝ) ≤ S + T * Nat.primeCounting n := h8
      _ ≤ S + T * (c * n / Real.log n) := by gcongr
      _ = (S / n + T * c * (Real.log n)⁻¹) * n := by field_simp

open Classical in
/-- **No finite family of polynomial terms supplies Goldbach witnesses for all large `N`.** -/
theorem not_eventually_covered (ht : ∀ j, t j ≠ 0) (N₀ : ℕ) :
    ¬ ∀ N, N₀ ≤ N → Even N → Covered t N := by
  intro hall
  have hlim := cov_density_zero t ht
  have hev : ∀ᶠ X : ℕ in Filter.atTop, (Cov t X : ℝ) / X < 1 / 4 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨X, hX, hXbig⟩ := (hev.and (Filter.eventually_ge_atTop (8 * N₀ + 8))).exists
  -- lower bound: the even N = 2 N₀ + 2 i, i < (X - 2 N₀) / 2, are all covered
  have hlow : (X - 2 * N₀) / 2 ≤ Cov t X := by
    unfold Cov
    have := card_le_card_of_injOn (s := range ((X - 2 * N₀) / 2))
      (t := (range (X + 1)).filter (fun N => Even N ∧ Covered t N)) (fun i => 2 * N₀ + 2 * i)
      (fun i hi => by
        simp only [coe_range, Set.mem_Iio] at hi
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
        exact ⟨by omega, ⟨N₀ + i, by ring⟩, hall _ (by omega) ⟨N₀ + i, by ring⟩⟩)
      (fun i _ j _ h => by simp only at h; omega)
    simpa using this
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [div_lt_iff₀ hX0] at hX
  have h1 : ((X - 2 * N₀) / 2 : ℕ) * 4 + 8 * N₀ + 8 ≥ 2 * X := by omega
  have h2 : (((X - 2 * N₀) / 2 : ℕ) : ℝ) ≤ Cov t X := by exact_mod_cast hlow
  have h3 : (X : ℝ) ≥ 8 * N₀ + 8 := by exact_mod_cast hXbig
  have h1' : ((((X - 2 * N₀) / 2 : ℕ)) : ℝ) * 4 + 8 * N₀ + 8 ≥ 2 * X := by exact_mod_cast h1
  nlinarith

end GoldbachObservations.V21Theorem8
