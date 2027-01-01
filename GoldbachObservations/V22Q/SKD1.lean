import Mathlib

/-!
# SK-D Theorem 1 in general (v22 run, proof/BP15/PROOFS.md (a), (b), (e))

The parity transform on `F = 1 + f`, `f = ∑_{k ≥ 1} x_k t^k` over `F_2`:
`G(F) = F + q(f)`, `q(f)_k = ∑_{1 ≤ a ≤ a', a + a' = k} x_a x_a'`. On coefficient sequences
`x : ℕ → ZMod 2` this is `Gam x k = x k + ∑_{1 ≤ a ≤ k/2} x a * x (k - a)`.

* `theorem1`: if `x a = 0` for all `a < v`, then `(Gam^[2^j] x) k = x k` for every `k < (2^j + 1) v`
  (all `j ≥ 0`, `v ≥ 1`).
* `fixed_iff`: `x` is fixed by `Gam` below `n + 1` iff `x = 0` there or `2 v > n` for `v` the least
  index with `x v = 1` (BP15 (e)).

Proof (BP15 polynomial model): in `R = F_2[y_1, y_2, ...]` put `N_j = Gam^[2^j](y) - y`.
(W) `N_{j,k}` is isobaric of weight `k`; (D) every monomial of `N_j` has degree `≥ 2^j + 1`, via
`N_{j+1} = φ(N_j) - N_j` with `φ = (y ↦ y + N_j)` and the substitution lemma `subst_mem`
(`a` of order `≥ e`, `h` of order `≥ D` ⟹ `φ a - a` of order `≥ e - 1 + D`).
Evaluation at `x` commutes with `Gam`.
-/

open MvPolynomial

namespace V22Q_SKD1

/-- the coefficient map of the parity transform, over any commutative ring -/
def Gam {S : Type*} [CommRing S] (c : ℕ → S) : ℕ → S :=
  fun k => c k + ∑ a ∈ Finset.Icc 1 (k / 2), c a * c (k - a)

lemma map_Gam {S T : Type*} [CommRing S] [CommRing T] (σ : S →+* T) (c : ℕ → S) :
    (fun k => σ (Gam c k)) = Gam (fun k => σ (c k)) := by
  funext k; simp [Gam, map_add, map_sum, map_mul]

lemma map_Gam_iter {S T : Type*} [CommRing S] [CommRing T] (σ : S →+* T) (m : ℕ) (c : ℕ → S) :
    (fun k => σ ((Gam^[m] c) k)) = Gam^[m] (fun k => σ (c k)) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, map_Gam]

abbrev R := MvPolynomial ℕ (ZMod 2)

/-- `Gam^[m]` on any sequence over a `ZMod 2`-algebra is the evaluation of the universal one -/
lemma iter_eq_aeval {S : Type*} [CommRing S] [Algebra (ZMod 2) S] (m : ℕ) (c : ℕ → S) (k : ℕ) :
    (Gam^[m] c) k = aeval c ((Gam^[m] (X : ℕ → R)) k) := by
  have := congrFun (map_Gam_iter (aeval c : R →ₐ[ZMod 2] S).toRingHom m (X : ℕ → R)) k
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at this
  rw [this]

/-! ### The order filtration -/

/-- polynomials all of whose monomials have degree `≥ d` -/
def F (d : ℕ) : Ideal R where
  carrier := {p | ∀ s ∈ p.support, d ≤ s.degree}
  add_mem' := by
    intro a b ha hb s hs
    classical
    rcases Finset.mem_union.mp (support_add hs) with h | h
    · exact ha s h
    · exact hb s h
  zero_mem' := by intro s hs; simp at hs
  smul_mem' := by
    intro c p hp s hs
    classical
    obtain ⟨s1, _, s2, h2, rfl⟩ := Finset.mem_add.mp (support_mul c p hs)
    rw [map_add]; have := hp s2 h2; omega

lemma mem_F {d : ℕ} {p : R} : p ∈ F d ↔ ∀ s ∈ p.support, d ≤ s.degree := Iff.rfl

lemma F_mul {a b : ℕ} {x y : R} (hx : x ∈ F a) (hy : y ∈ F b) : x * y ∈ F (a + b) := by
  intro s hs
  classical
  obtain ⟨s1, h1, s2, h2, rfl⟩ := Finset.mem_add.mp (support_mul x y hs)
  rw [map_add]; have := hx s1 h1; have := hy s2 h2; omega

lemma F_anti {a b : ℕ} (h : a ≤ b) {x : R} (hx : x ∈ F b) : x ∈ F a :=
  fun s hs => le_trans h (hx s hs)

lemma X_mem (i : ℕ) : (X i : R) ∈ F 1 := by
  intro s hs
  classical
  rw [support_X] at hs
  simp at hs; subst hs; simp

lemma monomial_mem (s : ℕ →₀ ℕ) (c : ZMod 2) : monomial s c ∈ F s.degree := by
  intro t ht
  classical
  have := support_monomial_subset ht
  simp at this; subst this; exact le_rfl

/-! ### The substitution lemma -/

section subst
variable (h : ℕ → R) (D : ℕ)

/-- the substitution `y_i ↦ y_i + h_i` -/
noncomputable def phi : R →ₐ[ZMod 2] R := aeval (fun i => X i + h i)

lemma subst_base (hh : ∀ i, h i ∈ F D) (a : R) : phi h a - a ∈ F D := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [phi]
  | add p q hp hq =>
    have : phi h (p + q) - (p + q) = (phi h p - p) + (phi h q - q) := by rw [map_add]; ring
    rw [this]; exact Ideal.add_mem _ hp hq
  | mul_X p n hp =>
    have : phi h (p * X n) - p * X n = (phi h p - p) * (X n + h n) + p * h n := by
      simp only [phi, map_mul, aeval_X]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (hh n))

lemma subst_monomial (hh : ∀ i, h i ∈ F D) (hD : 1 ≤ D) :
    ∀ n, ∀ s : ℕ →₀ ℕ, s.degree = n → ∀ c : ZMod 2,
      phi h (monomial s c) - monomial s c ∈ F (n - 1 + D) := by
  intro n
  induction n with
  | zero =>
    intro s hs c
    have : s = 0 := (Finsupp.degree_eq_zero_iff s).mp hs
    subst this
    simp [phi, ← C_apply]
  | succ n ih =>
    intro s hs c
    obtain ⟨i, hi⟩ : ∃ i, i ∈ s.support := by
      by_contra hne
      push Not at hne
      have : s = 0 := by ext j; by_contra hj; exact hne j (Finsupp.mem_support_iff.mpr hj)
      subst this; simp at hs
    have hsi : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    set s' := s - Finsupp.single i 1 with hs'
    have hsplit : s = s' + Finsupp.single i 1 := by
      ext j; simp only [hs', add_apply, Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have hdeg : s'.degree = n := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single] at this
      omega
    have hm : monomial s c = monomial s' c * X i := by
      rw [hsplit, monomial_add_single, pow_one]
    rw [hm]
    have e : phi h (monomial s' c * X i) - monomial s' c * X i =
        (phi h (monomial s' c) - monomial s' c) * (X i + h i) + monomial s' c * h i := by
      simp only [phi, map_mul, aeval_X]; ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have : s' = 0 := (Finsupp.degree_eq_zero_iff s').mp hdeg
        rw [this]
        simp [phi, ← C_apply]
      · have h1 := ih s' hdeg c
        have h2 : X i + h i ∈ F 1 := Ideal.add_mem _ (X_mem i) (F_anti hD (hh i))
        have := F_mul h1 h2
        exact F_anti (by omega) this
    · have := F_mul (monomial_mem s' c) (hh i)
      rw [hdeg] at this
      exact F_anti (by omega) this

/-- substitution lemma: order `≥ e` and `h` of order `≥ D ≥ 1` give `φ a - a` of order
`≥ e - 1 + D` -/
lemma subst_mem (hh : ∀ i, h i ∈ F D) (hD : 1 ≤ D) {e : ℕ} {a : R} (ha : a ∈ F e) :
    phi h a - a ∈ F (e - 1 + D) := by
  classical
  rw [as_sum a, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ (fun s hs => ?_)
  have := subst_monomial h D hh hD s.degree s rfl (a.coeff s)
  exact F_anti (by have := ha s hs; omega) this

end subst

/-! ### The universal iterate -/

/-- `N j = Gam^[2^j](y) - y` -/
noncomputable def N (j : ℕ) (k : ℕ) : R := (Gam^[2 ^ j] (X : ℕ → R)) k - X k

lemma two_eq_zero_R (p : R) : p + p = 0 := by
  have h2 : (C (2 : ZMod 2) : R) = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, C_0]
  calc p + p = C (2 : ZMod 2) * p := by rw [map_ofNat]; ring
    _ = 0 := by rw [h2, zero_mul]

lemma N_succ (j k : ℕ) : N (j + 1) k = phi (N j) (N j k) - N j k := by
  have hc : Gam^[2 ^ j] (X : ℕ → R) = fun i => X i + N j i := funext (fun i => by simp [N])
  calc N (j + 1) k = (Gam^[2 ^ j] (Gam^[2 ^ j] (X : ℕ → R))) k - X k := by
        simp only [N]; rw [pow_succ, mul_two, Function.iterate_add_apply]
    _ = aeval (Gam^[2 ^ j] (X : ℕ → R)) ((Gam^[2 ^ j] (X : ℕ → R)) k) - X k := by
        rw [iter_eq_aeval]
    _ = phi (N j) (X k + N j k) - X k := by rw [hc]; rfl
    _ = phi (N j) (N j k) - N j k := by
        simp only [map_add, phi, aeval_X]
        linear_combination two_eq_zero_R (N j k)

/-- (D): every monomial of `N j k` has degree `≥ 2^j + 1` -/
theorem N_mem (j : ℕ) : ∀ k, N j k ∈ F (2 ^ j + 1) := by
  induction j with
  | zero =>
    intro k
    simp only [N, pow_zero, Function.iterate_one, Gam, add_sub_cancel_left]
    refine Ideal.sum_mem _ (fun a _ => ?_)
    exact F_mul (X_mem a) (X_mem _)
  | succ j ih =>
    intro k
    rw [N_succ]
    have := subst_mem (N j) (2 ^ j + 1) ih (Nat.le_add_left 1 _) (ih k)
    have e : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [show 2 ^ (j + 1) + 1 = 2 ^ j + 1 - 1 + (2 ^ j + 1) by omega]
    exact this

/-! ### Weights -/

def w : ℕ → ℕ := fun i => i

lemma iter_isobaric (m : ℕ) : ∀ k, IsWeightedHomogeneous w ((Gam^[m] (X : ℕ → R)) k) k := by
  induction m with
  | zero => intro k; exact isWeightedHomogeneous_X (ZMod 2) w k
  | succ m ih =>
    intro k
    rw [Function.iterate_succ_apply']
    simp only [Gam]
    refine IsWeightedHomogeneous.add (ih k) ?_
    have : ∀ a ∈ Finset.Icc 1 (k / 2), IsWeightedHomogeneous w
        ((Gam^[m] (X : ℕ → R)) a * (Gam^[m] (X : ℕ → R)) (k - a)) k := by
      intro a ha
      have := (ih a).mul (ih (k - a))
      rw [show a + (k - a) = k by simp at ha; omega] at this
      exact this
    exact (weightedHomogeneousSubmodule (ZMod 2) w k).sum_mem this

lemma N_isobaric (j k : ℕ) : IsWeightedHomogeneous w (N j k) k :=
  (weightedHomogeneousSubmodule (ZMod 2) w k).sub_mem (iter_isobaric _ k)
    (isWeightedHomogeneous_X (ZMod 2) w k)

lemma weight_ge (s : ℕ →₀ ℕ) (v : ℕ) (hs : ∀ i ∈ s.support, v ≤ i) :
    v * s.degree ≤ Finsupp.weight w s := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finset.mul_sum, Finsupp.sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  simp only [w, smul_eq_mul]
  have := hs i hi
  nlinarith

/-- evaluation of `N j k` vanishes below weight `(2^j + 1) v` -/
lemma eval_N_zero (j k v : ℕ) (x : ℕ → ZMod 2) (hv : ∀ a < v, x a = 0)
    (hk : k < (2 ^ j + 1) * v) : aeval x (N j k) = 0 := by
  classical
  rw [as_sum (N j k), map_sum]
  refine Finset.sum_eq_zero (fun s hs => ?_)
  rw [aeval_monomial]
  have hw := N_isobaric j k (mem_support_iff.mp hs)
  have hd := N_mem j k s hs
  by_cases hall : ∀ i ∈ s.support, v ≤ i
  · have := weight_ge s v hall
    rw [hw] at this
    have : (2 ^ j + 1) * v ≤ v * s.degree := by nlinarith
    omega
  · push Not at hall
    obtain ⟨i, hi, hiv⟩ := hall
    have : (s.prod fun i k => x i ^ k) = 0 := by
      apply Finset.prod_eq_zero hi
      show x i ^ s i = 0
      rw [hv i hiv, zero_pow (Finsupp.mem_support_iff.mp hi)]
    rw [this, mul_zero]

/-- SK-D Theorem 1 -/
theorem theorem1 (j v : ℕ) (x : ℕ → ZMod 2) (hv : ∀ a < v, x a = 0) (k : ℕ)
    (hk : k < (2 ^ j + 1) * v) : (Gam^[2 ^ j] x) k = x k := by
  rw [iter_eq_aeval]
  have : (Gam^[2 ^ j] (X : ℕ → R)) k = X k + N j k := by simp [N]
  rw [this, map_add, aeval_X, eval_N_zero j k v x hv hk, add_zero]

/-! ### Fixed points (BP15 (e)) -/

/-- `Gam x k = x k` for all `k ≤ n` iff no `v` with `x v = 1`, `1 ≤ v`, `2v ≤ n`, is the least
nonzero index `≥ 1` -/
theorem fixed_iff (x : ℕ → ZMod 2) (hx0 : x 0 = 0) (n : ℕ) :
    (∀ k ≤ n, Gam x k = x k) ↔ ∀ v, 1 ≤ v → 2 * v ≤ n → (∀ a < v, x a = 0) → x v = 0 := by
  constructor
  · intro hfix v hv1 hvn hlow
    by_contra hne
    have hxv : x v = 1 := by
      have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact this _ hne
    have h := hfix (2 * v) hvn
    simp only [Gam, add_eq_left] at h
    rw [Finset.sum_eq_single v] at h
    · rw [show 2 * v - v = v by omega, hxv] at h; simp at h
    · intro a ha hav
      simp only [Finset.mem_Icc] at ha
      rcases Nat.lt_or_gt_of_ne hav with h1 | h1
      · rw [hlow a h1, zero_mul]
      · rw [hlow (2 * v - a) (by omega), mul_zero]
    · intro hv; simp at hv; omega
  · intro hno k hk
    simp only [Gam, add_eq_left]
    refine Finset.sum_eq_zero (fun a ha => ?_)
    simp only [Finset.mem_Icc] at ha
    by_contra hprod
    -- the least nonzero index
    have hex : ∃ u, 1 ≤ u ∧ x u ≠ 0 := ⟨a, ha.1, fun h => hprod (by rw [h, zero_mul])⟩
    classical
    let u := Nat.find hex
    have hu := Nat.find_spec hex
    have hmin : ∀ b < u, ¬ (1 ≤ b ∧ x b ≠ 0) := fun b hb => Nat.find_min hex hb
    have hua : u ≤ a := Nat.find_min' hex ⟨ha.1, fun h => hprod (by rw [h, zero_mul])⟩
    have hua' : u ≤ k - a := Nat.find_min' hex ⟨by omega, fun h => hprod (by rw [h, mul_zero])⟩
    have hlow : ∀ b < u, x b = 0 := by
      intro b hb
      rcases Nat.eq_zero_or_pos b with e | e
      · rw [e]; exact hx0
      · by_contra h; exact hmin b hb ⟨e, h⟩
    exact hu.2 (hno u hu.1 (by omega) hlow)

end V22Q_SKD1

#print axioms V22Q_SKD1.theorem1
#print axioms V22Q_SKD1.fixed_iff
