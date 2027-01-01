import GoldbachObservations.V22Q.SKD1

/-!
# SK-D Theorem 2 in general (v22 run, proof/BP15/PROOFS.md (c))

For every `j ≥ 2` and every `x : ℕ → ZMod 2` with `x 0 = 0`:
`(Gam^[2^j] x) k = x k` for `k ≤ 2^j + 1`, and `(Gam^[2^j] x) (2^j + 2) = x (2^j + 2) + x 1`.

Proof. Below weight `2^j + 2` the polynomial `N j k` has at most the monomials `y_1^k` and
`y_1^(k-2) y_2` (`surv2`), so the theorem is the statement `α j = 0`, `a j = 1`, `β j 2 = 0` about
three coefficients. With `β j m` = coefficient of `y_1^(2^j) y_m` in `N j (2^j + m)`, we prove by
induction on `j ≥ 2`: `α j = 0`, `a j = 1`, `β j m = [m ≥ 5]` for all `m ≥ 2`.
The step evaluates `N (j+1) = Gam^[2^j] ∘ Gam^[2^j] - id` at `e = 1 + t` (over `ZMod 2`) and at
`e + ε t^m` over the dual numbers `ZMod 2[ε]`, where only two monomials survive by weight and
degree; it gives `a (j+1) = β j (2^j+2)`, `α (j+1) = 0` and `β (j+1) m = β j m * β j (2^j+m)`.
The base `j = 2` is a finite computation (`m ≤ 8` directly, `m ≥ 9` through the linear response
`t^m ↦ t^m Π`, a fixed polynomial).
-/

open MvPolynomial V22Q_SKD1

namespace V22Q_SKD2

/-! ### Evaluation as a sum over monomials -/

lemma aeval_sum {S : Type*} [CommRing S] [Algebra (ZMod 2) S] (x : ℕ → S) (p : R) :
    aeval x p = ∑ s ∈ p.support, algebraMap (ZMod 2) S (p.coeff s) * s.prod (fun i k => x i ^ k) := by
  conv_lhs => rw [as_sum p]
  rw [map_sum]
  simp only [aeval_monomial]

lemma prod_zero_of {S : Type*} [CommRing S] (x : ℕ → S) (s : ℕ →₀ ℕ) {i : ℕ}
    (hi : i ∈ s.support) (h0 : x i = 0) : s.prod (fun i k => x i ^ k) = 0 :=
  Finset.prod_eq_zero hi (by simp [h0, zero_pow (Finsupp.mem_support_iff.mp hi)])

/-- for `s 0 = 0`: `weight = degree + ∑ s_i (i - 1)` -/
lemma weight_eq (s : ℕ →₀ ℕ) (h0 : s 0 = 0) :
    Finsupp.weight w s = s.degree + ∑ i ∈ s.support, s i * (i - 1) := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have : i ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.mp hi) h0
  simp only [w, smul_eq_mul]
  cases i with
  | zero => exact absurd rfl this
  | succ i => simp; ring

lemma degree_le_weight (s : ℕ →₀ ℕ) (h0 : s 0 = 0) : s.degree ≤ Finsupp.weight w s := by
  rw [weight_eq s h0]; omega

/-- monomials with `weight ≤ degree + 1` and no `y_0` -/
lemma comb1 (s : ℕ →₀ ℕ) (h0 : s 0 = 0) (h : Finsupp.weight w s ≤ s.degree + 1) :
    s = Finsupp.single 1 s.degree ∨ s = Finsupp.single 1 (s.degree - 1) + Finsupp.single 2 1 := by
  rw [weight_eq s h0] at h
  have hsum : ∑ i ∈ s.support, s i * (i - 1) ≤ 1 := by omega
  have hbig : ∀ i, 3 ≤ i → s i = 0 := by
    intro i hi
    by_contra hne
    have hmem : i ∈ s.support := Finsupp.mem_support_iff.mpr hne
    have := Finset.single_le_sum (f := fun i => s i * (i - 1)) (fun _ _ => Nat.zero_le _) hmem
    have : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr hne
    have : 2 ≤ i - 1 := by omega
    nlinarith
  have h2 : s 2 ≤ 1 := by
    by_contra hne
    have hmem : 2 ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
    have := Finset.single_le_sum (f := fun i => s i * (i - 1)) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hdeg : s.degree = s 1 + s 2 := by
    rw [Finsupp.degree_apply]
    have hsub : s.support ⊆ {1, 2} := by
      intro i hi
      have := Finsupp.mem_support_iff.mp hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      rcases Nat.lt_or_ge i 3 with h3 | h3
      · interval_cases i <;> simp_all
      · exact this (hbig i h3)
    rw [Finset.sum_subset hsub (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
    simp
  have hext : ∀ c, s 2 = c → s = Finsupp.single 1 (s 1) + Finsupp.single 2 c := by
    intro c hc
    ext i
    rw [add_apply, Finsupp.single_apply, Finsupp.single_apply]
    rcases Nat.lt_or_ge i 3 with h3 | h3
    · interval_cases i <;> simp [h0, hc]
    · rw [hbig i h3, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; rfl
  rcases Nat.lt_or_ge (s 2) 1 with hs | hs
  · left
    have e := hext 0 (by omega)
    rw [hdeg, show s 2 = 0 by omega, add_zero]
    simpa using e
  · right
    rw [hdeg, show s 2 = 1 by omega, Nat.add_sub_cancel]
    exact hext 1 (by omega)

lemma wt1 (n : ℕ) : Finsupp.weight w (Finsupp.single 1 n) = n := by
  simp [Finsupp.weight_single, w]

lemma wt12 (n : ℕ) : Finsupp.weight w (Finsupp.single 1 n + Finsupp.single 2 1) = n + 2 := by
  simp [Finsupp.weight_single, w]

/-- below weight `degree + 2`: only `y_1^k` and `y_1^(k-2) y_2` survive at points with `x 0 = 0` -/
lemma surv2 {S : Type*} [CommRing S] [Algebra (ZMod 2) S] (p : R) (k : ℕ)
    (hw : IsWeightedHomogeneous w p k) (hd : p ∈ F (k - 1)) (x : ℕ → S) (hx0 : x 0 = 0) :
    aeval x p = algebraMap (ZMod 2) S (p.coeff (Finsupp.single 1 k)) * x 1 ^ k +
      algebraMap (ZMod 2) S (p.coeff (Finsupp.single 1 (k - 2) + Finsupp.single 2 1)) *
        (x 1 ^ (k - 2) * x 2) := by
  classical
  rw [aeval_sum]
  set S1 : ℕ →₀ ℕ := Finsupp.single 1 k
  set S2 : ℕ →₀ ℕ := Finsupp.single 1 (k - 2) + Finsupp.single 2 1
  have hterm : ∀ s ∈ p.support, algebraMap (ZMod 2) S (p.coeff s) * s.prod (fun i k => x i ^ k) =
      (if s = S1 then algebraMap (ZMod 2) S (p.coeff S1) * x 1 ^ k else 0) +
      (if s = S2 then algebraMap (ZMod 2) S (p.coeff S2) * (x 1 ^ (k - 2) * x 2) else 0) := by
    intro s hs
    by_cases h0 : s 0 = 0
    · have hws := hw (mem_support_iff.mp hs)
      have hds := hd s hs
      have hle : Finsupp.weight w s ≤ s.degree + 1 := by omega
      rcases comb1 s h0 hle with e | e
      · have hk : s.degree = k := by
          have := congrArg (Finsupp.weight w) e
          rw [hws, wt1] at this; omega
        have hs1 : s = S1 := by rw [e, hk]
        have hne : s ≠ S2 := by
          intro h2; rw [hs1] at h2
          have := congrArg (fun f : ℕ →₀ ℕ => f 2) h2
          simp [S1, S2] at this
        rw [ite_eq_left hs1, ite_eq_right hne, add_zero, hs1]
        simp [S1]
      · have hk : s.degree - 1 + 2 = k := by
          have := congrArg (Finsupp.weight w) e
          rw [hws, wt12] at this; omega
        have hs2 : s = S2 := by
          rw [e]; simp only [S2]; congr 2; omega
        have hne : s ≠ S1 := by
          intro h1; rw [hs2] at h1
          have := congrArg (fun f : ℕ →₀ ℕ => f 2) h1
          simp [S1, S2] at this
        rw [ite_eq_right hne, ite_eq_left hs2, zero_add, hs2]
        simp only [S2]
        rw [Finsupp.prod_add_index (by simp) (by intros; rw [pow_add]),
          Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one]
    · have hmem : 0 ∈ s.support := Finsupp.mem_support_iff.mpr h0
      rw [prod_zero_of x s hmem hx0, mul_zero]
      have n1 : s ≠ S1 := by rintro rfl; simp [S1] at h0
      have n2 : s ≠ S2 := by rintro rfl; simp [S2] at h0
      simp [n1, n2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  congr 1
  · split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h]; simp
  · split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h]; simp


/-! ### Weight lemmas for single monomials -/

lemma wt_ge_mem (s : ℕ →₀ ℕ) {i : ℕ} (hi : i ∈ s.support) : s i * i ≤ Finsupp.weight w s := by
  have := Finset.single_le_sum (f := fun l => s l * l) (fun _ _ => Nat.zero_le _) hi
  simpa [Finsupp.weight_apply, Finsupp.sum, w] using this

lemma ex_ge (s : ℕ →₀ ℕ) {i : ℕ} (hi : i ∈ s.support) : s i * (i - 1) ≤ ∑ l ∈ s.support, s l * (l - 1) :=
  Finset.single_le_sum (f := fun l => s l * (l - 1)) (fun _ _ => Nat.zero_le _) hi

lemma wt_eq_deg (s : ℕ →₀ ℕ) (h0 : s 0 = 0) (h : Finsupp.weight w s ≤ s.degree) :
    s = Finsupp.single 1 s.degree := by
  rcases comb1 s h0 (by omega) with e | e
  · exact e
  · exfalso
    have := congrArg (Finsupp.weight w) e
    rw [wt12] at this; omega

/-- monomials on the boundary `weight = L + d - 1` that use a variable `≥ L` -/
lemma bdry (s : ℕ →₀ ℕ) (h0 : s 0 = 0) {i L d : ℕ} (hi : i ∈ s.support) (hLi : L ≤ i) (hL : 2 ≤ L)
    (hw : Finsupp.weight w s + 1 = L + d) (hd : d ≤ s.degree) :
    s = Finsupp.single 1 (d - 1) + Finsupp.single L 1 := by
  classical
  rw [weight_eq s h0] at hw
  have hsi : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have h1 := ex_ge s hi
  have hi1 : 1 ≤ i - 1 := by omega
  have : i - 1 ≤ s i * (i - 1) := by nlinarith
  have hdeg : s.degree = d := by omega
  have hsi1 : s i = 1 := by
    by_contra hne
    have : 2 * (i - 1) ≤ s i * (i - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hiL : i = L := by rw [hsi1] at h1; omega
  subst hiL
  have hother : ∀ l ∈ s.support, l ≠ i → l = 1 := by
    intro l hl hne
    have hsub : ({l, i} : Finset ℕ) ⊆ s.support := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => s l * (l - 1)) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne, hsi1] at this
    have hl0 : l ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.mp hl) h0
    have hsl : 1 ≤ s l := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl)
    by_contra hl1
    have : 1 ≤ s l * (l - 1) := Nat.one_le_iff_ne_zero.mpr (by
      apply Nat.mul_ne_zero <;> omega)
    omega
  have hsub : s.support ⊆ {1, i} := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h : l = i
    · right; exact h
    · left; exact hother l hl h
  have hi1' : i ≠ 1 := by omega
  have hdeg' : s.degree = s 1 + s i := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsub (fun l _ hl => Finsupp.notMem_support_iff.mp hl),
      Finset.sum_pair (Ne.symm hi1')]
  ext n
  rw [add_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h1n hin hin
  · exact absurd (hin.symm.trans h1n) hi1'
  · subst h1n; omega
  · subst hin; simp [hsi1]
  · by_contra hne
    have hmem : n ∈ s.support := Finsupp.mem_support_iff.mpr (by simpa using hne)
    rcases Finset.mem_insert.mp (hsub hmem) with h | h
    · exact h1n h
    · exact hin (Finset.mem_singleton.mp h)

/-! ### Evaluation lemmas for isobaric polynomials -/

section eval
variable {S : Type*} [CommRing S] [Algebra (ZMod 2) S]

lemma pr_congr (x x' : ℕ → S) (s : ℕ →₀ ℕ) (h : ∀ i ∈ s.support, x i = x' i) :
    s.prod (fun i k => x i ^ k) = s.prod (fun i k => x' i ^ k) :=
  Finset.prod_congr rfl (fun i hi => by show x i ^ s i = x' i ^ s i; rw [h i hi])

lemma eval_congr (x x' : ℕ → S) (p : R)
    (h : ∀ s ∈ p.support, s.prod (fun i k => x i ^ k) = s.prod (fun i k => x' i ^ k)) :
    aeval x p = aeval x' p := by
  rw [aeval_sum, aeval_sum]
  exact Finset.sum_congr rfl (fun s hs => by rw [h s hs])

/-- only the variables up to the weight matter -/
lemma eval_trunc {q : R} {W : ℕ} (hq : IsWeightedHomogeneous w q W) (x x' : ℕ → S)
    (h : ∀ i ≤ W, x i = x' i) : aeval x q = aeval x' q := by
  refine eval_congr x x' q (fun s hs => pr_congr x x' s (fun i hi => h i ?_))
  have h1 := wt_ge_mem s hi
  rw [hq (mem_support_iff.mp hs)] at h1
  have : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  nlinarith

/-- weight below degree: the value is zero -/
lemma eval_vanish {q : R} {W d : ℕ} (hq : IsWeightedHomogeneous w q W) (hd : q ∈ F d) (hW : W < d)
    (x : ℕ → S) (hx0 : x 0 = 0) : aeval x q = 0 := by
  rw [aeval_sum]
  refine Finset.sum_eq_zero (fun s hs => ?_)
  by_cases h0 : s 0 = 0
  · have := degree_le_weight s h0
    rw [hq (mem_support_iff.mp hs)] at this
    have := hd s hs
    omega
  · rw [prod_zero_of x s (Finsupp.mem_support_iff.mpr h0) hx0, mul_zero]

/-- points that agree below `L` agree below the boundary weight `L + d - 1` -/
lemma eval_below {q : R} {W d L : ℕ} (hq : IsWeightedHomogeneous w q W) (hd : q ∈ F d)
    (hW : W + 1 < L + d) (hL : 1 ≤ L) (x x' : ℕ → S) (hx : ∀ i < L, x i = x' i) (hx0 : x 0 = 0) :
    aeval x q = aeval x' q := by
  refine eval_congr x x' q (fun s hs => ?_)
  by_cases h0 : s 0 = 0
  · by_cases hall : ∀ i ∈ s.support, i < L
    · exact pr_congr x x' s (fun i hi => hx i (hall i hi))
    · push Not at hall
      obtain ⟨i, hi, hLi⟩ := hall
      exfalso
      have hw := weight_eq s h0
      rw [hq (mem_support_iff.mp hs)] at hw
      have h1 := ex_ge s hi
      have : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      have : i - 1 ≤ s i * (i - 1) := by nlinarith
      have := hd s hs
      omega
  · have hm := Finsupp.mem_support_iff.mpr h0
    rw [prod_zero_of x s hm hx0, prod_zero_of x' s hm (by rw [← hx 0 hL]; exact hx0)]

/-- on the boundary weight only `y_1^(d-1) y_L` can tell the two points apart -/
lemma eval_bdry {q : R} {W d L : ℕ} (hq : IsWeightedHomogeneous w q W) (hd : q ∈ F d)
    (hW : W + 1 = L + d) (hL : 2 ≤ L) (x x' : ℕ → S) (hx : ∀ i < L, x i = x' i)
    (hx0 : x 0 = 0) :
    aeval x q = aeval x' q + algebraMap (ZMod 2) S (q.coeff (Finsupp.single 1 (d - 1) + Finsupp.single L 1)) *
      (x 1 ^ (d - 1) * (x L - x' L)) := by
  classical
  set T : ℕ →₀ ℕ := Finsupp.single 1 (d - 1) + Finsupp.single L 1 with hT
  have hprT : ∀ y : ℕ → S, T.prod (fun i k => y i ^ k) = y 1 ^ (d - 1) * y L := by
    intro y
    rw [hT, Finsupp.prod_add_index (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one]
  rw [← sub_eq_iff_eq_add', aeval_sum, aeval_sum, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [Finset.sum_eq_single T]
  · rw [hprT, hprT, hx 1 (by omega)]; ring
  · intro s hs hne
    by_cases h0 : s 0 = 0
    · by_cases hall : ∀ i ∈ s.support, i < L
      · rw [pr_congr x x' s (fun i hi => hx i (hall i hi)), sub_self, mul_zero]
      · push Not at hall
        obtain ⟨i, hi, hLi⟩ := hall
        exfalso; apply hne
        exact bdry s h0 hi hLi hL (by rw [hq (mem_support_iff.mp hs)]; exact hW) (hd s hs)
    · have hm := Finsupp.mem_support_iff.mpr h0
      rw [prod_zero_of x s hm hx0, prod_zero_of x' s hm (by rw [← hx 0 (by omega)]; exact hx0),
        sub_self, mul_zero]
  · intro hT'
    rw [notMem_support_iff.mp hT']; simp

/-- weight equal to the least degree: only `y_1^W` -/
lemma eval_top {q : R} {W : ℕ} (hq : IsWeightedHomogeneous w q W) (hd : q ∈ F W) (x : ℕ → S)
    (hx0 : x 0 = 0) : aeval x q = algebraMap (ZMod 2) S (q.coeff (Finsupp.single 1 W)) * x 1 ^ W := by
  classical
  rw [aeval_sum, Finset.sum_eq_single (Finsupp.single 1 W)]
  · rw [Finsupp.prod_single_index (by simp)]
  · intro s hs hne
    by_cases h0 : s 0 = 0
    · exfalso; apply hne
      have hw := hq (mem_support_iff.mp hs)
      have hds := hd s hs
      have e := wt_eq_deg s h0 (by omega)
      have : s.degree = W := by
        have := congrArg (Finsupp.weight w) e
        rw [wt1, hw] at this; omega
      rw [e, this]
    · rw [prod_zero_of x s (Finsupp.mem_support_iff.mpr h0) hx0, mul_zero]
  · intro h; rw [notMem_support_iff.mp h]; simp

end eval

/-- the point `t` -/
def e1 : ℕ → ZMod 2 := fun i => if i = 1 then 1 else 0

lemma eval_e1 {q : R} {W : ℕ} (hq : IsWeightedHomogeneous w q W) :
    aeval e1 q = q.coeff (Finsupp.single 1 W) := by
  classical
  rw [aeval_sum, Finset.sum_eq_single (Finsupp.single 1 W)]
  · rw [Finsupp.prod_single_index (by simp)]; simp [e1]
  · intro s hs hne
    have : ∃ i ∈ s.support, i ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hne
      have hs1 : s = Finsupp.single 1 (s 1) := by
        ext n
        rw [Finsupp.single_apply]
        split_ifs with hn
        · subst hn; rfl
        · by_contra hne'
          exact hn (hall n (Finsupp.mem_support_iff.mpr hne'))
      have := congrArg (Finsupp.weight w) hs1
      rw [hq (mem_support_iff.mp hs), wt1] at this
      rw [hs1, ← this]
    obtain ⟨i, hi, hi1⟩ := this
    rw [prod_zero_of e1 s hi (by simp [e1, hi1]), mul_zero]
  · intro h; rw [notMem_support_iff.mp h]; simp

/-! ### Partial derivatives -/

lemma pderiv_iso {p : R} {K : ℕ} (hp : IsWeightedHomogeneous w p K) (i : ℕ) :
    IsWeightedHomogeneous w (pderiv i p) (K - i) := by
  intro t ht
  rw [coeff_pderiv] at ht
  have h1 : p.coeff (t + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul ht
  have := hp h1
  rw [map_add, Finsupp.weight_single] at this
  simp only [w, smul_eq_mul, one_mul] at this
  omega

lemma pderiv_F {p : R} {d : ℕ} (hp : p ∈ F d) (i : ℕ) : pderiv i p ∈ F (d - 1) := by
  intro t ht
  rw [mem_support_iff, coeff_pderiv] at ht
  have h1 : p.coeff (t + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul ht
  have := hp _ (mem_support_iff.mpr h1)
  rw [map_add, Finsupp.degree_single] at this
  omega

lemma coeff_pderiv1 (p : R) (W m : ℕ) (hm : m ≠ 1) :
    (pderiv m p).coeff (Finsupp.single 1 W) = p.coeff (Finsupp.single 1 W + Finsupp.single m 1) := by
  rw [coeff_pderiv, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hm)]
  simp


/-! ### Dual numbers: first-order response -/

abbrev D2 := DualNumber (ZMod 2)

open TrivSqZeroExt in
lemma fst_aeval (y : ℕ → D2) (p : R) : fst (aeval y p) = aeval (fun i => fst (y i)) p := by
  have : ((fstHom (ZMod 2) (ZMod 2) (ZMod 2)).comp (aeval y)) = aeval (fun i => fst (y i)) := by
    ext i; simp
  exact congrArg (fun f : R →ₐ[ZMod 2] ZMod 2 => f p) this

open TrivSqZeroExt in
/-- the chain rule at a dual point -/
lemma snd_aeval (y : ℕ → D2) (T : Finset ℕ) (hT : ∀ i ∉ T, snd (y i) = 0) (p : R) :
    snd (aeval y p) = ∑ i ∈ T, aeval (fun l => fst (y l)) (pderiv i p) * snd (y i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    rfl
  | add p q hp hq => simp only [map_add, snd_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, snd_mul, hp, fst_aeval]
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, op_smul_eq_mul]
    congr 1
    · by_cases hn : n ∈ T
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hb; simp [Pi.single_apply, hb.symm]
        · intro h; exact absurd hn h
      · rw [hT n hn, mul_zero]
        refine (Finset.sum_eq_zero (fun i hi => ?_)).symm
        have : n ≠ i := fun h => hn (h ▸ hi)
        simp [Pi.single_apply, this]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)


/-! ### Iterates -/

lemma z2 (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

lemma G_eq {S : Type*} [CommRing S] [Algebra (ZMod 2) S] (j : ℕ) (x : ℕ → S) (k : ℕ) :
    (Gam^[2 ^ j] x) k = x k + aeval x (N j k) := by
  rw [iter_eq_aeval]
  have : (Gam^[2 ^ j] (X : ℕ → R)) k = X k + N j k := by simp [N]
  rw [this, map_add, aeval_X]

lemma iter_split {S : Type*} [CommRing S] (j : ℕ) (x : ℕ → S) :
    Gam^[2 ^ (j + 1)] x = Gam^[2 ^ j] (Gam^[2 ^ j] x) := by
  rw [pow_succ, mul_two, Function.iterate_add_apply]

open TrivSqZeroExt in
lemma fst_iter (y : ℕ → D2) (n k : ℕ) : fst ((Gam^[n] y) k) = (Gam^[n] (fun i => fst (y i))) k := by
  have := congrFun (map_Gam_iter (fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom n y) k
  simpa using this

open TrivSqZeroExt in
lemma snd_Gam (y : ℕ → D2) (k : ℕ) : snd (Gam y k) = snd (y k) +
    ∑ a ∈ Finset.Icc 1 (k / 2), (fst (y a) * snd (y (k - a)) + snd (y a) * fst (y (k - a))) := by
  simp only [Gam, snd_add, snd_sum, snd_mul, smul_eq_mul, op_smul_eq_mul]

open TrivSqZeroExt in
/-- the point `t + ε t^m` -/
def xh (m : ℕ) : ℕ → D2 := fun i => inl (e1 i) + inr (if i = m then 1 else 0)

open TrivSqZeroExt in
lemma fst_xh (m : ℕ) : (fun i => fst (xh m i)) = e1 := by
  funext i; simp only [xh]; split_ifs <;> simp

open TrivSqZeroExt in
lemma snd_xh (m i : ℕ) : snd (xh m i) = if i = m then 1 else 0 := by
  simp only [xh]; split_ifs <;> simp

open TrivSqZeroExt in
lemma snd_xh_eval (m : ℕ) (p : R) : snd (aeval (xh m) p) = aeval e1 (pderiv m p) := by
  rw [snd_aeval (xh m) {m} (fun i hi => by
      rw [snd_xh]; exact ite_eq_right_iff.mpr (fun h => absurd (Finset.mem_singleton.mpr h) hi)),
    Finset.sum_singleton, fst_xh, snd_xh, ite_eq_left rfl, mul_one]

/-- the coefficient of `y_1^(2^j) y_m` in `N j (2^j + m)` -/
noncomputable def beta (j m : ℕ) : ZMod 2 := (N j (2 ^ j + m)).coeff (Finsupp.single 1 (2 ^ j) + Finsupp.single m 1)

lemma beta_eq (j m : ℕ) (hm : m ≠ 1) : aeval e1 (pderiv m (N j (2 ^ j + m))) = beta j m := by
  rw [eval_e1 (pderiv_iso (N_isobaric j _) m), Nat.add_sub_cancel,
    coeff_pderiv1 _ _ _ hm]
  rfl

lemma e1_zero : e1 0 = 0 := by simp [e1]

lemma low_vanish (j m i : ℕ) (hi : i < 2 ^ j + m) : aeval e1 (pderiv m (N j i)) = 0 :=
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  eval_vanish (pderiv_iso (N_isobaric j i) m) (pderiv_F (N_mem j i) m) (by omega) e1 e1_zero

open TrivSqZeroExt in
lemma snd_top (j m : ℕ) (hm : 2 ≤ m) : snd ((Gam^[2 ^ j] (xh m)) (2 ^ j + m)) = beta j m := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [G_eq, snd_add, snd_xh, ite_eq_right_iff.mpr (fun h => by omega),
    zero_add, snd_xh_eval, beta_eq j m (by omega)]

/-! ### The induction on `j` -/

def HA (j : ℕ) : Prop :=
  (∀ k ≤ 2 ^ j + 1, (Gam^[2 ^ j] e1) k = e1 k) ∧ (Gam^[2 ^ j] e1) (2 ^ j + 2) = 1

def HB (j : ℕ) : Prop := ∀ m, 2 ≤ m → beta j m = if 5 ≤ m then 1 else 0

lemma stepA (j : ℕ) (hA : HA j) (hb : beta j (2 ^ j + 2) = 1) : HA (j + 1) := by
  have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  set b := Gam^[2 ^ j] e1 with hbdef
  have hx : ∀ i < 2 ^ j + 2, b i = e1 i := fun i hi => hA.1 i (by omega)
  have hb0 : b 0 = 0 := by rw [hx 0 (by omega)]; exact e1_zero
  have key : ∀ K, (Gam^[2 ^ (j + 1)] e1) K = e1 K + aeval b (N j K) + aeval e1 (N j K) := by
    intro K
    rw [iter_split, G_eq, ← hbdef, hbdef, G_eq, ← hbdef]
    ring
  constructor
  · intro k hk
    rw [key, eval_below (N_isobaric j k) (N_mem j k) (by omega) (by omega) b e1 hx hb0, add_assoc, z2,
      add_zero]
  · rw [key, eval_bdry (N_isobaric j _) (N_mem j _) (by omega) (by omega) b e1 hx hb0]
    have hc : (N j (2 ^ (j + 1) + 2)).coeff (Finsupp.single 1 (2 ^ j + 1 - 1) + Finsupp.single (2 ^ j + 2) 1)
        = beta j (2 ^ j + 2) := by
      rw [beta, show 2 ^ j + 1 - 1 = 2 ^ j by omega, show 2 ^ (j + 1) + 2 = 2 ^ j + (2 ^ j + 2) by omega]
    have hA2 : b (2 ^ j + 2) = 1 := hA.2
    rw [hc, hb, hx 1 (by omega), hA2]
    have e0 : e1 (2 ^ (j + 1) + 2) = 0 := by simp [e1]
    have e2 : e1 (2 ^ j + 2) = 0 := by simp [e1]
    have e11 : e1 1 = 1 := by simp [e1]
    rw [e0, e2, e11, one_pow, map_one, one_mul, one_mul, sub_zero, zero_add]
    have : ∀ a : ZMod 2, a + 1 + a = 1 := by decide
    exact this _


open TrivSqZeroExt in
lemma stepB (j : ℕ) (hA : HA j) (m : ℕ) (hm : 2 ≤ m) :
    beta (j + 1) m = beta j m * beta j (2 ^ j + m) := by
  classical
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
  set K := 2 ^ (j + 1) + m with hK
  set L' := 2 ^ j + m with hL'
  set b := Gam^[2 ^ j] e1 with hbdef
  set yh := Gam^[2 ^ j] (xh m) with hyh
  have hx : ∀ i < 2 ^ j + 2, b i = e1 i := fun i hi => hA.1 i (by omega)
  have hfst : ∀ i, fst (yh i) = b i := fun i => by rw [hyh, fst_iter, fst_xh]
  have hu : ∀ i, snd (yh i) = (if i = m then 1 else 0) + aeval e1 (pderiv m (N j i)) := by
    intro i; rw [hyh, G_eq, snd_add, snd_xh, snd_xh_eval]
  have hu0 : ∀ i, i ≠ m → i < L' → snd (yh i) = 0 := by
    intro i hi hiL
    rw [hu, ite_eq_right_iff.mpr (fun h => absurd h hi), low_vanish j m i hiL, zero_add]
  have huL : snd (yh L') = beta j m := by
    rw [hu, ite_eq_right_iff.mpr (fun h => by omega), zero_add, hL', beta_eq j m (by omega)]
  have hum : snd (yh m) = 1 := by
    rw [hu, ite_eq_left rfl, low_vanish j m m (by omega), add_zero]
  have huK : snd (yh K) = aeval e1 (pderiv m (N j K)) := by
    rw [hu, ite_eq_right_iff.mpr (fun h => by omega), zero_add]
  -- left side through the top coefficient at level j + 1
  have hL : snd ((Gam^[2 ^ (j + 1)] (xh m)) K) = beta (j + 1) m := snd_top (j + 1) m hm
  rw [← hL, iter_split, ← hyh, G_eq, snd_add, huK]
  -- truncate
  set yt : ℕ → D2 := fun i => if i ≤ K then yh i else 0 with hyt
  rw [eval_trunc (N_isobaric j K) yh yt (fun i hi => by simp [hyt, hi])]
  have hbt : (fun l => fst (yt l)) = fun l => if l ≤ K then b l else 0 := by
    funext l; simp only [hyt]; split_ifs <;> simp [hfst]
  have hT : ∀ i ∉ insert m (Finset.Icc L' K), snd (yt i) = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_Icc, not_or, not_and] at hi
    simp only [hyt]
    split_ifs with hiK
    · exact hu0 i hi.1 (by by_contra h; exact absurd hiK (by have := hi.2 (by omega); omega))
    · rfl
  rw [snd_aeval yt _ hT, hbt, Finset.sum_insert (by simp; omega)]
  set bt : ℕ → ZMod 2 := fun l => if l ≤ K then b l else 0 with hbtdef
  have hbtx : ∀ i < 2 ^ j + 2, bt i = e1 i := fun i hi => by
    simp only [hbtdef]; rw [ite_eq_left (by omega)]; exact hx i hi
  have hbt0 : bt 0 = 0 := by rw [hbtx 0 (by omega)]; exact e1_zero
  -- the `m` term
  have tm : aeval bt (pderiv m (N j K)) * snd (yt m) = aeval e1 (pderiv m (N j K)) := by
    have : snd (yt m) = 1 := by simp only [hyt]; rw [ite_eq_left (by omega)]; exact hum
    rw [this, mul_one]
    exact eval_below (pderiv_iso (N_isobaric j K) m) (pderiv_F (N_mem j K) m) (by omega) (by omega)
      bt e1 hbtx hbt0
  -- the sum over `[L', K]`
  have ts : ∑ i ∈ Finset.Icc L' K, aeval bt (pderiv i (N j K)) * snd (yt i) =
      beta j L' * beta j m := by
    rw [Finset.sum_eq_single L']
    · have hyL : snd (yt L') = beta j m := by
        simp only [hyt]; rw [ite_eq_left (by omega)]; exact huL
      rw [hyL, eval_top (pderiv_iso (N_isobaric j K) L') (by
          have := pderiv_F (N_mem j K) L'
          rwa [show 2 ^ j + 1 - 1 = K - L' by omega] at this) bt hbt0,
        hbtx 1 (by omega), coeff_pderiv1 _ _ _ (by omega)]
      have : (N j K).coeff (Finsupp.single 1 (K - L') + Finsupp.single L' 1) = beta j L' := by
        rw [beta, show K - L' = 2 ^ j by omega, show K = 2 ^ j + L' by omega]
      rw [this]; simp [e1]
    · intro i hi hne
      simp only [Finset.mem_Icc] at hi
      rw [eval_vanish (pderiv_iso (N_isobaric j K) i) (pderiv_F (N_mem j K) i) (by omega) bt hbt0,
        zero_mul]
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩) h
  rw [tm, ts]
  have : ∀ a c d : ZMod 2, a + (a + c * d) = d * c := by decide
  exact this _ _ _


/-! ### The base `j = 2` -/

set_option maxRecDepth 100000 in
lemma HA2 : HA 2 := by
  have h : (∀ k ≤ 5, (Gam^[4] e1) k = e1 k) ∧ (Gam^[4] e1) 6 = 1 := by decide +kernel
  exact h

lemma gam_supp (c : ℕ → ZMod 2) (D : ℕ) (h : ∀ a, D < a → c a = 0) (k : ℕ) (hk : 2 * D < k) :
    Gam c k = 0 := by
  simp only [Gam]
  rw [h k (by omega), zero_add]
  refine Finset.sum_eq_zero (fun a ha => ?_)
  simp only [Finset.mem_Icc] at ha
  by_cases haD : D < a
  · rw [h a haD, zero_mul]
  · rw [h (k - a) (by omega), mul_zero]

lemma iter_supp (n : ℕ) : ∀ a, 2 ^ n < a → (Gam^[n] e1) a = 0 := by
  induction n with
  | zero => intro a ha; simp [e1]; omega
  | succ n ih =>
    intro a ha
    rw [Function.iterate_succ_apply']
    exact gam_supp _ (2 ^ n) ih a (by rw [pow_succ] at ha; omega)

/-- the response polynomial for far perturbations -/
def P : ℕ → ℕ → ZMod 2
  | 0, i => if i = 0 then 1 else 0
  | n + 1, i => P n i + ∑ a ∈ Finset.Icc 1 i, (Gam^[n] e1) a * P n (i - a)

open TrivSqZeroExt in
lemma resp (m : ℕ) (hm : 9 ≤ m) (n : ℕ) (hn : n ≤ 4) :
    ∀ k, snd ((Gam^[n] (xh m)) k) = if m ≤ k then P n (k - m) else 0 := by
  induction n with
  | zero =>
    intro k
    simp only [Function.iterate_zero, id, snd_xh, P]
    split_ifs <;> first | rfl | omega
  | succ n ih =>
    intro k
    have ih' := ih (by omega)
    have hc : ∀ a, 8 < a → (Gam^[n] e1) a = 0 := fun a ha =>
      iter_supp n a (lt_of_le_of_lt (by
        calc 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 8 := by norm_num) ha)
    rw [Function.iterate_succ_apply', snd_Gam]
    simp only [fst_iter, fst_xh, ih']
    have h2 : ∀ a ∈ Finset.Icc 1 (k / 2), (if m ≤ a then P n (a - m) else 0) * (Gam^[n] e1) (k - a) = 0 := by
      intro a ha
      simp only [Finset.mem_Icc] at ha
      split_ifs with h
      · rw [hc (k - a) (by omega), mul_zero]
      · rw [zero_mul]
    simp only [Finset.sum_add_distrib, Finset.sum_eq_zero h2, add_zero]
    by_cases hk : m ≤ k
    · rw [ite_eq_left hk, ite_eq_left hk, P]
      congr 1
      set i := k - m with hi
      set f : ℕ → ZMod 2 := fun a => (Gam^[n] e1) a * (if a ≤ i then P n (i - a) else 0) with hf
      have hL : ∑ a ∈ Finset.Icc 1 (k / 2), (Gam^[n] e1) a * (if m ≤ k - a then P n (k - a - m) else 0)
          = ∑ a ∈ Finset.Icc 1 (k / 2), f a := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        simp only [Finset.mem_Icc] at ha
        simp only [hf]
        by_cases h : a ≤ i
        · rw [ite_eq_left (by omega), ite_eq_left h, show k - a - m = i - a by omega]
        · rw [ite_eq_right_iff.mpr (fun h' => absurd (by omega) h), ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      have hR : ∑ a ∈ Finset.Icc 1 i, (Gam^[n] e1) a * P n (i - a) = ∑ a ∈ Finset.Icc 1 i, f a := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        simp only [Finset.mem_Icc] at ha
        simp only [hf, ite_eq_left ha.2]
      rw [hL, hR]
      have hsub1 : Finset.Icc 1 (min i 8) ⊆ Finset.Icc 1 (k / 2) := Finset.Icc_subset_Icc le_rfl (by omega)
      have hsub2 : Finset.Icc 1 (min i 8) ⊆ Finset.Icc 1 i := Finset.Icc_subset_Icc le_rfl (by omega)
      rw [← Finset.sum_subset hsub1 (fun a ha hna => ?_), ← Finset.sum_subset hsub2 (fun a ha hna => ?_)]
      · simp only [Finset.mem_Icc] at ha hna
        simp only [hf]
        rw [hc a (by omega), zero_mul]
      · simp only [Finset.mem_Icc] at ha hna
        simp only [hf]
        by_cases h8 : 8 < a
        · rw [hc a h8, zero_mul]
        · rw [ite_eq_right_iff.mpr (fun h' => absurd (by omega) hna), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => absurd h hk),
        zero_add]
      refine Finset.sum_eq_zero (fun a ha => ?_)
      simp only [Finset.mem_Icc] at ha
      rw [ite_eq_right_iff.mpr (fun h => absurd (by omega) hk), mul_zero]

set_option maxRecDepth 100000 in
lemma P44 : P 4 4 = 1 := by decide +kernel

set_option maxRecDepth 100000 in
lemma HB2 : HB 2 := by
  intro m hm
  rw [← snd_top 2 m hm]
  rcases Nat.lt_or_ge m 9 with h | h
  · interval_cases m <;> decide +kernel
  · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, resp m h 4 (by norm_num), ite_eq_left (by omega), ite_eq_left (by omega),
      show 4 + m - m = 4 by omega, P44]

/-! ### Theorem 2 -/

lemma main (j : ℕ) (hj : 2 ≤ j) : HA j ∧ HB j := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨HA2, HB2⟩
  | succ j hj ih =>
    obtain ⟨hA, hB⟩ := ih
    have hpos : 4 ≤ 2 ^ j := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    refine ⟨stepA j hA (by rw [hB _ (by omega), ite_eq_left (by omega)]), fun m hm => ?_⟩
    rw [stepB j hA m hm, hB m hm, hB _ (by omega)]
    by_cases h5 : 5 ≤ m
    · simp [h5, show 5 ≤ 2 ^ j + m by omega]
    · simp [h5]

lemma pow_z2 (a : ZMod 2) (n : ℕ) (hn : 1 ≤ n) : a ^ n = a := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;> simp

/-- SK-D Theorem 2 (BP15 (c)): for `j ≥ 2` and `x 0 = 0`, `2^j` steps of the parity transform fix
every coefficient up to `2^j + 1` and add `x 1` at `2^j + 2` -/
theorem theorem2 (j : ℕ) (hj : 2 ≤ j) (x : ℕ → ZMod 2) (hx0 : x 0 = 0) :
    (∀ k ≤ 2 ^ j + 1, (Gam^[2 ^ j] x) k = x k) ∧
      (Gam^[2 ^ j] x) (2 ^ j + 2) = x (2 ^ j + 2) + x 1 := by
  obtain ⟨hA, hB⟩ := main j hj
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hcoef : ∀ k, (N j k).coeff (Finsupp.single 1 k) = (Gam^[2 ^ j] e1) k - e1 k := by
    intro k
    rw [← eval_e1 (N_isobaric j k), G_eq]; ring
  constructor
  · intro k hk
    rw [G_eq]
    rcases Nat.lt_or_ge k (2 ^ j + 1) with h | h
    · rw [eval_vanish (N_isobaric j k) (N_mem j k) h x hx0, add_zero]
    · have hk' : k = 2 ^ j + 1 := by omega
      subst hk'
      rw [eval_top (N_isobaric j _) (N_mem j _) x hx0, hcoef, hA.1 _ le_rfl, sub_self, map_zero,
        zero_mul, add_zero]
  · rw [G_eq, surv2 (N j _) _ (N_isobaric j _) (by rw [show 2 ^ j + 2 - 1 = 2 ^ j + 1 by omega]; exact N_mem j _)
      x hx0, hcoef, hA.2]
    have hb2 := hB 2 le_rfl
    rw [ite_eq_right_iff.mpr (fun h => by omega)] at hb2
    have : (N j (2 ^ j + 2)).coeff (Finsupp.single 1 (2 ^ j + 2 - 2) + Finsupp.single 2 1) = 0 := by
      rw [show 2 ^ j + 2 - 2 = 2 ^ j by omega]; exact hb2
    rw [this]
    have e0 : e1 (2 ^ j + 2) = 0 := by simp [e1]
    rw [e0, sub_zero, pow_z2 _ _ (by omega)]
    simp

end V22Q_SKD2
