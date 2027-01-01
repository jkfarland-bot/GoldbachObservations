import GoldbachObservations.V22Q.SKD2

/-!
# SK-D Theorem 3 (exact order law for every valuation) and PT-APER (v22 run, SK-D NOTES2 s.11-12)

Let `x : ℕ → ZMod 2` have least nonzero index `v ≥ 1` (above `0`), and let `ρ = min(s, v)` where `s ≥ 1` is the
least `s` with `x (v + s) = 1`. Then for every `j ≥ 2`, `Gam^[2^j]` fixes every coefficient below
`(2^j + 1) v + ρ` and changes the one at `(2^j + 1) v + ρ` (`theorem3`). Also `val h_1 = 2v`, `val h_2 = 3v`
(`theorem3_one`, `theorem3_two`). Corollary (`pt_aper`): a sequence with `Gam^[p] x = x` for some `p ≥ 1` is zero
above index `0`, i.e. `{3}` is the only periodic set.

Proof. Points that agree up to `v + ρ` agree on all these coefficients (weights and degrees of `N j k`). For `ρ = v`
compare with the dilation of `t + x_(2v) t^2` and use Theorem 2 (`Gam` commutes with `t ↦ t^v`). For `ρ < v` compare
with `t^v + t^(v+ρ)`; the one new coefficient is the response to `ε t^(v+ρ)` over the dual numbers, which stays
`t^(v+ρ) Π_n(t^v)` exactly (disjoint supports), and its value is `P (2^j) (2^j) = 1`, read off Theorem 2's `β`.
-/

open MvPolynomial V22Q_SKD1 V22Q_SKD2

namespace V22Q_SKD3

/-! ### Weight lemmas with every variable `≥ v` -/

lemma wt_v (s : ℕ →₀ ℕ) (v : ℕ) (hs : ∀ l ∈ s.support, v ≤ l) :
    Finsupp.weight w s = v * s.degree + ∑ l ∈ s.support, s l * (l - v) := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have := hs l hl
  simp only [w, smul_eq_mul]
  obtain ⟨c, rfl⟩ : ∃ c, l = v + c := ⟨l - v, by omega⟩
  rw [Nat.add_sub_cancel_left]; ring

lemma exv_ge (s : ℕ →₀ ℕ) (v : ℕ) {i : ℕ} (hi : i ∈ s.support) :
    s i * (i - v) ≤ ∑ l ∈ s.support, s l * (l - v) :=
  Finset.single_le_sum (f := fun l => s l * (l - v)) (fun _ _ => Nat.zero_le _) hi

lemma bdry_v (s : ℕ →₀ ℕ) {v i L d : ℕ} (hs : ∀ l ∈ s.support, v ≤ l) (hi : i ∈ s.support)
    (hLi : L ≤ i) (hv : 1 ≤ v) (hvL : v < L) (hw : Finsupp.weight w s + v = d * v + L) (hd : d ≤ s.degree) :
    s = Finsupp.single v (d - 1) + Finsupp.single L 1 := by
  classical
  rw [wt_v s v hs] at hw
  have hsi : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have h1 := exv_ge s v hi
  have : i - v ≤ s i * (i - v) := by nlinarith
  have hvd : v * d ≤ v * s.degree := Nat.mul_le_mul_left v hd
  have hdeg : s.degree = d := by
    by_contra hne
    have : v * (d + 1) ≤ v * s.degree := Nat.mul_le_mul_left v (by omega)
    have : v * (d + 1) = v * d + v := by ring
    have : d * v = v * d := by ring
    have : v ≤ v * d + v := by omega
    omega
  have hdv : d * v = v * d := by ring
  rw [hdeg] at hw
  have hsi1 : s i = 1 := by
    by_contra hne
    have : 2 * (i - v) ≤ s i * (i - v) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hiL : i = L := by rw [hsi1] at h1; omega
  subst hiL
  have hother : ∀ l ∈ s.support, l ≠ i → l = v := by
    intro l hl hne
    have hsub : ({l, i} : Finset ℕ) ⊆ s.support := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => s l * (l - v)) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne, hsi1] at this
    have hlv := hs l hl
    have hsl : 1 ≤ s l := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl)
    by_contra hl1
    have : 1 ≤ s l * (l - v) := Nat.one_le_iff_ne_zero.mpr (by apply Nat.mul_ne_zero <;> omega)
    omega
  have hsub : s.support ⊆ {v, i} := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h : l = i
    · right; exact h
    · left; exact hother l hl h
  have hiv : i ≠ v := by omega
  have hdeg' : s.degree = s v + s i := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsub (fun l _ hl => Finsupp.notMem_support_iff.mp hl),
      Finset.sum_pair (Ne.symm hiv)]
  ext n
  rw [add_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h1n hin hin
  · exact absurd (hin.symm.trans h1n) hiv
  · subst h1n; omega
  · subst hin; simp [hsi1]
  · by_contra hne
    have hmem : n ∈ s.support := Finsupp.mem_support_iff.mpr (by simpa using hne)
    rcases Finset.mem_insert.mp (hsub hmem) with h | h
    · exact h1n h
    · exact hin (Finset.mem_singleton.mp h)

/-! ### Evaluation at points vanishing below `v` -/

section eval
variable {S : Type*} [CommRing S] [Algebra (ZMod 2) S]

lemma prod_low (x : ℕ → S) (v : ℕ) (hx0 : ∀ i < v, x i = 0) (s : ℕ →₀ ℕ)
    (h : ¬ ∀ l ∈ s.support, v ≤ l) : s.prod (fun i k => x i ^ k) = 0 := by
  push Not at h
  obtain ⟨l, hl, hlv⟩ := h
  exact prod_zero_of x s hl (hx0 l hlv)

/-- points that vanish below `v` and agree below `L` agree below weight `(d - 1) v + L` -/
lemma eval_below_v {q : R} {W d L v : ℕ} (hq : IsWeightedHomogeneous w q W) (hd : q ∈ F d)
    (hvL : v ≤ L) (hW : W + v < d * v + L) (x x' : ℕ → S) (hx : ∀ i < L, x i = x' i)
    (hx0 : ∀ i < v, x i = 0) : aeval x q = aeval x' q := by
  refine eval_congr x x' q (fun s hs => ?_)
  by_cases hsv : ∀ l ∈ s.support, v ≤ l
  · by_cases hall : ∀ i ∈ s.support, i < L
    · exact pr_congr x x' s (fun i hi => hx i (hall i hi))
    · push Not at hall
      obtain ⟨i, hi, hLi⟩ := hall
      exfalso
      have hw := wt_v s v hsv
      rw [hq (mem_support_iff.mp hs)] at hw
      have h1 := exv_ge s v hi
      have : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      have : i - v ≤ s i * (i - v) := by nlinarith
      have : v * d ≤ v * s.degree := Nat.mul_le_mul_left v (hd s hs)
      have : d * v = v * d := by ring
      omega
  · rw [prod_low x v hx0 s hsv, prod_low x' v (fun i hi => by rw [← hx i (by omega)]; exact hx0 i hi) s hsv]

/-- on the boundary weight `(d - 1) v + L` only `y_v^(d-1) y_L` tells the points apart -/
lemma eval_bdry_v {q : R} {W d L v : ℕ} (hq : IsWeightedHomogeneous w q W) (hd : q ∈ F d)
    (hv : 1 ≤ v) (hvL : v < L) (hW : W + v = d * v + L) (x x' : ℕ → S) (hx : ∀ i < L, x i = x' i)
    (hx0 : ∀ i < v, x i = 0) :
    aeval x q = aeval x' q + algebraMap (ZMod 2) S (q.coeff (Finsupp.single v (d - 1) + Finsupp.single L 1)) *
      (x v ^ (d - 1) * (x L - x' L)) := by
  classical
  set T : ℕ →₀ ℕ := Finsupp.single v (d - 1) + Finsupp.single L 1 with hT
  have hprT : ∀ y : ℕ → S, T.prod (fun i k => y i ^ k) = y v ^ (d - 1) * y L := by
    intro y
    rw [hT, Finsupp.prod_add_index (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one]
  have hx0' : ∀ i < v, x' i = 0 := fun i hi => by rw [← hx i (by omega)]; exact hx0 i hi
  rw [← sub_eq_iff_eq_add', V22Q_SKD2.aeval_sum, V22Q_SKD2.aeval_sum, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [Finset.sum_eq_single T]
  · rw [hprT, hprT, hx v hvL]; ring
  · intro s hs hne
    by_cases hsv : ∀ l ∈ s.support, v ≤ l
    · by_cases hall : ∀ i ∈ s.support, i < L
      · rw [pr_congr x x' s (fun i hi => hx i (hall i hi)), sub_self, mul_zero]
      · push Not at hall
        obtain ⟨i, hi, hLi⟩ := hall
        exfalso; apply hne
        exact bdry_v s hsv hi hLi hv hvL (by rw [hq (mem_support_iff.mp hs)]; exact hW) (hd s hs)
    · rw [prod_low x v hx0 s hsv, prod_low x' v hx0' s hsv, sub_self, mul_zero]
  · intro hT'
    rw [notMem_support_iff.mp hT']; simp

end eval

/-- the point `t^v` -/
def ev (v : ℕ) : ℕ → ZMod 2 := fun i => if i = v then 1 else 0

lemma eval_ev {q : R} {v n : ℕ} (hv : 1 ≤ v) (hq : IsWeightedHomogeneous w q (v * n)) :
    aeval (ev v) q = q.coeff (Finsupp.single v n) := by
  classical
  rw [V22Q_SKD2.aeval_sum, Finset.sum_eq_single (Finsupp.single v n)]
  · rw [Finsupp.prod_single_index (by simp)]; simp [ev]
  · intro s hs hne
    have : ∃ i ∈ s.support, i ≠ v := by
      by_contra hall
      push Not at hall
      apply hne
      have hs1 : s = Finsupp.single v (s v) := by
        ext n
        rw [Finsupp.single_apply]
        split_ifs with hn
        · subst hn; rfl
        · by_contra hne'
          exact hn (hall n (Finsupp.mem_support_iff.mpr hne'))
      have := congrArg (Finsupp.weight w) hs1
      rw [hq (mem_support_iff.mp hs), Finsupp.weight_single] at this
      simp only [w, smul_eq_mul] at this
      have : s v = n := by
        have h2 : v * n = v * s v := by rw [this]; ring
        exact (Nat.eq_of_mul_eq_mul_left (by omega) h2).symm
      rw [hs1, this]
    obtain ⟨i, hi, hiv⟩ := this
    rw [prod_zero_of (ev v) s hi (by simp [ev, hiv]), mul_zero]
  · intro h; rw [notMem_support_iff.mp h]; simp


/-! ### The substitution `t ↦ t^v` -/

lemma reindex {M : Type*} [AddCommMonoid M] (g : ℕ → M) (v : ℕ) (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, (if v ∣ a then g (a / v) else 0) = ∑ α ∈ Finset.Icc 1 (N / v), g α := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.succ_div]
    split_ifs with h
    · rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (N / v))]
    · rw [add_zero, add_zero]

/-- `t ↦ t^v` on coefficient sequences -/
def dil {S : Type*} [Zero S] (v : ℕ) (y : ℕ → S) : ℕ → S := fun k => if v ∣ k then y (k / v) else 0

lemma dil_mul {v : ℕ} (hv : 1 ≤ v) (i : ℕ) : v * i / v = i := Nat.mul_div_cancel_left i (by omega)

lemma gam_dil {S : Type*} [CommRing S] {v : ℕ} (hv : 1 ≤ v) (y : ℕ → S) :
    Gam (dil v y) = dil v (Gam y) := by
  funext k
  simp only [Gam]
  have hterm : ∀ a, dil v y a * dil v y (k - a) =
      if v ∣ a then y (a / v) * dil v y (k - v * (a / v)) else 0 := by
    intro a
    by_cases h1 : v ∣ a
    · rw [if_pos h1, Nat.mul_div_cancel' h1]; simp only [dil, if_pos h1]
    · simp only [dil, if_neg h1, zero_mul]
  simp_rw [hterm]
  rw [reindex (fun α => y α * dil v y (k - v * α)) v (k / 2)]
  by_cases hk : v ∣ k
  · obtain ⟨κ, rfl⟩ := hk
    have h2 : v * κ / 2 / v = κ / 2 := by
      rw [Nat.div_div_eq_div_mul, mul_comm 2 v, Nat.mul_div_mul_left _ _ (by omega)]
    rw [h2]
    simp only [dil, dvd_mul_right, if_true, dil_mul hv]
    congr 1
    refine Finset.sum_congr rfl (fun α hα => ?_)
    simp only [Finset.mem_Icc] at hα
    have : v * κ - v * α = v * (κ - α) := (Nat.mul_sub v κ α).symm
    rw [this, if_pos (dvd_mul_right _ _), dil_mul hv]
  · simp only [dil, if_neg hk, zero_add]
    refine Finset.sum_eq_zero (fun α hα => ?_)
    simp only [Finset.mem_Icc] at hα
    have hle : v * α ≤ k := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hα.2
      rw [mul_comm] at this
      omega
    rw [if_neg (fun h => hk (by
      have := Nat.dvd_add h (dvd_mul_right v α)
      rwa [Nat.sub_add_cancel hle] at this)), mul_zero]

lemma iter_dil {S : Type*} [CommRing S] {v : ℕ} (hv : 1 ≤ v) (n : ℕ) (y : ℕ → S) :
    Gam^[n] (dil v y) = dil v (Gam^[n] y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, gam_dil hv]

lemma ev_eq {v : ℕ} (hv : 1 ≤ v) : ev v = dil v e1 := by
  funext i
  simp only [ev, dil, e1]
  by_cases h : i = v
  · subst h; simp [Nat.div_self (by omega : 0 < i)]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h
      obtain ⟨c, rfl⟩ := h1
      rw [dil_mul hv] at h2; subst h2; ring
    · rfl
    · rfl


lemma dil_sub (v : ℕ) (f g : ℕ → ZMod 2) (k : ℕ) : dil v f k - dil v g k = dil v (fun i => f i - g i) k := by
  simp only [dil]; split_ifs <;> simp

/-- `dil v f` vanishes below `c v` when `f` vanishes below `c` -/
lemma dil_zero {v : ℕ} (hv : 1 ≤ v) (f : ℕ → ZMod 2) (c : ℕ) (hf : ∀ i < c, f i = 0) (k : ℕ)
    (hk : k < c * v) : dil v f k = 0 := by
  simp only [dil]
  split_ifs with h
  · exact hf _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hk)
  · rfl

lemma dil_at {v : ℕ} (hv : 1 ≤ v) (f : ℕ → ZMod 2) (c : ℕ) : dil v f (c * v) = f c := by
  simp only [dil, dvd_mul_left, if_true, Nat.mul_div_cancel c (by omega : 0 < v)]

/-- `Gam^[2^j]` on `t^v` -/
lemma eval_ev_N (j : ℕ) {v : ℕ} (hv : 1 ≤ v) (k : ℕ) :
    aeval (ev v) (N j k) = dil v (fun i => (Gam^[2 ^ j] e1) i - e1 i) k := by
  have := G_eq j (ev v) k
  rw [ev_eq hv, iter_dil hv] at this
  rw [ev_eq hv, ← dil_sub, this]; ring

/-- below weight `(2^j + 1) v + 1` only the leading term `t^v` counts -/
lemma low_compare (j : ℕ) {v : ℕ} (hv : 1 ≤ v) (x : ℕ → ZMod 2) (hlow : ∀ a < v, x a = 0)
    (hxv : x v = 1) (k : ℕ) (hk : k ≤ (2 ^ j + 1) * v) :
    aeval x (N j k) = dil v (fun i => (Gam^[2 ^ j] e1) i - e1 i) k := by
  rw [eval_below_v (N_isobaric j k) (N_mem j k) (show v ≤ v + 1 by omega) (by omega) x (ev v) (fun i hi => by
      rcases Nat.lt_or_ge i v with h | h
      · rw [hlow i h]; simp [ev]; omega
      · have : i = v := by omega
        subst this; simp [ev, hxv]) hlow, eval_ev_N j hv]

/-- `val h_1 = 2v` -/
theorem theorem3_one {v : ℕ} (hv : 1 ≤ v) (x : ℕ → ZMod 2) (hlow : ∀ a < v, x a = 0) (hxv : x v = 1) :
    (∀ k < 2 * v, Gam x k = x k) ∧ Gam x (2 * v) = x (2 * v) + 1 := by
  have hG : ∀ k, Gam x k = x k + aeval x (N 0 k) := fun k => by
    have := G_eq 0 x k; simpa using this
  have hf : ∀ i < 2, (fun i => (Gam^[2 ^ 0] e1) i - e1 i) i = 0 := by decide
  constructor
  · intro k hk
    rw [hG, low_compare 0 hv x hlow hxv k (by simp only [pow_zero, pow_one]; omega), dil_zero hv _ 2 hf k (by omega), add_zero]
  · rw [hG, low_compare 0 hv x hlow hxv _ (by simp only [pow_zero, pow_one]; omega), dil_at hv]
    have : (Gam^[2 ^ 0] e1) 2 - e1 2 = 1 := by decide
    rw [this]

/-- `val h_2 = 3v` -/
theorem theorem3_two {v : ℕ} (hv : 1 ≤ v) (x : ℕ → ZMod 2) (hlow : ∀ a < v, x a = 0) (hxv : x v = 1) :
    (∀ k < 3 * v, (Gam^[2] x) k = x k) ∧ (Gam^[2] x) (3 * v) = x (3 * v) + 1 := by
  have hG : ∀ k, (Gam^[2] x) k = x k + aeval x (N 1 k) := fun k => by
    have := G_eq 1 x k; simpa using this
  have hf : ∀ i < 3, (fun i => (Gam^[2 ^ 1] e1) i - e1 i) i = 0 := by decide
  constructor
  · intro k hk
    rw [hG, low_compare 1 hv x hlow hxv k (by simp only [pow_zero, pow_one]; omega), dil_zero hv _ 3 hf k (by omega), add_zero]
  · rw [hG, low_compare 1 hv x hlow hxv _ (by simp only [pow_zero, pow_one]; omega), dil_at hv]
    have : (Gam^[2 ^ 1] e1) 3 - e1 3 = 1 := by decide
    rw [this]


/-! ### The case `ρ = v` (no `1` in `(v, 2v)`) -/

lemma case_eq (j : ℕ) (hj : 2 ≤ j) {v : ℕ} (hv : 1 ≤ v) (x : ℕ → ZMod 2) (hlow : ∀ a < v, x a = 0)
    (hxv : x v = 1) (hgap : ∀ a, 1 ≤ a → a < v → x (v + a) = 0) (k : ℕ) (hk : k ≤ (2 ^ j + 2) * v) :
    aeval x (N j k) = if k = (2 ^ j + 2) * v then 1 else 0 := by
  set w : ℕ → ZMod 2 := fun i => if i = 1 then 1 else if i = 2 then x (2 * v) else 0 with hw
  have hagree : ∀ i < 2 * v + 1, x i = dil v w i := by
    intro i hi
    simp only [dil, hw]
    rcases Nat.lt_or_ge i v with h1 | h1
    · rw [hlow i h1, Nat.div_eq_of_lt h1]; simp
    · rcases Nat.lt_or_ge i (2 * v) with h2 | h2
      · have hdiv : i / v = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        by_cases hiv : i = v
        · subst hiv; simp [Nat.div_self (by omega : 0 < i), hxv]
        · have hx0 : x i = 0 := by
            have := hgap (i - v) (by omega) (by omega)
            rwa [show v + (i - v) = i by omega] at this
          rw [hx0]
          split_ifs with hd
          · exfalso; apply hiv
            have := Nat.div_mul_cancel hd
            rw [hdiv] at this; omega
          · rfl
      · have hi2 : i = 2 * v := by omega
        subst hi2
        simp [Nat.mul_div_cancel 2 (by omega : 0 < v)]
  have hW : (2 ^ j + 2) * v = (2 ^ j + 1) * v + v := by ring
  rw [eval_below_v (N_isobaric j k) (N_mem j k) (show v ≤ 2 * v + 1 by omega) (by omega) x (dil v w) hagree hlow]
  have hG := G_eq j (dil v w) k
  rw [iter_dil hv] at hG
  have hval : aeval (dil v w) (N j k) = dil v (fun i => (Gam^[2 ^ j] w) i - w i) k := by
    rw [← dil_sub, hG]; ring
  rw [hval]
  obtain ⟨h1, h2⟩ := theorem2 j hj w (by simp [hw])
  have h1' : ∀ i < 2 ^ j + 2, (fun i => (Gam^[2 ^ j] w) i - w i) i = 0 := fun i hi => by
    simp only; rw [h1 i (by omega), sub_self]
  split_ifs with hK
  · rw [hK, dil_at hv, h2]; simp [hw]
  · exact dil_zero hv _ _ h1' k (by omega)

/-! ### The case `ρ < v` -/

/-- the coefficient of `y_v^(2^j) y_(v+ρ)` at weight `(2^j + 1) v + ρ` -/
noncomputable def gam3 (j v ρ : ℕ) : ZMod 2 :=
  (N j ((2 ^ j + 1) * v + ρ)).coeff (Finsupp.single v (2 ^ j) + Finsupp.single (v + ρ) 1)

lemma case_lt (j : ℕ) (hj : 2 ≤ j) {v ρ : ℕ} (hv : 1 ≤ v) (hρ1 : 1 ≤ ρ) (hρv : ρ < v) (x : ℕ → ZMod 2)
    (hlow : ∀ a < v, x a = 0) (hxv : x v = 1) (hgap : ∀ a, 1 ≤ a → a < ρ → x (v + a) = 0)
    (hxr : x (v + ρ) = 1) (k : ℕ) (hk : k ≤ (2 ^ j + 1) * v + ρ) :
    aeval x (N j k) = if k = (2 ^ j + 1) * v + ρ then gam3 j v ρ else 0 := by
  obtain ⟨hA, -⟩ := main j hj
  set z : ℕ → ZMod 2 := fun i => if i = v ∨ i = v + ρ then 1 else 0 with hz
  have hagree : ∀ i < v + ρ + 1, x i = z i := by
    intro i hi
    simp only [hz]
    rcases Nat.lt_or_ge i v with h1 | h1
    · rw [hlow i h1, if_neg (by omega)]
    · by_cases hiv : i = v
      · subst hiv; simp [hxv]
      · by_cases hir : i = v + ρ
        · subst hir; simp [hxr]
        · rw [if_neg (by omega)]
          have := hgap (i - v) (by omega) (by omega)
          rwa [show v + (i - v) = i by omega] at this
  have hzlow : ∀ a < v, z a = 0 := fun a ha => by simp only [hz]; rw [if_neg (by omega)]
  have hzev : ∀ i < v + ρ, z i = ev v i := fun i hi => by
    simp only [hz, ev]
    by_cases h : i = v
    · simp [h]
    · rw [if_neg (by omega), if_neg h]
  rw [eval_below_v (N_isobaric j k) (N_mem j k) (show v ≤ v + ρ + 1 by omega) (by omega) x z hagree hlow]
  have hf : ∀ i < 2 ^ j + 2, (fun i => (Gam^[2 ^ j] e1) i - e1 i) i = 0 := fun i hi => by
    simp only; rw [hA.1 i (by omega), sub_self]
  have hev0 : ∀ k', k' < (2 ^ j + 2) * v → aeval (ev v) (N j k') = 0 := fun k' hk' => by
    rw [eval_ev_N j hv]; exact dil_zero hv _ _ hf k' hk'
  have hW : (2 ^ j + 2) * v = (2 ^ j + 1) * v + v := by ring
  split_ifs with hK
  · subst hK
    rw [eval_bdry_v (N_isobaric j _) (N_mem j _) hv (show v < v + ρ by omega) (by ring) z (ev v) hzev hzlow,
      hev0 _ (by omega)]
    simp [hz, ev, gam3, show ρ ≠ 0 by omega]
  · rw [eval_below_v (N_isobaric j k) (N_mem j k) (show v ≤ v + ρ by omega) (by omega) z (ev v) hzev hzlow,
      hev0 k (by omega)]


/-! ### The first-order orbit of `t^v + ε t^(v+ρ)` -/

/-- with disjoint supports the symmetric sum of `Gam`'s derivative is the full convolution -/
lemma sym_full (c u : ℕ → ZMod 2) (h : ∀ a, c a * u a = 0) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 (k / 2), (c a * u (k - a) + u a * c (k - a)) =
      ∑ a ∈ Finset.Icc 1 (k - 1), c a * u (k - a) := by
  classical
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (k - 1)) (fun a => a ≤ k / 2)]
  have hf1 : (Finset.Icc 1 (k - 1)).filter (fun a => a ≤ k / 2) = Finset.Icc 1 (k / 2) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hf1]
  congr 1
  rw [← Finset.sum_filter_of_ne (p := fun b => 2 * b < k) (fun b hb hne => by
    simp only [Finset.mem_Icc] at hb
    by_contra hlt
    apply hne
    have : k - b = b := by omega
    rw [this, mul_comm]; exact h b)]
  refine Finset.sum_nbij' (fun b => k - b) (fun a => k - a) ?_ ?_ ?_ ?_ ?_
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢; omega
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢; omega
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_Icc] at hb; omega
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_Icc] at ha; omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    rw [show k - (k - b) = b by omega, mul_comm]

lemma shift_conv (c Q : ℕ → ZMod 2) (M : ℕ) (hM : 1 ≤ M) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 (k - 1), c a * (if M ≤ k - a then Q (k - a - M) else 0) =
      if M ≤ k then ∑ a ∈ Finset.Icc 1 (k - M), c a * Q (k - M - a) else 0 := by
  split_ifs with hk
  · rw [← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega) : Finset.Icc 1 (k - M) ⊆ Finset.Icc 1 (k - 1))
      (fun a ha hna => by
        simp only [Finset.mem_Icc] at ha hna
        rw [if_neg (by omega), mul_zero])]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    simp only [Finset.mem_Icc] at ha
    rw [if_pos (by omega), show k - a - M = k - M - a by omega]
  · refine Finset.sum_eq_zero (fun a ha => ?_)
    rw [if_neg (by omega), mul_zero]

lemma dil_conv {v : ℕ} (hv : 1 ≤ v) (C Q : ℕ → ZMod 2) (i : ℕ) :
    ∑ a ∈ Finset.Icc 1 i, dil v C a * dil v Q (i - a) =
      dil v (fun κ => ∑ α ∈ Finset.Icc 1 κ, C α * Q (κ - α)) i := by
  have hterm : ∀ a, dil v C a * dil v Q (i - a) =
      if v ∣ a then C (a / v) * dil v Q (i - v * (a / v)) else 0 := by
    intro a
    by_cases h1 : v ∣ a
    · rw [if_pos h1, Nat.mul_div_cancel' h1]; simp only [dil, if_pos h1]
    · simp only [dil, if_neg h1, zero_mul]
  simp_rw [hterm]
  rw [reindex (fun α => C α * dil v Q (i - v * α)) v i]
  by_cases hk : v ∣ i
  · obtain ⟨κ, rfl⟩ := hk
    simp only [dil, dvd_mul_right, if_true, dil_mul hv]
    refine Finset.sum_congr rfl (fun α hα => ?_)
    have : v * κ - v * α = v * (κ - α) := (Nat.mul_sub v κ α).symm
    rw [this, if_pos (dvd_mul_right _ _), dil_mul hv]
  · simp only [dil, if_neg hk]
    refine Finset.sum_eq_zero (fun α hα => ?_)
    simp only [Finset.mem_Icc] at hα
    have hle : v * α ≤ i := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hα.2
      rw [mul_comm] at this; omega
    rw [if_neg (fun h => hk (by
      have := Nat.dvd_add h (dvd_mul_right v α)
      rwa [Nat.sub_add_cancel hle] at this)), mul_zero]

open TrivSqZeroExt in
/-- the point `t^v + ε t^M` -/
def zh (v M : ℕ) : ℕ → D2 := fun i => inl (ev v i) + inr (if i = M then 1 else 0)

open TrivSqZeroExt in
lemma orbit {v ρ : ℕ} (hv : 1 ≤ v) (hρ1 : 1 ≤ ρ) (hρv : ρ < v) (n : ℕ) : ∀ k,
    snd ((Gam^[n] (zh v (v + ρ))) k) = if v + ρ ≤ k then dil v (P n) (k - (v + ρ)) else 0 := by
  have hfst0 : (fun i => fst (zh v (v + ρ) i)) = dil v e1 := by
    rw [← ev_eq hv]; funext i; simp only [zh]; split_ifs <;> simp
  induction n with
  | zero =>
    intro k
    simp only [Function.iterate_zero, id, zh, snd_add, snd_inl, snd_inr, zero_add, dil, P]
    by_cases hk : k = v + ρ
    · subst hk; simp
    · rw [if_neg hk]
      split_ifs with h1 h2 h3
      · exfalso; apply hk
        have := Nat.div_mul_cancel h2
        rw [h3, zero_mul] at this; omega
      all_goals rfl
  | succ n ih =>
    intro k
    rw [Function.iterate_succ_apply', snd_Gam]
    simp only [fst_iter, hfst0, iter_dil hv, ih]
    have hdisj : ∀ a, dil v (Gam^[n] e1) a * (fun i => if v + ρ ≤ i then dil v (P n) (i - (v + ρ)) else 0) a
        = 0 := by
      intro a
      simp only [dil]
      split_ifs with h1 h2 h3 <;> try simp
      exfalso
      have hM : v ∣ v + ρ := by
        have := Nat.dvd_sub h1 h3
        rwa [Nat.sub_sub_self h2] at this
      have : v ∣ ρ := (Nat.dvd_add_right (dvd_refl v)).mp hM
      have := Nat.le_of_dvd (by omega) this
      omega
    have hs := sym_full _ _ hdisj k
    try simp only at hs
    rw [hs, shift_conv _ _ _ (by omega), dil_conv hv]
    split_ifs with hk
    · simp only [dil, P]; split_ifs <;> simp
    · rfl


open TrivSqZeroExt in
lemma gam3_eq (j : ℕ) {v ρ : ℕ} (hv : 1 ≤ v) (hρ1 : 1 ≤ ρ) (hρv : ρ < v) :
    gam3 j v ρ = P (2 ^ j) (2 ^ j) := by
  classical
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  set K := (2 ^ j + 1) * v + ρ with hK
  have hKv : (2 ^ j + 1) * v = 2 ^ j * v + v := by ring
  have hK' : K - (v + ρ) = v * 2 ^ j := by
    have : v * 2 ^ j = 2 ^ j * v := mul_comm _ _
    omega
  have hsnd := orbit hv hρ1 hρv (2 ^ j) K
  rw [if_pos (by omega), hK', mul_comm v, dil_at hv] at hsnd
  rw [← hsnd, G_eq, snd_add]
  have hvv : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v (by positivity)
  have hz : snd (zh v (v + ρ) K) = 0 := by
    simp only [zh, snd_add, snd_inl, snd_inr, zero_add]; rw [if_neg (by omega)]
  have hfst : (fun l => fst (zh v (v + ρ) l)) = ev v := by
    funext i; simp only [zh]; split_ifs <;> simp
  rw [hz, zero_add, snd_aeval (zh v (v + ρ)) {v + ρ} (fun i hi => by
      simp only [zh, snd_add, snd_inl, snd_inr, zero_add]
      exact if_neg (fun h => hi (Finset.mem_singleton.mpr h))),
    Finset.sum_singleton, hfst]
  have hiso := pderiv_iso (N_isobaric j K) (v + ρ)
  rw [hK'] at hiso
  rw [eval_ev hv hiso]
  simp only [zh, snd_add, snd_inl, snd_inr, zero_add, if_true, mul_one]
  rw [coeff_pderiv, Finsupp.single_apply, if_neg (by omega)]
  simp [gam3, hK]

open TrivSqZeroExt in
lemma resp_gen (m M0 : ℕ) (hM : M0 < m) (n : ℕ) :
    ∀ k ≤ m + M0, snd ((Gam^[n] (xh m)) k) = if m ≤ k then P n (k - m) else 0 := by
  induction n with
  | zero =>
    intro k _
    simp only [Function.iterate_zero, id, snd_xh, P]
    split_ifs <;> first | rfl | omega
  | succ n ih =>
    intro k hk
    rw [Function.iterate_succ_apply', snd_Gam]
    simp only [fst_iter, fst_xh]
    have hsum : ∑ a ∈ Finset.Icc 1 (k / 2), ((Gam^[n] e1) a * snd ((Gam^[n] (xh m)) (k - a)) +
        snd ((Gam^[n] (xh m)) a) * (Gam^[n] e1) (k - a)) =
        ∑ a ∈ Finset.Icc 1 (k / 2), (Gam^[n] e1) a * (if m ≤ k - a then P n (k - a - m) else 0) :=
      Finset.sum_congr rfl (fun a ha => by
        simp only [Finset.mem_Icc] at ha
        rw [ih (k - a) (by omega), ih a (by omega), if_neg (show ¬ m ≤ a by omega), zero_mul, add_zero])
    rw [hsum, ih k hk]
    split_ifs with hkm
    · rw [P]
      congr 1
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega) :
          Finset.Icc 1 (k - m) ⊆ Finset.Icc 1 (k / 2)) (fun a ha hna => by
        simp only [Finset.mem_Icc] at ha hna
        rw [if_neg (by omega), mul_zero])]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      simp only [Finset.mem_Icc] at ha
      rw [if_pos (by omega), show k - a - m = k - m - a by omega]
    · rw [zero_add]
      refine Finset.sum_eq_zero (fun a ha => ?_)
      rw [if_neg (by omega), mul_zero]

lemma P_top (j : ℕ) (hj : 2 ≤ j) : P (2 ^ j) (2 ^ j) = 1 := by
  obtain ⟨-, hB⟩ := main j hj
  have h4 : 4 ≤ 2 ^ j := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hb := hB (2 ^ j + 1) (by omega)
  rw [if_pos (by omega), ← snd_top j _ (by omega),
    resp_gen (2 ^ j + 1) (2 ^ j) (by omega) (2 ^ j) _ (by omega), if_pos (by omega),
    show 2 ^ j + (2 ^ j + 1) - (2 ^ j + 1) = 2 ^ j by omega] at hb
  exact hb

/-! ### Theorem 3 -/

/-- SK-D Theorem 3: with `v` the least index `≥ 1` of a `1` (and `x 0 = 0`), `ρ = min(s, v)` for `s` the least
`s ≥ 1` with `x (v + s) = 1`, and `j ≥ 2`, the map `Gam^[2^j]` fixes every coefficient below `(2^j + 1) v + ρ`
and changes the one at `(2^j + 1) v + ρ` -/
theorem theorem3 (j : ℕ) (hj : 2 ≤ j) {v ρ : ℕ} (hv : 1 ≤ v) (hρ1 : 1 ≤ ρ) (hρv : ρ ≤ v)
    (x : ℕ → ZMod 2) (hlow : ∀ a < v, x a = 0) (hxv : x v = 1)
    (hgap : ∀ a, 1 ≤ a → a < ρ → x (v + a) = 0) (hxr : ρ < v → x (v + ρ) = 1) :
    (∀ k < (2 ^ j + 1) * v + ρ, (Gam^[2 ^ j] x) k = x k) ∧
      (Gam^[2 ^ j] x) ((2 ^ j + 1) * v + ρ) = x ((2 ^ j + 1) * v + ρ) + 1 := by
  have key : ∀ k ≤ (2 ^ j + 1) * v + ρ, aeval x (N j k) = if k = (2 ^ j + 1) * v + ρ then 1 else 0 := by
    intro k hk
    rcases Nat.lt_or_ge ρ v with hlt | hge
    · rw [case_lt j hj hv hρ1 hlt x hlow hxv hgap (hxr hlt) k hk, gam3_eq j hv hρ1 hlt, P_top j hj]
    · have hρ : ρ = v := by omega
      subst hρ
      have hK : (2 ^ j + 1) * ρ + ρ = (2 ^ j + 2) * ρ := by ring
      rw [hK] at hk ⊢
      exact case_eq j hj hv x hlow hxv hgap k hk
  constructor
  · intro k hk
    rw [G_eq, key k hk.le, if_neg (by omega), add_zero]
  · rw [G_eq, key _ le_rfl, if_pos rfl]


/-! ### PT-APER: the only periodic set is `{3}` -/

lemma gam_congr_le (y y' : ℕ → ZMod 2) (n : ℕ) (h : ∀ i ≤ n, y i = y' i) : ∀ k ≤ n, Gam y k = Gam y' k := by
  intro k hk
  simp only [Gam]
  rw [h k hk]
  congr 1
  refine Finset.sum_congr rfl (fun a ha => ?_)
  simp only [Finset.mem_Icc] at ha
  rw [h a (by omega), h (k - a) (by omega)]

lemma iter_congr_le (n m : ℕ) : ∀ y y' : ℕ → ZMod 2, (∀ i ≤ n, y i = y' i) →
    ∀ k ≤ n, (Gam^[m] y) k = (Gam^[m] y') k := by
  induction m with
  | zero => intro y y' h k hk; exact h k hk
  | succ m ih =>
    intro y y' h k hk
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih _ _ (gam_congr_le y y' n h) k hk

lemma iter_zero_coord (m : ℕ) (y : ℕ → ZMod 2) : (Gam^[m] y) 0 = y 0 := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih]; simp [Gam]

lemma gam_indep0 (y y' : ℕ → ZMod 2) (h : ∀ i, 1 ≤ i → y i = y' i) : ∀ k, 1 ≤ k → Gam y k = Gam y' k := by
  intro k hk
  simp only [Gam]
  rw [h k hk]
  congr 1
  refine Finset.sum_congr rfl (fun a ha => ?_)
  simp only [Finset.mem_Icc] at ha
  rw [h a (by omega), h (k - a) (by omega)]

lemma iter_indep0 (m : ℕ) : ∀ y y' : ℕ → ZMod 2, (∀ i, 1 ≤ i → y i = y' i) →
    ∀ k, 1 ≤ k → (Gam^[m] y) k = (Gam^[m] y') k := by
  induction m with
  | zero => intro y y' h k hk; exact h k hk
  | succ m ih =>
    intro y y' h k hk
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih _ _ (gam_indep0 y y' h) k hk

/-- PT-APER (SK-D NOTES2 C8): a coefficient sequence with `Gam^[p] x = x` for some `p ≥ 1` is zero above
index `0`; in the language of sets of odd numbers, `{3}` is the only periodic set -/
theorem pt_aper (x : ℕ → ZMod 2) (p : ℕ) (hp : 1 ≤ p) (hper : Gam^[p] x = x) : ∀ i, 1 ≤ i → x i = 0 := by
  classical
  by_contra hne
  push Not at hne
  set x0 : ℕ → ZMod 2 := fun i => if i = 0 then 0 else x i with hx0def
  have hper0 : Gam^[p] x0 = x0 := by
    funext k
    by_cases hk : k = 0
    · subst hk; rw [iter_zero_coord]
    · rw [iter_indep0 p x0 x (fun i hi => by simp only [hx0def]; rw [if_neg (by omega)]) k (by omega), hper]
      simp only [hx0def]; rw [if_neg hk]
  have z2one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hex : ∃ i, 1 ≤ i ∧ x0 i = 1 := by
    obtain ⟨i, hi, hxi⟩ := hne
    exact ⟨i, hi, by simp only [hx0def]; rw [if_neg (by omega)]; exact z2one _ hxi⟩
  set v := Nat.find hex with hvdef
  obtain ⟨hv1, hxv⟩ := Nat.find_spec hex
  have hlow : ∀ a < v, x0 a = 0 := by
    intro a ha
    by_cases h0 : a = 0
    · subst h0; simp [hx0def]
    · have := Nat.find_min hex ha
      push Not at this
      by_contra hne'
      exact this (by omega) (z2one _ hne')
  have hexr : ∃ a, 1 ≤ a ∧ (x0 (v + a) = 1 ∨ a = v) := ⟨v, hv1, Or.inr rfl⟩
  set ρ := Nat.find hexr with hρdef
  obtain ⟨hρ1, hρs⟩ := Nat.find_spec hexr
  have hρv : ρ ≤ v := Nat.find_min' hexr ⟨hv1, Or.inr rfl⟩
  have hgap : ∀ a, 1 ≤ a → a < ρ → x0 (v + a) = 0 := by
    intro a ha1 ha
    have := Nat.find_min hexr ha
    push Not at this
    by_contra hne'
    exact (this ha1).1 (z2one _ hne')
  have hxr : ρ < v → x0 (v + ρ) = 1 := fun h => by
    rcases hρs with h' | h'
    · exact h'
    · omega
  obtain ⟨ν, o, ho, hpo⟩ := Nat.exists_eq_two_pow_mul_odd (show p ≠ 0 by omega)
  set j := ν + 2 with hj
  set n := (2 ^ j + 1) * v + ρ with hn
  obtain ⟨-, T3⟩ := theorem3 j (by omega) hv1 hρ1 hρv x0 hlow hxv hgap hxr
  set J := n + 1 with hJ
  have hnJ : n < 2 ^ J := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  -- `Gam^[2^J t]` fixes every coordinate `≤ n`
  have F1 : ∀ t, ∀ y : ℕ → ZMod 2, y 0 = 0 → ∀ k ≤ n, (Gam^[2 ^ J * t] y) k = y k := by
    intro t
    induction t with
    | zero => intro y _ k _; rfl
    | succ t ih =>
      intro y hy k hk
      rw [Nat.mul_succ, Function.iterate_add_apply, ih _ (by rw [iter_zero_coord]; exact hy) k hk]
      exact theorem1 J 1 y (fun a ha => by rw [show a = 0 by omega]; exact hy) k (by omega)
  -- `o` is invertible modulo `2^J`
  obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (Nat.Coprime.pow_right J (Nat.coprime_two_right.mpr ho)) (Nat.one_lt_two_pow (by omega))
  obtain ⟨t, ht⟩ : ∃ t, o * r = 2 ^ J * t + 1 :=
    ⟨o * r / 2 ^ J, by have := Nat.div_add_mod (o * r) (2 ^ J); omega⟩
  have hpr : p * r = 2 ^ J * (2 ^ ν * t) + 2 ^ ν := by
    rw [hpo, mul_assoc, ht]; ring
  have hxx : Gam^[p * r] x0 = x0 := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hper0 r
  have hx00 : x0 0 = 0 := by simp [hx0def]
  have H : ∀ k ≤ n, (Gam^[2 ^ ν] x0) k = x0 k := by
    intro k hk
    conv_rhs => rw [← hxx, hpr, Function.iterate_add_apply]
    rw [F1 _ _ (by rw [iter_zero_coord]; exact hx00) k hk]
  have H2 : ∀ c, ∀ k ≤ n, (Gam^[2 ^ ν * c] x0) k = x0 k := by
    intro c
    induction c with
    | zero => intro k _; rfl
    | succ c ih =>
      intro k hk
      rw [Nat.mul_succ, Function.iterate_add_apply,
        iter_congr_le n (2 ^ ν * c) _ _ H k hk, ih k hk]
  have := H2 4 n le_rfl
  rw [show 2 ^ ν * 4 = 2 ^ j by rw [hj, pow_add]; norm_num, T3] at this
  have hne1 : ∀ a : ZMod 2, a + 1 ≠ a := by decide
  exact hne1 _ this

end V22Q_SKD3
