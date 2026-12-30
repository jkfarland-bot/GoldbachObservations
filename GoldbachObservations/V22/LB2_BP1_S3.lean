import Mathlib

namespace V22_LB2_BP1_S3


namespace LB2_BP1_S3

/-! LB-2 (Lean bench): BP1 S3 (proof/BP1/PROOFS.md S3), in general.
G finite abelian group of odd order, c : G → Bool a 2-colouring.
s is *mono* if s = x + y with x ≠ y and c x = c y.
Bound: at most 2 elements of G are not mono.  Attainment: for ZMod n (n odd, n ≥ 3) some colouring has
exactly 2 non-mono elements, i.e. exactly n - 2 mono elements.
Not for circulation: J.S. decides. -/

open Classical

/-- s is mono for c. -/
def Mono {G : Type*} [AddCommGroup G] (c : G → Bool) (s : G) : Prop :=
  ∃ x y : G, x ≠ y ∧ x + y = s ∧ c x = c y

theorem not_mono_iff {G : Type*} [AddCommGroup G] (c : G → Bool) (s : G) :
    ¬ Mono c s ↔ ∀ x y : G, x ≠ y → x + y = s → c x ≠ c y := by
  unfold Mono
  constructor
  · intro h x y hxy hs hc; exact h ⟨x, y, hxy, hs, hc⟩
  · rintro h ⟨x, y, hxy, hs, hc⟩; exact h x y hxy hs hc

/-- In a finite abelian group of odd order, doubling is injective. -/
theorem double_injective {G : Type*} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G)) :
    Function.Injective (fun x : G => x + x) := by
  intro x y hxy
  simp only at hxy
  have h0 : (2 : ℕ) • (x - y) = 0 := by
    rw [two_nsmul]
    calc x - y + (x - y) = (x + x) - (y + y) := by abel
      _ = 0 := by rw [hxy]; exact sub_self _
  have hd2 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h0
  have hdc : addOrderOf (x - y) ∣ Fintype.card G := addOrderOf_dvd_card
  have h1 : addOrderOf (x - y) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hd2 with h | h
    · exact h
    · rw [h] at hdc
      have := Nat.odd_iff.1 hodd
      omega
  rw [AddMonoid.addOrderOf_eq_one_iff, sub_eq_zero] at h1
  exact h1

/-- ... hence surjective: every element has a half. -/
theorem double_surjective {G : Type*} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G)) :
    Function.Surjective (fun x : G => x + x) :=
  Finite.injective_iff_surjective.1 (double_injective hodd)

theorem bool_three (a b d : Bool) (h1 : a ≠ b) (h2 : b ≠ d) (h3 : d ≠ a) : False := by
  revert a b d; decide

/-- BP1 S3, bound: in every finite abelian group of odd order, for every 2-colouring,
at most 2 elements are not mono. -/
theorem BP1_S3_bound {G : Type*} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G))
    (c : G → Bool) : (Finset.univ.filter (fun s : G => ¬ Mono c s)).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s1, h1, s2, h2, s3, h3, h12, h13, h23⟩ := Finset.two_lt_card.1 hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_mono_iff] at h1 h2 h3
  obtain ⟨x0, hx0⟩ := double_surjective hodd (s1 - s2 + s3)
  simp only at hx0
  -- x1 = σ_{s3}(x0), x2 = σ_{s2}(x1), and σ_{s1}(x2) = x0
  have e01 : x0 ≠ s3 - x0 := by
    intro e; apply h12
    have : s1 - s2 = 0 := by
      calc s1 - s2 = (s1 - s2 + s3) - s3 := by abel
        _ = (x0 + x0) - s3 := by rw [hx0]
        _ = (x0 + (s3 - x0)) - s3 := by rw [← e]
        _ = 0 := by abel
    exact sub_eq_zero.1 this
  have e12 : s3 - x0 ≠ s2 - s3 + x0 := by
    intro e; apply h13
    have : s3 - s1 = 0 := by
      calc s3 - s1 = (s3 - x0) - (s2 - s3 + x0) + (x0 + x0) - (s1 - s2 + s3) := by abel
        _ = 0 := by rw [e, hx0]; abel
    exact (sub_eq_zero.1 this).symm
  have e20 : s2 - s3 + x0 ≠ x0 := by
    intro e; apply h23
    have : s2 - s3 = 0 := by
      calc s2 - s3 = (s2 - s3 + x0) - x0 := by abel
        _ = x0 - x0 := by rw [e]
        _ = 0 := sub_self _
    exact sub_eq_zero.1 this
  have a1 := h3 x0 (s3 - x0) e01 (by abel)
  have a2 := h2 (s3 - x0) (s2 - s3 + x0) e12 (by abel)
  have a3 := h1 (s2 - s3 + x0) x0 e20 (by
    calc s2 - s3 + x0 + x0 = s2 - s3 + (x0 + x0) := by abel
      _ = s2 - s3 + (s1 - s2 + s3) := by rw [hx0]
      _ = s1 := by abel)
  exact bool_three _ _ _ a1 a2 a3

/-- equivalently: at least |G| - 2 elements are mono. -/
theorem BP1_S3_bound' {G : Type*} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G))
    (c : G → Bool) : Fintype.card G - 2 ≤ (Finset.univ.filter (fun s : G => Mono c s)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
    (fun s : G => Mono c s)
  have hb := BP1_S3_bound hodd c
  rw [Finset.card_univ] at h
  omega


/-! Attainment for ZMod n, n odd, n ≥ 3: colour 1 on {2, 4, ..., n - 1}, colour 0 on {0, 1, 3, ..., n - 2}.
The non-mono elements are exactly 0 and 2. -/

def colZ (n : ℕ) [NeZero n] (x : ZMod n) : Bool := decide (x.val % 2 = 0 ∧ x.val ≠ 0)

theorem mod_two_range (a n : ℕ) (h : a < 2 * n) : (a < n ∧ a % n = a) ∨ (n ≤ a ∧ a % n = a - n) := by
  by_cases h' : a < n
  · exact Or.inl ⟨h', Nat.mod_eq_of_lt h'⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem colZ_eq_iff (n : ℕ) [NeZero n] (x y : ZMod n) :
    colZ n x = colZ n y ↔ ((x.val % 2 = 0 ∧ x.val ≠ 0) ↔ (y.val % 2 = 0 ∧ y.val ≠ 0)) := by
  unfold colZ
  exact decide_eq_decide

theorem not_mono_zero (n : ℕ) [NeZero n] (hn : Odd n) : ¬ Mono (colZ n) (0 : ZMod n) := by
  rw [not_mono_iff]
  intro x y hxy hs hc
  have hn2 := Nat.odd_iff.1 hn
  have hv : x.val ≠ y.val := fun e => hxy (ZMod.val_injective n e)
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have h0 : (x.val + y.val) % n = 0 := by rw [← ZMod.val_add, hs, ZMod.val_zero]
  rw [colZ_eq_iff] at hc
  rcases mod_two_range (x.val + y.val) n (by omega) with ⟨_, e⟩ | ⟨_, e⟩
  · omega
  · have : x.val + y.val = n := by omega
    have hx0 : x.val ≠ 0 := by omega
    have hy0 : y.val ≠ 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one y.val with h' | h' <;> simp_all <;> omega

theorem val_two (n : ℕ) [NeZero n] (h3 : 3 ≤ n) : ((2 : ℕ) : ZMod n).val = 2 := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem not_mono_two (n : ℕ) [NeZero n] (hn : Odd n) (h3 : 3 ≤ n) :
    ¬ Mono (colZ n) ((2 : ℕ) : ZMod n) := by
  rw [not_mono_iff]
  intro x y hxy hs hc
  have hn2 := Nat.odd_iff.1 hn
  have hv : x.val ≠ y.val := fun e => hxy (ZMod.val_injective n e)
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have h0 : (x.val + y.val) % n = 2 := by rw [← ZMod.val_add, hs, val_two n h3]
  rw [colZ_eq_iff] at hc
  rcases mod_two_range (x.val + y.val) n (by omega) with ⟨_, e⟩ | ⟨_, e⟩
  · have : (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0) := by omega
    rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hc <;> simp at hc
  · have : x.val + y.val = n + 2 := by omega
    have hx0 : x.val ≠ 0 := by omega
    have hy0 : y.val ≠ 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one y.val with h' | h' <;> simp_all <;> omega

/-- BP1 S3, attainment for ZMod n: the non-mono set of colZ is exactly {0, 2}. -/
theorem BP1_S3_attain_ZMod_set (n : ℕ) [NeZero n] (hn : Odd n) (h3 : 3 ≤ n) :
    Finset.univ.filter (fun s : ZMod n => ¬ Mono (colZ n) s) = {0, ((2 : ℕ) : ZMod n)} := by
  have hodd : Odd (Fintype.card (ZMod n)) := by rw [ZMod.card]; exact hn
  have hsub : ({0, ((2 : ℕ) : ZMod n)} : Finset (ZMod n)) ⊆
      Finset.univ.filter (fun s : ZMod n => ¬ Mono (colZ n) s) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl
    · exact not_mono_zero n hn
    · exact not_mono_two n hn h3
  have hne : (0 : ZMod n) ≠ ((2 : ℕ) : ZMod n) := by
    intro e
    have := congrArg ZMod.val e
    rw [ZMod.val_zero, val_two n h3] at this
    omega
  have hc2 : ({0, ((2 : ℕ) : ZMod n)} : Finset (ZMod n)).card = 2 := Finset.card_pair hne
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc2]; exact BP1_S3_bound hodd _)).symm

/-- BP1 S3, attainment for ZMod n (n odd, n ≥ 3): a colouring with exactly 2 non-mono elements,
i.e. exactly n - 2 mono elements. -/
theorem BP1_S3_attain_ZMod (n : ℕ) [NeZero n] (hn : Odd n) (h3 : 3 ≤ n) :
    ∃ c : ZMod n → Bool, (Finset.univ.filter (fun s : ZMod n => ¬ Mono c s)).card = 2 ∧
      (Finset.univ.filter (fun s : ZMod n => Mono c s)).card = n - 2 := by
  refine ⟨colZ n, ?_, ?_⟩
  · rw [BP1_S3_attain_ZMod_set n hn h3]
    apply Finset.card_pair
    intro e
    have := congrArg ZMod.val e
    rw [ZMod.val_zero, val_two n h3] at this
    omega
  · have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod n)))
      (fun s : ZMod n => Mono (colZ n) s)
    rw [Finset.card_univ, ZMod.card] at h
    have h2 : (Finset.univ.filter (fun s : ZMod n => ¬ Mono (colZ n) s)).card = 2 := by
      rw [BP1_S3_attain_ZMod_set n hn h3]
      apply Finset.card_pair
      intro e
      have := congrArg ZMod.val e
      rw [ZMod.val_zero, val_two n h3] at this
      omega
    omega


/-! Attainment in every finite abelian group of odd order ≥ 3 (BP1's construction).
Pick h ≠ 0, H = ⟨h⟩ of odd order m ≥ 3, φ : ZMod m → G, k ↦ k.val • h (injective, image H).
On H use colZ m through φ; off H colour by f on G ⧸ H with f (-q) ≠ f q for q ≠ 0.
Non-mono elements: exactly 0 = φ 0 and h + h = φ 2. -/

set_option linter.unusedSectionVars false
section general
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem phi_add (h : G) (a b : ZMod (addOrderOf h)) [NeZero (addOrderOf h)] :
    (a + b).val • h = a.val • h + b.val • h := by
  rw [ZMod.val_add, mod_addOrderOf_nsmul, add_nsmul]

theorem phi_inj (h : G) [NeZero (addOrderOf h)] (a b : ZMod (addOrderOf h))
    (e : a.val • h = b.val • h) : a = b :=
  ZMod.val_injective _ (nsmul_injOn_Iio_addOrderOf (ZMod.val_lt a) (ZMod.val_lt b) e)

theorem mem_iff_phi (h x : G) [NeZero (addOrderOf h)] :
    x ∈ AddSubgroup.zmultiples h ↔ ∃ k : ZMod (addOrderOf h), k.val • h = x := by
  constructor
  · intro hx
    rw [mem_zmultiples_iff_mem_range_addOrderOf] at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨(j : ZMod (addOrderOf h)), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hj)]
  · rintro ⟨k, rfl⟩
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples h) _

theorem neg_ne_self_quot (hodd : Odd (Fintype.card G)) (H : AddSubgroup G) (q : G ⧸ H) (hq : q ≠ 0) :
    -q ≠ q := by
  intro e
  apply hq
  induction q using QuotientAddGroup.induction_on with
  | H x =>
  have h2 : x + x ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_add]
    calc (x : G ⧸ H) + x = -(x : G ⧸ H) + x := by rw [e]
      _ = 0 := neg_add_cancel _
  obtain ⟨t, ht⟩ := hodd
  have hN : (2 * t + 1) • x = 0 := by rw [← ht]; exact card_nsmul_eq_zero
  have hx : x = -(t • (x + x)) := by
    have : (2 * t + 1) • x = t • (x + x) + x := by
      rw [add_nsmul, one_nsmul, mul_comm, mul_nsmul, two_nsmul, nsmul_add]
    rw [this] at hN
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hN)
  rw [QuotientAddGroup.eq_zero_iff, hx]
  exact H.neg_mem (H.nsmul_mem h2 t)

/-- BP1 S3, attainment in general: every finite abelian group of odd order ≥ 3 has a colouring with
exactly 2 non-mono elements (hence exactly |G| - 2 mono elements). -/
theorem BP1_S3_attain (hodd : Odd (Fintype.card G)) (h3 : 3 ≤ Fintype.card G) :
    ∃ c : G → Bool, (Finset.univ.filter (fun s : G => ¬ Mono c s)).card = 2 ∧
      (Finset.univ.filter (fun s : G => Mono c s)).card = Fintype.card G - 2 := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨h, hh⟩ := exists_ne (0 : G)
  set m := addOrderOf h with hm
  have hmpos : 0 < m := addOrderOf_pos h
  have : NeZero m := ⟨hmpos.ne'⟩
  have hmodd : Odd m := Odd.of_dvd_nat hodd addOrderOf_dvd_card
  have hm1 : m ≠ 1 := fun e => hh (AddMonoid.addOrderOf_eq_one_iff.1 e)
  have hm3 : 3 ≤ m := by have := Nat.odd_iff.1 hmodd; omega
  set H := AddSubgroup.zmultiples h
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (G ⧸ H)
  let f : G ⧸ H → Bool := fun q => decide (e q < e (-q))
  have hf : ∀ q : G ⧸ H, q ≠ 0 → f (-q) ≠ f q := by
    intro q hq
    have hne : e q ≠ e (-q) := fun h' => neg_ne_self_quot hodd H q hq (e.injective h').symm
    simp only [f, neg_neg]
    rcases lt_or_gt_of_ne hne with h' | h'
    · simp [h', not_lt.2 h'.le]
    · simp [h', not_lt.2 h'.le]
  let c : G → Bool := fun x =>
    if hx : ∃ k : ZMod m, k.val • h = x then colZ m hx.choose else f (x : G ⧸ H)
  -- key: for s = φ sk with sk non-mono for colZ, s is non-mono for c
  have key : ∀ sk : ZMod m, ¬ Mono (colZ m) sk → ¬ Mono c (sk.val • h) := by
    intro sk hsk
    rw [not_mono_iff] at hsk ⊢
    intro x y hxy hs
    by_cases hx : ∃ k : ZMod m, k.val • h = x
    · have hy : ∃ k : ZMod m, k.val • h = y := by
        refine ⟨sk - hx.choose, ?_⟩
        have := phi_add h (sk - hx.choose) hx.choose
        rw [sub_add_cancel, hx.choose_spec] at this
        rw [← hs] at this
        exact add_right_cancel (this.symm.trans (add_comm _ _))
      simp only [c, dite_cond_eq_true (eq_true hx), dite_cond_eq_true (eq_true hy)]
      apply hsk
      · intro e'; apply hxy; rw [← hx.choose_spec, ← hy.choose_spec, e']
      · apply phi_inj h
        rw [phi_add, hx.choose_spec, hy.choose_spec, hs]
    · have hy : ¬ ∃ k : ZMod m, k.val • h = y := by
        rintro ⟨k, hk⟩
        apply hx
        refine ⟨sk - k, ?_⟩
        have := phi_add h (sk - k) k
        rw [sub_add_cancel, hk, ← hs] at this
        exact add_right_cancel this.symm
      simp only [c, dite_cond_eq_false (eq_false hx), dite_cond_eq_false (eq_false hy)]
      have hq : (x : G ⧸ H) ≠ 0 := by
        rw [Ne, QuotientAddGroup.eq_zero_iff, mem_iff_phi]; exact hx
      have hsH : ((sk.val • h : G) : G ⧸ H) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples h) _)
      have hyq : (y : G ⧸ H) = -(x : G ⧸ H) := by
        have : (x : G ⧸ H) + (y : G ⧸ H) = 0 := by rw [← QuotientAddGroup.mk_add, hs, hsH]
        exact eq_neg_of_add_eq_zero_right this
      rw [hyq]
      exact (hf _ hq).symm
  have k0 := key 0 (not_mono_zero m hmodd)
  have k2 := key ((2 : ℕ) : ZMod m) (not_mono_two m hmodd hm3)
  rw [ZMod.val_zero, zero_nsmul] at k0
  rw [val_two m hm3, two_nsmul] at k2
  have hne : (0 : G) ≠ h + h := by
    intro e'
    apply hh
    apply double_injective hodd
    simp only [add_zero]
    exact e'.symm
  have hsub : ({0, h + h} : Finset G) ⊆ Finset.univ.filter (fun s : G => ¬ Mono c s) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl
    · exact k0
    · exact k2
  have hc2 : ({0, h + h} : Finset G).card = 2 := Finset.card_pair hne
  have hb := BP1_S3_bound hodd c
  have hcard : (Finset.univ.filter (fun s : G => ¬ Mono c s)).card = 2 := by
    have := Finset.card_le_card hsub; omega
  refine ⟨c, hcard, ?_⟩
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
    (fun s : G => Mono c s)
  rw [Finset.card_univ] at htot
  omega

end general



end LB2_BP1_S3


end V22_LB2_BP1_S3
