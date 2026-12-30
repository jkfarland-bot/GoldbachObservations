import Mathlib

namespace V22_LB7_E3_3


/-! E3-3 request (lean/REQUESTS.md; lanes/E3/E3-3/NOTE.md s.E): Lemma E' and the X1 degree-4 obstruction over F_3.
LB-7, v22 run15h_1229. -/

namespace LB7E33
open Polynomial

lemma three_eq_zero : (3 : (ZMod 3)[X]) = 0 := by
  rw [← (map_ofNat C 3), show (OfNat.ofNat 3 : ZMod 3) = 0 by decide, C_0]

/-- the three identities, literally as requested (over ZMod 3). -/
theorem sq1 : ((X ^ 2 + 1) ^ 2 : (ZMod 3)[X]) = X ^ 4 - X ^ 2 + 1 := by
  linear_combination (X ^ 2 : (ZMod 3)[X]) * three_eq_zero
theorem sq2 : ((X ^ 2 + 2 * X + 2) ^ 2 : (ZMod 3)[X]) = X ^ 4 + X ^ 3 - X ^ 2 - X + 1 := by
  linear_combination (X ^ 3 + 3 * X ^ 2 + 3 * X + 1 : (ZMod 3)[X]) * three_eq_zero
theorem sq3 : ((X ^ 2 + X + 2) ^ 2 : (ZMod 3)[X]) = X ^ 4 - X ^ 3 - X ^ 2 + X + 1 := by
  linear_combination (X ^ 3 + 2 * X ^ 2 + X + 1 : (ZMod 3)[X]) * three_eq_zero

lemma not_irred_mul_self {R : Type*} [CommMonoid R] (g : R) : ¬ Irreducible (g * g) := by
  intro h
  exact h.not_isUnit ((h.isUnit_or_isUnit rfl).elim (fun u => u.mul u) (fun u => u.mul u))

lemma quartic_form (Q : (ZMod 3)[X]) (hm : Q.Monic) (hd : Q.natDegree = 4) :
    Q = X ^ 4 + C (Q.coeff 3) * X ^ 3 + C (Q.coeff 2) * X ^ 2 + C (Q.coeff 1) * X + C (Q.coeff 0) := by
  have h4 : Q.coeff 4 = 1 := by rw [← hd]; exact hm
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow, hd]
  simp [Finset.sum_range_succ, h4]
  ring

set_option synthInstance.maxSize 1000 in
lemma coeff_cases : ∀ a b c d : ZMod 3, d = 1 → 1 + a + b + c + d = 1 → 16 + 8 * a + 4 * b + 2 * c + d = 1 →
    (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 1) := by decide

/-- Lemma E' (eval form): a monic quartic over F_3 with Q(0) = Q(1) = Q(2) = 1 is one of the three squares, so it
is not irreducible. -/
theorem lemmaE' (Q : (ZMod 3)[X]) (hm : Q.Monic) (hd : Q.natDegree = 4) (hv : ∀ a : ZMod 3, Q.eval a = 1) :
    ¬ Irreducible Q := by
  have hQ := quartic_form Q hm hd
  set a := Q.coeff 3
  set b := Q.coeff 2
  set c := Q.coeff 1
  set d := Q.coeff 0
  have e0 : Q.eval 0 = d := by
    rw [hQ]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have e1 : Q.eval 1 = 1 + a + b + c + d := by
    rw [hQ]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have e2 : Q.eval 2 = 16 + 8 * a + 4 * b + 2 * c + d := by
    rw [hQ]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hd1 : d = 1 := by rw [← e0]; exact hv 0
  have h1 := hv 1; rw [e1] at h1
  have h2 := hv 2; rw [e2] at h2
  rw [hQ, hd1]
  rcases coeff_cases a b c d hd1 h1 h2 with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> rw [ha, hb, hc]
  · have : (X ^ 4 + C 0 * X ^ 3 + C 2 * X ^ 2 + C 0 * X + C 1 : (ZMod 3)[X]) = (X ^ 2 + 1) * (X ^ 2 + 1) := by
      simp [map_ofNat]; ring
    rw [this]; exact not_irred_mul_self _
  · have : (X ^ 4 + C 1 * X ^ 3 + C 2 * X ^ 2 + C 2 * X + C 1 : (ZMod 3)[X]) =
        (X ^ 2 + 2 * X + 2) * (X ^ 2 + 2 * X + 2) := by
      simp [map_ofNat]
      linear_combination (-(X ^ 3 + 2 * X ^ 2 + 2 * X + 1) : (ZMod 3)[X]) * three_eq_zero
    rw [this]; exact not_irred_mul_self _
  · have : (X ^ 4 + C 2 * X ^ 3 + C 2 * X ^ 2 + C 1 * X + C 1 : (ZMod 3)[X]) =
        (X ^ 2 + X + 2) * (X ^ 2 + X + 2) := by
      simp [map_ofNat]
      linear_combination (-(X ^ 2 + X + 1) : (ZMod 3)[X]) * three_eq_zero
    rw [this]; exact not_irred_mul_self _

/-- Lemma E' (divisibility form, as in the request): no irreducible monic quartic is = 1 mod X^3 - X. -/
theorem lemmaE'_dvd (Q : (ZMod 3)[X]) (hm : Q.Monic) (hd : Q.natDegree = 4) (hdiv : (X ^ 3 - X) ∣ Q - 1) :
    ¬ Irreducible Q := by
  apply lemmaE' Q hm hd
  intro a
  obtain ⟨g, hg⟩ := hdiv
  have hu : ∀ a : ZMod 3, a ^ 3 - a = 0 := by decide
  have := congrArg (eval a) hg
  simp only [eval_sub, eval_one, eval_mul, eval_pow, eval_X, hu a, zero_mul] at this
  exact sub_eq_zero.1 this

lemma no_root_of_irred {Q : (ZMod 3)[X]} (hQ : Irreducible Q) (hd : Q.natDegree ≠ 1) (a : ZMod 3) :
    Q.eval a ≠ 0 := by
  intro h
  have := degree_eq_one_of_irreducible_of_root hQ (x := a) h
  exact hd (natDegree_eq_of_degree_eq_some this)

/-- X1 in degree 4: if F(a) = 2 for a = 0, 1, 2 there is no F = P + Q with P, Q monic irreducible,
deg P < 4 = deg Q. -/
theorem X1_deg4 (F P Q : (ZMod 3)[X]) (hF : ∀ a : ZMod 3, F.eval a = 2) (hsum : F = P + Q)
    (hPm : P.Monic) (hPi : Irreducible P) (_hPd : P.natDegree < 4)
    (hQm : Q.Monic) (hQi : Irreducible Q) (hQd : Q.natDegree = 4) : False := by
  have hQ0 : ∀ a, Q.eval a ≠ 0 := no_root_of_irred hQi (by omega)
  have hPQ : ∀ a, P.eval a + Q.eval a = 2 := fun a => by rw [← eval_add, ← hsum, hF a]
  have hP0 : P.natDegree ≠ 0 := by
    intro h0
    exact hPi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hPm h0]; exact isUnit_one)
  by_cases h1 : P.natDegree = 1
  · have hP := hPm.eq_X_add_C h1
    set c := P.coeff 0
    have hv := hPQ (2 - c)
    rw [hP] at hv
    simp only [eval_add, eval_X, eval_C, sub_add_cancel] at hv
    exact hQ0 (2 - c) (by linear_combination hv)
  · have hPr : ∀ a, P.eval a ≠ 0 := no_root_of_irred hPi h1
    have key : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x + y = 2 → y = 1 := by decide
    exact lemmaE' Q hQm hQd (fun a => key _ _ (hPr a) (hQ0 a) (hPQ a)) hQi

end LB7E33



end V22_LB7_E3_3
