import Mathlib

/-!
# E4-4: G1 and Theorem REL-U (v22 run, lanes/E4/E4-4/LAB.md G1, G2)

`Rel B X` = odd primes `p ≤ X/2` with `lpf(X - p) > B`.
* `g1`: every odd Goldbach summand `p ≤ X/2` of an even `X > 2B` lies in `Rel B X`.
* `relU`: if `X` is even, divisible by every odd prime `≤ B`, and for each prime `p` of a set `P`
  of primes in `(B, C]` there is a prime `l p` with `l p ∣ X - p` and `l p < X - p`, and `P`
  contains every prime of `(B, C]`, then no prime `≤ C` is a Goldbach summand of `X`, and every
  `p ∈ P` with `2p ≤ X` lies in `Rel B X`.
* `relU_exists`: for every `B ≥ 2` and `C`, there are arbitrarily large such `X` (CRT with
  moduli `nth prime (C + p)`). So the rank `s_B(X)` of the least summand in `Rel B X` is
  unbounded for every `B`.
-/

namespace V22Q_RelU

def Rel (B X : ℕ) : Finset ℕ :=
  (Finset.range (X / 2 + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ B < (X - p).minFac)

/-- G1 (i) -/
theorem g1 {B X p : ℕ} (hX : 2 * B < X) (he : X % 2 = 0) (hp : p.Prime) (h2 : p ≠ 2)
    (hle : p ≤ X / 2) (hq : (X - p).Prime) : p ∈ Rel B X := by
  simp only [Rel, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, hp, h2, ?_⟩
  rw [hq.minFac_eq]; omega

/-- G1 (ii): the least summand is at least `min Rel` -/
theorem g1_min {B X p : ℕ} (hX : 2 * B < X) (he : X % 2 = 0) (hp : p.Prime) (h2 : p ≠ 2)
    (hle : p ≤ X / 2) (hq : (X - p).Prime) (hne : (Rel B X).Nonempty) :
    (Rel B X).min' hne ≤ p :=
  Finset.min'_le _ _ (g1 hX he hp h2 hle hq)

lemma composite_of {m l : ℕ} (hl : 2 ≤ l) (h : l ∣ m) (hlt : l < m) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd l h with e | e <;> omega

theorem relU {B C X : ℕ} (P : Finset ℕ) (l : ℕ → ℕ)
    (he : X % 2 = 0)
    (hB : ∀ q, q.Prime → q ≠ 2 → q ≤ B → q ∣ X)
    (hP : ∀ p, p.Prime → B < p → p ≤ C → p ∈ P)
    (hPp : ∀ p ∈ P, p.Prime ∧ B < p)
    (hl : ∀ p ∈ P, (l p).Prime ∧ l p ∣ X - p ∧ l p < X - p)
    (hXB : 2 * B < X) (hB3 : 3 ≤ B) :
    (∀ p, p.Prime → p ≤ C → ¬ (X - p).Prime) ∧
    (∀ p ∈ P, 2 * p ≤ X → p ∈ Rel B X) := by
  have hodd : ∀ p, p.Prime → p ≠ 2 → p % 2 = 1 := fun p hp h2 =>
    (hp.eq_two_or_odd).resolve_left h2
  refine ⟨fun p hp hC => ?_, fun p hpP h2p => ?_⟩
  · by_cases h2 : p = 2
    · subst h2
      exact composite_of (l := 2) le_rfl (Nat.dvd_of_mod_eq_zero (by omega)) (by omega)
    by_cases hpB : p ≤ B
    · have hd : p ∣ X - p := Nat.dvd_sub (hB p hp h2 hpB) dvd_rfl
      exact composite_of hp.two_le hd (by omega)
    · obtain ⟨lp, hd, hlt⟩ := hl p (hP p hp (by omega) hC)
      exact composite_of lp.two_le hd hlt
  · obtain ⟨hp, hBp⟩ := hPp p hpP
    obtain ⟨lp, hd, hlt⟩ := hl p hpP
    have h2 : p ≠ 2 := by omega
    simp only [Rel, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, h2, ?_⟩
    by_contra hle
    push Not at hle
    have hX1 : X - p ≠ 1 := by omega
    have hmp := Nat.minFac_prime hX1
    set q := (X - p).minFac
    have hqd : q ∣ X - p := Nat.minFac_dvd _
    by_cases hq2 : q = 2
    · have : 2 ∣ X - p := hq2 ▸ hqd
      have := hodd p hp h2; omega
    · have hqX := hB q hmp hq2 hle
      have hqp : q ∣ p := by
        have := Nat.dvd_sub hqX hqd
        rwa [Nat.sub_sub_self (by omega)] at this
      rcases hp.eq_one_or_self_of_dvd q hqp with e | e
      · exact hmp.one_lt.ne' e
      · omega


/-- the moduli: distinct primes above `C + p` -/
noncomputable def lmod (C p : ℕ) : ℕ := Nat.nth Nat.Prime (C + p)

lemma lmod_prime (C p : ℕ) : (lmod C p).Prime := Nat.prime_nth_prime _

lemma lmod_ge (C p : ℕ) : C + p ≤ lmod C p :=
  Nat.le_nth (fun hf => absurd hf Nat.infinite_setOfPred_prime)

lemma lmod_inj (C : ℕ) : Function.Injective (lmod C) := by
  intro a b h
  have := Nat.nth_injective Nat.infinite_setOfPred_prime h
  omega

/-- REL-U, existence: arbitrarily large `X` satisfying the hypotheses of `relU`
for `P` = all primes in `(B, C]` and `l = lmod C`. -/
theorem relU_exists (B C N : ℕ) (hB : 3 ≤ B) : ∃ X, N ≤ X ∧ X % 2 = 0 ∧
    (∀ q, q.Prime → q ≠ 2 → q ≤ B → q ∣ X) ∧
    (∀ p, p.Prime → B < p → p ≤ C →
      (lmod C p).Prime ∧ lmod C p ∣ X - p ∧ lmod C p < X - p) := by
  classical
  let Ps : Finset ℕ := (Finset.range (C + 1)).filter (fun p => p.Prime ∧ B < p)
  let T1 : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime
  let t : Finset ℕ := T1 ∪ Ps.image (lmod C)
  let a : ℕ → ℕ := fun q => if q ≤ B then 0 else ∑ p ∈ Ps.filter (fun p => lmod C p = q), p
  have tprime : ∀ q ∈ t, q.Prime := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact (Finset.mem_filter.mp h).2
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h; exact lmod_prime C p
  have hs : ∀ i ∈ t, id i ≠ 0 := fun i hi => (tprime i hi).ne_zero
  have pp : Set.Pairwise t (Function.onFun Nat.Coprime id) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (tprime i hi) (tprime j hj)).mpr hij
  let X0 := (Nat.chineseRemainderOfFinset a id t hs pp).1
  have hX0 := (Nat.chineseRemainderOfFinset a id t hs pp).2
  let Q := ∏ i ∈ t, id i
  have hQ : 0 < Q := Finset.prod_pos (fun i hi => (tprime i hi).pos)
  obtain ⟨L, hL⟩ : ∃ L, L = N + ∑ p ∈ Finset.range (C + 1), (lmod C p + p) + 1 := ⟨_, rfl⟩
  let X := X0 + Q * L
  have cong : ∀ i ∈ t, X ≡ a i [MOD i] := by
    intro i hi
    have h1 : Q * L ≡ 0 [MOD i] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hi) L)
    have := (Nat.ModEq.add_left X0 h1)
    simpa using this.trans (hX0 i hi)
  have hLX : L ≤ X := by
    have : L ≤ Q * L := Nat.le_mul_of_pos_left L hQ
    exact this.trans (Nat.le_add_left _ _)
  have hsum : ∀ p, p ≤ C → lmod C p + p < L := by
    intro p hp
    have := Finset.single_le_sum (s := Finset.range (C + 1)) (f := fun p => lmod C p + p)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show p < C + 1 by omega))
    omega
  refine ⟨X, by omega, ?_, ?_, ?_⟩
  · have h2 : (2 : ℕ) ∈ t := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)
    have := cong 2 h2
    simp only [a, show (2 : ℕ) ≤ B by omega, ite_true] at this
    exact this
  · intro q hq _ hqB
    have hqt : q ∈ t := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩)
    have := cong q hqt
    simp only [a, hqB, ite_true] at this
    exact Nat.modEq_zero_iff_dvd.mp this
  · intro p hp hBp hpC
    have hpP : p ∈ Ps := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hBp⟩
    have hlt : lmod C (p) ∈ t := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpP)
    have hge := lmod_ge C p
    have hfil : Ps.filter (fun p' => lmod C p' = lmod C p) = {p} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩; exact lmod_inj C h
      · rintro rfl; exact ⟨hpP, rfl⟩
    have hc := cong _ hlt
    simp only [a, show ¬ lmod C p ≤ B by omega, ite_false, hfil, Finset.sum_singleton] at hc
    have hpX : p ≤ X := by have := hsum p hpC; omega
    refine ⟨lmod_prime C p, (Nat.modEq_iff_dvd' hpX).mp hc.symm, ?_⟩
    have := hsum p hpC
    omega

/-- REL-U: for every `B ≥ 3` and `C` there are arbitrarily large even `X` with no Goldbach summand
`≤ C` and every prime of `(B, C]` released at level `B`; so `r(X) = 0` or `s_B(X) > π(C) - π(B)`. -/
theorem relU_unbounded (B C N : ℕ) (hB : 3 ≤ B) : ∃ X, N ≤ X ∧ X % 2 = 0 ∧
    (∀ p, p.Prime → p ≤ C → ¬ (X - p).Prime) ∧
    (∀ p, p.Prime → B < p → p ≤ C → 2 * p ≤ X → p ∈ Rel B X) := by
  obtain ⟨X, hN, he, hq, hl⟩ := relU_exists B C (N + 2 * B + 1) hB
  let P := (Finset.range (C + 1)).filter (fun p => p.Prime ∧ B < p)
  have key := relU (B := B) (C := C) (X := X) P (lmod C) he hq
    (fun p hp hBp hpC => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hBp⟩)
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp)
      exact hl p h2 h3 (by have := Finset.mem_range.mp h1; omega))
    (by omega) hB
  refine ⟨X, by omega, he, key.1, fun p hp hBp hpC h2 => key.2 p ?_ h2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hBp⟩

end V22Q_RelU

#print axioms V22Q_RelU.g1
#print axioms V22Q_RelU.relU
#print axioms V22Q_RelU.relU_exists
#print axioms V22Q_RelU.relU_unbounded
