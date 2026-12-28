import Mathlib

/-!
# v20 run (26 Dec 2026), seat O21: Lemma D (duality) and Theorem T (residue forcing)

In column `N` of the combination triangle, `S(N)` is the set of smaller summands `p` and `L(N)` the
set of larger summands `q = N - p` of the partitions `N = p + q` with `p ≤ q`, both summands in a
set `A` (here the odd primes).

* **Lemma D** (order-only, any `A`): for `N ≤ N'` and `c = N' - N`, `L(N) = L(N')` iff
  `S(N') = S(N) + c`, and `S(N) = S(N')` iff `L(N') = L(N) + c`.
* **Theorem T** (odd primes): let `l` be an odd prime.
  (i) If `S(N) = S(N')` and `N > 2l`, then no partition of `N` has `p ≡ N' (mod l)` and no
  partition of `N'` has `p ≡ N (mod l)`. When `l ∤ c` and `N' ≢ 0`, the class `N' mod l` is
  admissible for `N`.
  (ii) If `L(N) = L(N')`, then `p ≡ -c (mod l)` forces `p = l - c` in `S(N)`, and `p' ≡ c (mod l)`
  forces `p' = l + c` in `S(N')`.
-/

namespace GoldbachObservations.O21

open Finset

/-- Smaller summands of column `N` with both summands in `A`. -/
def S (A : ℕ → Prop) [DecidablePred A] (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter (fun p => A p ∧ A (N - p) ∧ p ≤ N - p)

/-- Larger summands of column `N`. -/
def L (A : ℕ → Prop) [DecidablePred A] (N : ℕ) : Finset ℕ := (S A N).image (N - ·)

/-- Reflection `x ↦ N - x`. -/
def refl (N : ℕ) (X : Finset ℕ) : Finset ℕ := X.image (N - ·)

lemma refl_refl {N : ℕ} {X : Finset ℕ} (h : ∀ x ∈ X, x ≤ N) : refl N (refl N X) = X := by
  unfold refl
  rw [image_image]
  conv_rhs => rw [← image_id (s := X)]
  apply image_congr
  intro x hx
  simp only [Function.comp, id]
  have := h x hx; omega

lemma S_le (A : ℕ → Prop) [DecidablePred A] (N : ℕ) : ∀ x ∈ S A N, x ≤ N := by
  intro x hx; have := (mem_filter.1 hx).1; simp at this; omega

lemma L_le (A : ℕ → Prop) [DecidablePred A] (N : ℕ) : ∀ x ∈ L A N, x ≤ N := by
  intro x hx; obtain ⟨y, -, rfl⟩ := mem_image.1 hx; omega

lemma S_eq_refl_L (A : ℕ → Prop) [DecidablePred A] (N : ℕ) : S A N = refl N (L A N) :=
  (refl_refl (S_le A N)).symm

/-- The generic duality behind Lemma D. -/
lemma duality {N N' : ℕ} (hNN : N ≤ N') {X Y : Finset ℕ} (hX : ∀ x ∈ X, x ≤ N)
    (hY : ∀ y ∈ Y, y ≤ N') : refl N X = refl N' Y ↔ Y = X.image (· + (N' - N)) := by
  constructor
  · intro h
    rw [← refl_refl hY, ← h]
    unfold refl
    rw [image_image]
    apply image_congr
    intro x hx
    simp only [Function.comp]
    have := hX x hx; omega
  · rintro rfl
    unfold refl
    rw [image_image]
    apply image_congr
    intro x hx
    simp only [Function.comp]
    have := hX x hx; omega

/-- **Lemma D** (order-only). -/
theorem lemmaD (A : ℕ → Prop) [DecidablePred A] {N N' : ℕ} (h : N ≤ N') :
    (L A N = L A N' ↔ S A N' = (S A N).image (· + (N' - N))) ∧
    (S A N = S A N' ↔ L A N' = (L A N).image (· + (N' - N))) := by
  refine ⟨duality h (S_le A N) (S_le A N'), ?_⟩
  rw [S_eq_refl_L A N, S_eq_refl_L A N']
  exact duality h (L_le A N) (L_le A N')

/-- Odd primes. -/
def OP (p : ℕ) : Prop := p.Prime ∧ p ≠ 2

instance : DecidablePred OP := fun _ => inferInstanceAs (Decidable (_ ∧ _))

lemma mem_S {N p : ℕ} : p ∈ S OP N ↔ p ≤ N ∧ OP p ∧ OP (N - p) ∧ p ≤ N - p := by
  unfold S; simp only [mem_filter, mem_range]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-- A prime divisible by `l` is `l`. -/
lemma eq_of_dvd {l q : ℕ} (hl : l.Prime) (hq : q.Prime) (h : l ∣ q) : q = l :=
  ((Nat.prime_dvd_prime_iff_eq hl hq).1 h).symm

/-- **Theorem T (i).** Equal smaller-summand sets force class avoidance. -/
theorem theoremT_i {l N N' : ℕ} (hl : l.Prime) (hN : 2 * l < N) (hNN : N ≤ N')
    (h : S OP N = S OP N') :
    (∀ p ∈ S OP N, p % l ≠ N' % l) ∧ (∀ p ∈ S OP N', p % l ≠ N % l) := by
  constructor
  · intro p hp hmod
    have hp' := mem_S.1 (h ▸ hp)
    have hdvd : l ∣ N' - p := (Nat.modEq_iff_dvd' hp'.1).1 hmod
    have := eq_of_dvd hl hp'.2.2.1.1 hdvd
    omega
  · intro p hp hmod
    have hp' := mem_S.1 (h.symm ▸ hp)
    have hdvd : l ∣ N - p := (Nat.modEq_iff_dvd' hp'.1).1 hmod
    have := eq_of_dvd hl hp'.2.2.1.1 hdvd
    omega

/-- The avoided class is admissible: it is neither `0` nor `N mod l`, when `N' ≢ 0` and `l ∤ c`. -/
theorem admissible_class {l N N' : ℕ} (hNN : N ≤ N') (hc : ¬ l ∣ N' - N) (h0 : N' % l ≠ 0) :
    N' % l ≠ 0 ∧ N' % l ≠ N % l :=
  ⟨h0, fun h => hc ((Nat.modEq_iff_dvd' hNN).1 h.symm)⟩

/-- **Theorem T (ii).** Equal larger-summand sets: one exceptional partition per class. -/
theorem theoremT_ii {l N N' : ℕ} (hl : l.Prime) (hNN : N ≤ N') (h : L OP N = L OP N') :
    (∀ p ∈ S OP N, (p + (N' - N)) % l = 0 → p = l - (N' - N)) ∧
    (∀ p ∈ S OP N', p % l = (N' - N) % l → p = l + (N' - N)) := by
  have hD := (lemmaD OP hNN).1.1 h
  constructor
  · intro p hp hmod
    have hp' : p + (N' - N) ∈ S OP N' := hD ▸ mem_image_of_mem _ hp
    have := eq_of_dvd hl (mem_S.1 hp').2.1.1 (Nat.dvd_of_mod_eq_zero hmod)
    omega
  · intro p hp hmod
    rw [hD] at hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    have hx0 : l ∣ x := by
      have h1 : (x + (N' - N)) % l = (0 + (N' - N)) % l := by rw [zero_add]; exact hmod
      exact (Nat.dvd_iff_mod_eq_zero).2 (Nat.ModEq.add_right_cancel' _ h1)
    have := eq_of_dvd hl (mem_S.1 hx).2.1.1 hx0
    omega

/-- One of O21's collisions: `S(26) = S(44) = {3, 7, 13}`. -/
example : S OP 26 = {3, 7, 13} ∧ S OP 44 = {3, 7, 13} := by decide

end GoldbachObservations.O21
