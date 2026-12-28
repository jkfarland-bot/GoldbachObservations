import Mathlib

/-!
# v21 run (28 Dec 2026), Lemma T: Fermat-tight cells of the lattice `v = n² - d²`

The cell `(n, d)`, `0 ≤ d < n`, of the Fermat lattice carries `v = n² - d² = (n - d)(n + d)`. Call it
*tight* when `v` has no divisor in the window `(n - d, n]`. Then
(i) the cell is tight when `n + d` is prime;
(ii) the cell is tight when `n - d` is an odd prime and `2d ≤ n` (false for `n - d = 2`: `(4, 2)`);
(iii) the cell is tight when `d² < n` (known; stated for contrast).
(Blind check: BP14.)
-/

namespace GoldbachObservations.V21LemmaT

/-- `v = n² - d²` has no divisor in `(n - d, n]`. -/
def Tight (n d : ℕ) : Prop := ∀ a, n - d < a → a ≤ n → ¬ a ∣ n ^ 2 - d ^ 2

lemma sq_sub_sq_eq (n d : ℕ) : n ^ 2 - d ^ 2 = (n - d) * (n + d) := by
  rw [Nat.sq_sub_sq, mul_comm]

theorem lemmaT_i (n d : ℕ) (hd : d < n) (hq : (n + d).Prime) : Tight n d := by
  intro a h1 h2 ha
  rw [sq_sub_sq_eq n d] at ha
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · omega
  have hcop : Nat.Coprime (n + d) a := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_right ha)
  omega

theorem lemmaT_ii (n d : ℕ) (hd : d < n) (hp : (n - d).Prime) (hodd : Odd (n - d))
    (h2 : 2 * d ≤ n) : Tight n d := by
  intro a h1 h2' ha
  rw [sq_sub_sq_eq n d] at ha
  set p := n - d with hpdef
  have hpo : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hmo : (n + d) % 2 = 1 := by omega
  obtain ⟨a1, a2, ha1, ha2, rfl⟩ := Nat.dvd_mul.mp ha
  obtain ⟨k, hk⟩ := ha2
  rcases (Nat.dvd_prime hp).mp ha1 with rfl | rfl
  · -- a = a2 divides n + d
    rw [one_mul] at h1 h2'
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
    · omega
    · omega
    · omega
    · have : 3 * a2 ≤ a2 * k := by nlinarith
      omega
  · -- a = p * a2
    rcases (by omega : a2 = 0 ∨ a2 = 1 ∨ a2 = 2 ∨ 3 ≤ a2) with rfl | rfl | rfl | h3
    · omega
    · omega
    · omega
    · have : 3 * p ≤ p * a2 := by nlinarith
      have := hp.two_le
      omega

theorem lemmaT_iii (n d : ℕ) (hd : d * d < n) : Tight n d := by
  intro a h1 h2 ha
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · omega
  have hdn : d < n := by nlinarith
  set j := n - a with hj
  have hjd : j < d := by omega
  have han : a = n - j := by omega
  -- n² - d² = a (n + j) + (j² ... ) : a ∣ d² - j²
  have hv : n ^ 2 - d ^ 2 + (d * d - j * j) = a * (n + j) := by
    have hjj : j * j ≤ d * d := Nat.mul_le_mul hjd.le hjd.le
    have hdd : d ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hdn.le 2
    zify [hjj, hdd, (by omega : j ≤ n)] at han ⊢
    rw [han]; ring
  have hdvd : a ∣ d * d - j * j := by
    have : a ∣ a * (n + j) := dvd_mul_right _ _
    rw [← hv] at this
    exact (Nat.dvd_add_right ha).mp this
  have hpos : 0 < d * d - j * j := by
    have : j * j < d * d := Nat.mul_lt_mul'' hjd hjd
    omega
  have hle := Nat.le_of_dvd hpos hdvd
  have : j ≤ j * j := Nat.le_mul_self j
  omega

end GoldbachObservations.V21LemmaT
