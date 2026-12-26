import Mathlib

/-!
# Permanent vanishing of the sheet matrix (seats O4, P1; T136)

The sheet matrix `X_n` pairs `1..n`: `m` and `k` are joined when `|m - k|` and `m + k` are both
prime (the pp cells of Goldbach.ods folded into a square). Its permanent is positive iff the
graph has a perfect matching (OEIS A342136).

* Lemma A1: two numbers prime to 3 can only be joined with difference 3 or sum 3.
* Matching bound: a perfect matching of `1..n` forces `n - 2⌊n/3⌋ ≤ 2 π(2n)`. So most
  numbers prime to 3 must be paired with multiples of 3, and there are too few of those.
* Tail: with the Rosser–Schoenfeld bound `π(x) < 1.25506 x / log x` as a named hypothesis, there
  is no perfect matching (the permanent is zero) for every `n ≥ 10^7`.

The range `14852 ≤ n < 10^7` is a finite computation (seat O4, sharper count `μ₃`), not done here.
-/

namespace GoldbachObservations.Permanent

/-- `m` and `k` are joined in the sheet graph. -/
def Edge (m k : ℕ) : Prop := (m < k ∧ (k - m).Prime ∨ k < m ∧ (m - k).Prime) ∧ (m + k).Prime

/-- A perfect matching of `1..n` in the sheet graph, as an involution `f`. -/
def PerfectMatching (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ m ∈ Finset.Icc 1 n, f m ∈ Finset.Icc 1 n ∧ f (f m) = m ∧ Edge m (f m)

theorem prime_eq_three {p : ℕ} (hp : p.Prime) (h : p % 3 = 0) : p = 3 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm

/-- **Lemma A1.** Two numbers prime to 3 are joined only with difference 3 or sum 3. -/
theorem edge_prime_to_three {m k : ℕ} (h : Edge m k) (hm : m % 3 ≠ 0) (hk : k % 3 ≠ 0) :
    (m + 3 = k ∨ k + 3 = m) ∨ m + k = 3 := by
  obtain ⟨hd, hs⟩ := h
  have hm' : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hk' : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hd with ⟨hlt, hp⟩ | ⟨hlt, hp⟩
  · by_cases heq : m % 3 = k % 3
    · have := prime_eq_three hp (by omega); omega
    · have := prime_eq_three hs (by omega); omega
  · by_cases heq : m % 3 = k % 3
    · have := prime_eq_three hp (by omega); omega
    · have := prime_eq_three hs (by omega); omega

/-- **Matching bound.** A perfect matching of `1..n` forces `n - 2⌊n/3⌋ ≤ 2 π(2n)`. -/
theorem matching_bound {n : ℕ} {f : ℕ → ℕ} (hf : PerfectMatching n f) :
    n - 2 * (n / 3) ≤ 2 * Nat.primeCounting (2 * n) := by
  classical
  set I := Finset.Icc 1 n
  set T := I.filter (fun m => m % 3 = 0)
  set U := I.filter (fun m => m % 3 ≠ 0)
  set U1 := U.filter (fun m => f m % 3 = 0)
  set U2 := U.filter (fun m => f m % 3 ≠ 0)
  set P := Nat.primesBelow (2 * n + 1)
  have hI : I.card = n := by simp [I]
  have hIT : T.card + U.card = I.card := by
    simpa [T, U] using Finset.card_filter_add_card_filter_not (s := I) (p := fun m => m % 3 = 0)
  have hU : U1.card + U2.card = U.card := by
    simpa [U1, U2] using Finset.card_filter_add_card_filter_not (s := U) (p := fun m => f m % 3 = 0)
  -- |T| ≤ n / 3
  have hT : T.card ≤ n / 3 := by
    have hsub : T ⊆ (Finset.Icc 1 (n / 3)).image (fun t => 3 * t) := by
      intro m hm
      simp only [T, I, Finset.mem_filter, Finset.mem_Icc] at hm
      simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨m / 3, ⟨by omega, by omega⟩, by omega⟩
    calc T.card ≤ ((Finset.Icc 1 (n / 3)).image (fun t => 3 * t)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (n / 3)).card := Finset.card_image_le
      _ = n / 3 := by simp
  -- |U1| ≤ |T|: f is injective and sends U1 into T
  have hU1 : U1.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn f
    · intro m hm
      rw [Finset.mem_coe] at hm ⊢
      simp only [U1, U, Finset.mem_filter] at hm
      simp only [T, Finset.mem_filter]
      exact ⟨(hf m hm.1.1).1, hm.2⟩
    · intro m hm m' hm' heq
      rw [Finset.mem_coe] at hm hm'
      simp only [U1, U, Finset.mem_filter] at hm hm'
      have h1 := (hf m hm.1.1).2.1
      have h2 := (hf m' hm'.1.1).2.1
      rw [← h1, ← h2, heq]
  -- |U2| ≤ 2 |P|: m ↦ m + f m is at most 2-to-1 into the primes ≤ 2n
  have hU2 : U2.card ≤ 2 * P.card := by
    have hmul := Finset.card_le_mul_card_image (f := fun m => m + f m) U2 2 (by
      intro s _
      have hsub : U2.filter (fun m => m + f m = s) ⊆
          (if s = 3 then ({1, 2} : Finset ℕ) else {(s - 3) / 2, (s + 3) / 2}) := by
        intro m hm
        simp only [U2, U, I, Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨⟨⟨hm1, hmn⟩, hm3⟩, hfm3⟩, hs⟩ := hm
        have hfm := hf m (by simp; omega)
        have hfm1 := hfm.1
        simp only [Finset.mem_Icc] at hfm1
        have hA1 := edge_prime_to_three hfm.2.2 hm3 hfm3
        split_ifs with h3
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc (U2.filter (fun m => m + f m = s)).card
          ≤ (if s = 3 then ({1, 2} : Finset ℕ) else {(s - 3) / 2, (s + 3) / 2}).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := by split_ifs <;> exact Finset.card_le_two)
    have himg : U2.image (fun m => m + f m) ⊆ P := by
      intro s hs
      simp only [Finset.mem_image] at hs
      obtain ⟨m, hm, rfl⟩ := hs
      simp only [U2, U, I, Finset.mem_filter, Finset.mem_Icc] at hm
      have hfm := hf m (by simp; omega)
      have hfm1 := hfm.1
      simp only [Finset.mem_Icc] at hfm1
      simp only [P, Nat.primesBelow, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hfm.2.2.2⟩
    calc U2.card ≤ 2 * (U2.image (fun m => m + f m)).card := hmul
      _ ≤ 2 * P.card := Nat.mul_le_mul_left 2 (Finset.card_le_card himg)
  have hP : P.card = Nat.primeCounting (2 * n) := by
    simp only [P, Nat.primesBelow_card_eq_primeCounting']
    rfl
  omega

/-- The Rosser–Schoenfeld bound (1962), taken as a named hypothesis (it is not in Mathlib). -/
def RosserSchoenfeld : Prop :=
  ∀ x : ℕ, 17 ≤ x → (Nat.primeCounting x : ℝ) < 1.25506 * x / Real.log x

theorem log_gt_sixteen {x : ℝ} (hx : 2 * 10 ^ 7 ≤ x) : 16 < Real.log x := by
  have h1 : Real.exp 16 < 2 * 10 ^ 7 := by
    have : Real.exp 16 = Real.exp 1 ^ 16 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 16 < (2.7182818286 : ℝ) ^ 16 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < 2 * 10 ^ 7 := by norm_num
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith

/-- **Permanent vanishing, tail.** Assuming Rosser–Schoenfeld, the sheet graph on `1..n` has no
perfect matching (so `perm X_n = 0`) for every `n ≥ 10^7`. -/
theorem no_perfect_matching_of_large (hRS : RosserSchoenfeld) {n : ℕ} (hn : 10 ^ 7 ≤ n)
    (f : ℕ → ℕ) : ¬ PerfectMatching n f := by
  intro hf
  have hb := matching_bound hf
  have h3 : n ≤ 3 * (n - 2 * (n / 3)) := by omega
  have hpi := hRS (2 * n) (by omega)
  have hx : (2 * 10 ^ 7 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    push_cast
    have : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog := log_gt_sixteen hx
  have hxpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by linarith
  have hdiv : 1.25506 * ((2 * n : ℕ) : ℝ) / Real.log ((2 * n : ℕ) : ℝ) <
      1.25506 * ((2 * n : ℕ) : ℝ) / 16 :=
    div_lt_div_of_pos_left (by positivity) (by norm_num) hlog
  have hcast : (n : ℝ) ≤ 6 * (Nat.primeCounting (2 * n) : ℝ) := by
    have : n ≤ 6 * Nat.primeCounting (2 * n) := by omega
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by
    have : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  push_cast at hdiv hpi
  nlinarith

end GoldbachObservations.Permanent
