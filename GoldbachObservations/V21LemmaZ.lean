import Mathlib

/-!
# v21 run (28 Dec 2026), lane G3: Lemma Z (the reciprocity pin on a Goldbach column)

For even `N` and odd `p < N`, put `n = N - p` and `N* = N` if `4 ∣ N`, `N* = -N` if `N ≡ 2 (mod 4)`.
Then the Jacobi symbol `(N | n)` equals `(N* | p)`. For prime `p` the right side is a Legendre symbol
that depends only on `p` and the class of `N`, so the parity of the number of prime factors of
`N - p` that are inert in `ℚ(√N)` is fixed by `p` alone. (Blind check: BP9.)
-/

namespace GoldbachObservations.V21LemmaZ

/-- `N* = N` if `4 ∣ N`, else `-N`. -/
def Nstar (N : ℕ) : ℤ := if 4 ∣ N then (N : ℤ) else -(N : ℤ)

theorem lemma_Z (N p : ℕ) (hN : Even N) (hp : Odd p) (hlt : p < N) :
    jacobiSym (N : ℤ) (N - p) = jacobiSym (Nstar N) p := by
  set n := N - p with hn
  have hNe : N = p + n := by omega
  have hnodd : Odd n := by
    rcases hN with ⟨k, hk⟩; rcases hp with ⟨j, hj⟩; exact ⟨k - j - 1, by omega⟩
  -- (N | n) = (p | n)
  have h1 : jacobiSym (N : ℤ) n = jacobiSym (p : ℤ) n := by
    apply jacobiSym.mod_left'
    rw [hNe]; push_cast; simp [Int.add_emod_right]
  -- (n | p) = (N | p)
  have h2 : jacobiSym (n : ℤ) p = jacobiSym (N : ℤ) p := by
    apply jacobiSym.mod_left'
    rw [hNe]; push_cast; simp [Int.add_emod_left]
  rw [h1]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp with ⟨j, hj⟩; omega
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by rcases hnodd with ⟨j, hj⟩; omega
  unfold Nstar
  split_ifs with h4
  · -- 4 ∣ N: one of p, n is 1 mod 4
    rw [← h2]
    rcases hp4 with hp4 | hp4
    · exact jacobiSym.quadratic_reciprocity_one_mod_four hp4 hnodd
    · have : n % 4 = 1 := by omega
      exact (jacobiSym.quadratic_reciprocity_one_mod_four this hp).symm
  · -- N ≡ 2 mod 4: p ≡ n mod 4
    rw [show (-(N : ℤ)) = (-1) * (N : ℤ) by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hp, ← h2]
    rcases hp4 with hp4 | hp4
    · have hn1 : n % 4 = 1 := by rcases hN with ⟨k, hk⟩; omega
      rw [ZMod.χ₄_nat_one_mod_four hp4, one_mul]
      exact jacobiSym.quadratic_reciprocity_one_mod_four hp4 hnodd
    · have hn3 : n % 4 = 3 := by rcases hN with ⟨k, hk⟩; omega
      rw [ZMod.χ₄_nat_three_mod_four hp4, jacobiSym.quadratic_reciprocity_three_mod_four hp4 hn3]
      ring

/-- Corollary Z1: for a partition `N = p + q` into odd numbers, `(N | q) = (N* | p)`. -/
theorem Z1 (N p q : ℕ) (hN : Even N) (hp : Odd p) (hq : 0 < q) (hsum : p + q = N) :
    jacobiSym (N : ℤ) q = jacobiSym (Nstar N) p := by
  have := lemma_Z N p hN hp (by omega)
  rwa [show N - p = q by omega] at this

/-- The Jacobi symbol `(a | b)`, `a` coprime to `b ≠ 0`, is `(-1)` to the number of prime factors
`q` of `b` (with multiplicity) with `(a | q) = -1`. -/
theorem jacobi_eq_neg_one_pow (a : ℤ) : ∀ b : ℕ, b ≠ 0 → a.gcd b = 1 →
    jacobiSym a b = (-1) ^ (b.primeFactorsList.filter (fun q => jacobiSym a q = -1)).length := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb hg
    rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | h2
    · simp
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
    set q := (m + 2).minFac with hq
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hdvd : q ∣ m + 2 := Nat.minFac_dvd _
    set c := (m + 2) / q with hc
    have hbc : m + 2 = q * c := (Nat.mul_div_cancel' hdvd).symm
    have hc0 : c ≠ 0 := by intro h; rw [h] at hbc; omega
    have hclt : c < m + 2 := by
      rw [hbc]; exact lt_mul_left (Nat.pos_of_ne_zero hc0) hqp.one_lt
    have hg' : Nat.Coprime a.natAbs (m + 2) := by
      have h := hg; rw [Int.gcd, Int.natAbs_natCast] at h; exact h
    have hgq : a.gcd q = 1 := by
      have := Nat.Coprime.coprime_dvd_right hdvd hg'; rw [Int.gcd, Int.natAbs_natCast]; exact this
    have hgc : a.gcd c = 1 := by
      have := Nat.Coprime.coprime_dvd_right (⟨q, by rw [hbc]; ring⟩ : c ∣ m + 2) hg'
      rw [Int.gcd, Int.natAbs_natCast]; exact this
    rw [Nat.primeFactorsList_add_two, ← hq, ← hc, hbc,
      jacobiSym.mul_right' a hqp.ne_zero hc0, ih c hclt hc0 hgc, List.filter_cons]
    rcases jacobiSym.eq_one_or_neg_one hgq with h | h
    · simp [h]
    · simp [h, pow_succ, mul_comm]

/-- Lemma Z, inert form: with `n = N - p` coprime to `N`, `(-1)` to the number of prime factors of `n`
inert in `ℚ(√N)` (those `q` with `(N | q) = -1`) equals `(N* | p)`. -/
theorem lemma_Z_inert (N p : ℕ) (hN : Even N) (hp : Odd p) (hlt : p < N) (hcop : Nat.Coprime N (N - p)) :
    (-1 : ℤ) ^ ((N - p).primeFactorsList.filter (fun q => jacobiSym (N : ℤ) q = -1)).length
      = jacobiSym (Nstar N) p := by
  rw [← lemma_Z N p hN hp hlt]
  exact (jacobi_eq_neg_one_pow (N : ℤ) (N - p) (by omega) (by simpa [Int.gcd_natCast_natCast] using hcop)).symm

end GoldbachObservations.V21LemmaZ
