import Mathlib

/-!
# v21 run (28 Dec 2026), skunk K1: K1-A (forced monochromatic columns in a window)

Partitions `N = p + q` with `p ≠ q` odd primes; a window is the set of `N ∈ [a, b]`. Every two-colouring
of the primes makes some column of the window monochromatic (through a partition with `p ≠ q`) iff the
window contains `p + q` and `q + s` for three consecutive odd primes `p < q < s` (which then form a
triangle). With diagonals `2p = p + p` counted the criterion would change (`W = {6}`); only the
`p ≠ q` version is stated. (Blind check: BP1.)
Proof of `⇒`: if no such triple exists, take the largest odd prime `u` that is `3` or has
`u' + u < a` for its predecessor `u'`, and colour by `p ≤ u`. With `w, z` the next two primes,
`u + w ≥ a` by maximality, so `w + z > b`; pairs below `u` sum to `< a`, pairs above to `> b`.
-/

namespace GoldbachObservations.V21K1A

open Finset

/-- An odd prime. -/
def oddPrime (p : ℕ) : Prop := p.Prime ∧ p ≠ 2

/-- `p < q` consecutive primes. -/
def consec (p q : ℕ) : Prop := p.Prime ∧ q.Prime ∧ p < q ∧ ∀ x, p < x → x < q → ¬ x.Prime

/-- The next prime after `n`. -/
noncomputable def nextPrime (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (n + 1))

lemma nextPrime_spec (n : ℕ) : n < nextPrime n ∧ (nextPrime n).Prime := by
  have := Nat.find_spec (Nat.exists_infinite_primes (n + 1))
  exact ⟨by unfold nextPrime; omega, this.2⟩

lemma nextPrime_le {n p : ℕ} (h : n < p) (hp : p.Prime) : nextPrime n ≤ p :=
  Nat.find_min' _ ⟨h, hp⟩

lemma consec_next {n : ℕ} (hn : n.Prime) : consec n (nextPrime n) := by
  refine ⟨hn, (nextPrime_spec n).2, (nextPrime_spec n).1, fun x h1 h2 hx => ?_⟩
  have := nextPrime_le h1 hx; omega

theorem K1A (a b : ℕ) :
    (∀ c : ℕ → Bool, ∃ p q, oddPrime p ∧ oddPrime q ∧ p ≠ q ∧ a ≤ p + q ∧ p + q ≤ b ∧ c p = c q)
      ↔ ∃ p q s, oddPrime p ∧ consec p q ∧ consec q s ∧ a ≤ p + q ∧ q + s ≤ b := by
  constructor
  · intro hall
    by_contra hno
    push Not at hno
    classical
    -- the threshold u
    set U := (range (a + 4)).filter
      (fun u => u.Prime ∧ 3 ≤ u ∧ (u = 3 ∨ ∃ v, consec v u ∧ v + u < a)) with hU
    have h3U : 3 ∈ U := by
      simp only [hU, mem_filter, mem_range]; exact ⟨by omega, Nat.prime_three, le_rfl, by simp⟩
    set u := U.max' ⟨3, h3U⟩ with hu
    have huU : u ∈ U := max'_mem _ _
    simp only [hU, mem_filter, mem_range] at huU
    obtain ⟨_, hup, hu3, hucase⟩ := huU
    set w := nextPrime u
    set z := nextPrime w
    obtain ⟨huw, hwp⟩ := nextPrime_spec u
    obtain ⟨hwz, hzp⟩ := nextPrime_spec w
    -- u + w ≥ a by maximality
    have huwa : a ≤ u + w := by
      by_contra hlt
      push Not at hlt
      have hwU : w ∈ U := by
        simp only [hU, mem_filter, mem_range]
        exact ⟨by omega, hwp, by omega, Or.inr ⟨u, consec_next hup, hlt⟩⟩
      have := le_max' U w hwU
      rw [← hu] at this; omega
    have hwzb : b < w + z := by
      by_contra hle
      push Not at hle
      exact hno u w z ⟨hup, by omega⟩ (consec_next hup) (consec_next hwp) huwa |>.not_ge hle
    -- the colouring c p = (p ≤ u) has no mono pair in the window
    obtain ⟨p, q, ⟨hp, hp2⟩, ⟨hq, hq2⟩, hpq, ha, hb, hc⟩ := hall (fun p => decide (p ≤ u))
    have key : ∀ p q, p.Prime → q.Prime → p ≠ 2 → p < q → a ≤ p + q → p + q ≤ b →
        decide (p ≤ u) = decide (q ≤ u) → False := by
      intro p q hp hq hp2 hlt ha hb hc
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      by_cases hqu : q ≤ u
      · -- both ≤ u
        rcases hucase with h | ⟨v, ⟨_, _, hvu, hgap⟩, hva⟩
        · omega
        · have hpv : p ≤ v := by
            by_contra h; exact hgap p (by omega) (by omega) hp
          omega
      · -- both > u
        have hpu : ¬ p ≤ u := by
          intro h; simp [h, hqu] at hc
        have hwp' : w ≤ p := nextPrime_le (by omega) hp
        have hzq : z ≤ q := nextPrime_le (by omega) hq
        omega
    rcases lt_or_gt_of_ne hpq with h | h
    · exact key p q hp hq hp2 h ha hb hc
    · exact key q p hq hp hq2 h (by omega) (by omega) hc.symm
  · rintro ⟨p, q, s, ⟨hp, hp2⟩, ⟨_, hq, hpq, _⟩, ⟨_, hs, hqs, _⟩, ha, hb⟩ c
    have hpt := hp.two_le
    have hq2 : q ≠ 2 := by omega
    have hs2 : s ≠ 2 := by omega
    -- pigeonhole on three colours
    by_cases h1 : c p = c q
    · exact ⟨p, q, ⟨hp, hp2⟩, ⟨hq, hq2⟩, by omega, ha, by omega, h1⟩
    by_cases h2 : c q = c s
    · exact ⟨q, s, ⟨hq, hq2⟩, ⟨hs, hs2⟩, by omega, by omega, hb, h2⟩
    have h3 : c p = c s := by
      revert h1 h2; cases c p <;> cases c q <;> cases c s <;> simp
    exact ⟨p, s, ⟨hp, hp2⟩, ⟨hs, hs2⟩, by omega, by omega, by omega, h3⟩

end GoldbachObservations.V21K1A
