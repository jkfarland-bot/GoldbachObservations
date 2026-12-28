import Mathlib

/-!
# v20 run (27 Dec 2026), lane T5: Theorem Q (a), the exact mod-3 class-race identity

`χ = χ₋₃` on integers (`χ(n) = 1, -1, 0` for `n ≡ 1, 2, 0 mod 3`), `ε(N) = 1, -1, 0` for
`N ≡ 2, 4, else (mod 6)`, `Δ(y) = Σ_{5 ≤ q ≤ y, q prime} χ(q)`. Summing `ε(p+q)` over ordered pairs
of odd primes with `p + q ≤ X`, plus the diagonal terms `ε(2p)`, `2p ≤ X` (this is `2D(X)`, where
`D(X) = Σ_{N ≤ X} ε(N) r(N)` and `r` counts unordered partitions), gives exactly
`Σ_{5 ≤ p ≤ X} Δ(X - p) + Δ(X/2) - 2 Δ(X - 3)`.
The mechanism: for primes `p, q ≥ 5`, `2 ε(p+q) = χ(p) + χ(q)`, and `ε(3 + q) = -χ(q)`.
-/

namespace GoldbachObservations.RaceQ

open Finset

def chi (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

def eps (N : ℕ) : ℤ := if N % 6 = 2 then 1 else if N % 6 = 4 then -1 else 0

/-- Odd primes `≤ X`. -/
def OP (X : ℕ) : Finset ℕ := (range (X + 1)).filter (fun p => p.Prime ∧ p ≠ 2)

/-- Primes in `[5, X]`. -/
def P5 (X : ℕ) : Finset ℕ := (range (X + 1)).filter (fun p => p.Prime ∧ 5 ≤ p)

def Δ (y : ℕ) : ℤ := ∑ q ∈ P5 y, chi q

/-- Ordered pairs: `Σ_{p, q odd prime, p + q ≤ X} ε(p + q)`. -/
def O (X : ℕ) : ℤ := ∑ p ∈ OP X, ∑ q ∈ OP X, if p + q ≤ X then eps (p + q) else 0

/-- Diagonal: `Σ_{p odd prime, 2p ≤ X} ε(2p)`. -/
def Diag (X : ℕ) : ℤ := ∑ p ∈ OP X, if 2 * p ≤ X then eps (2 * p) else 0

lemma mod_facts {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p % 2 = 1 ∧ p % 3 ≠ 0 := by
  constructor
  · by_contra h
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h' | h' <;> omega
  · intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega

/-- (Q0) the class parity: `2 ε(p + q) = χ(p) + χ(q)` for primes `p, q ≥ 5`. -/
lemma two_eps {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : q.Prime) (hq5 : 5 ≤ q) :
    2 * eps (p + q) = chi p + chi q := by
  obtain ⟨a1, a2⟩ := mod_facts hp hp5
  obtain ⟨b1, b2⟩ := mod_facts hq hq5
  unfold eps chi
  split_ifs <;> omega

lemma eps_three_add {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) : eps (3 + q) = -chi q := by
  obtain ⟨b1, b2⟩ := mod_facts hq hq5
  unfold eps chi
  split_ifs <;> omega

lemma eps_two_mul {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : eps (2 * p) = chi p := by
  obtain ⟨a1, a2⟩ := mod_facts hp hp5
  unfold eps chi
  split_ifs <;> omega

lemma OP_eq {X : ℕ} (hX : 3 ≤ X) : OP X = insert 3 (P5 X) := by
  ext p
  simp only [OP, P5, mem_filter, mem_range, mem_insert]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h : p = 3
    · exact Or.inl h
    · right
      refine ⟨h1, h2, ?_⟩
      have := h2.two_le
      rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with h' | h' | h' | h'
      · exact absurd h' h3
      · exact absurd h' h
      · subst h'; norm_num at h2
      · exact h'
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨by omega, Nat.prime_three, by norm_num⟩
    · exact ⟨h1, h2, by omega⟩

lemma three_notMem (X : ℕ) : 3 ∉ P5 X := by simp [P5]

/-- Restricting `P5 X` to `q ≤ X - p`. -/
lemma sum_P5_le (X p : ℕ) (f : ℕ → ℤ) :
    (∑ q ∈ P5 X, if p + q ≤ X then f q else 0) = ∑ q ∈ P5 (X - p), f q := by
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext q
  simp only [P5, mem_filter, mem_range]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, h2, h3⟩, by omega⟩

/-- The swap: `Σ_{p,q ∈ P5, p+q ≤ X} χ(p) = Σ_{p ∈ P5} Δ(X - p)`. -/
lemma swap_sum (X : ℕ) :
    (∑ p ∈ P5 X, ∑ q ∈ P5 X, if p + q ≤ X then chi p else 0) = ∑ p ∈ P5 X, Δ (X - p) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  unfold Δ
  rw [← sum_P5_le X q chi]
  apply sum_congr rfl
  intro p _
  rw [add_comm]

theorem theoremQa (X : ℕ) :
    O X + Diag X = (∑ p ∈ P5 X, Δ (X - p)) + Δ (X / 2) - 2 * Δ (X - 3) := by
  rcases lt_or_ge X 3 with hX | hX
  · interval_cases X <;> decide
  have h5 : ∀ p ∈ P5 X, p.Prime ∧ 5 ≤ p := fun p hp => by
    simp only [P5, mem_filter] at hp; exact hp.2
  -- the both-≥5 block, doubled
  have hT : 2 * (∑ p ∈ P5 X, ∑ q ∈ P5 X, if p + q ≤ X then eps (p + q) else 0) =
      2 * ∑ p ∈ P5 X, Δ (X - p) := by
    rw [mul_sum]
    have : ∀ p ∈ P5 X, 2 * (∑ q ∈ P5 X, if p + q ≤ X then eps (p + q) else 0) =
        (∑ q ∈ P5 X, if p + q ≤ X then chi p else 0) + Δ (X - p) := by
      intro p hp
      rw [mul_sum, Δ, ← sum_P5_le X p chi, ← sum_add_distrib]
      apply sum_congr rfl
      intro q hq
      split_ifs
      · exact two_eps (h5 p hp).1 (h5 p hp).2 (h5 q hq).1 (h5 q hq).2
      · simp
    rw [sum_congr rfl this, sum_add_distrib, swap_sum]
    ring
  have hT' : (∑ p ∈ P5 X, ∑ q ∈ P5 X, if p + q ≤ X then eps (p + q) else 0) =
      ∑ p ∈ P5 X, Δ (X - p) := by linarith
  -- the pairs with a 3
  have h3row : (∑ q ∈ P5 X, if 3 + q ≤ X then eps (3 + q) else 0) = -Δ (X - 3) := by
    rw [Δ, ← sum_P5_le X 3 chi, ← sum_neg_distrib]
    apply sum_congr rfl
    intro q hq
    split_ifs
    · exact eps_three_add (h5 q hq).1 (h5 q hq).2
    · simp
  have h3col : (∑ p ∈ P5 X, if p + 3 ≤ X then eps (p + 3) else 0) = -Δ (X - 3) := by
    rw [← h3row]
    apply sum_congr rfl
    intro p _
    rw [add_comm]
  have hdiag : (∑ p ∈ P5 X, if 2 * p ≤ X then eps (2 * p) else 0) = Δ (X / 2) := by
    rw [Δ]
    rw [← sum_filter]
    apply sum_congr
    · ext p
      simp only [P5, mem_filter, mem_range]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, h2, h3⟩, by omega⟩
    · intro p hp
      simp only [P5, mem_filter] at hp
      exact eps_two_mul hp.2.1 hp.2.2
  have e6 : eps 6 = 0 := by decide
  unfold O Diag
  rw [OP_eq hX, sum_insert (three_notMem X), sum_insert (three_notMem X), sum_insert (three_notMem X)]
  simp only [sum_insert (three_notMem X)]
  have hrows : (∑ p ∈ P5 X, ((if p + 3 ≤ X then eps (p + 3) else 0) +
      ∑ q ∈ P5 X, if p + q ≤ X then eps (p + q) else 0)) =
      -Δ (X - 3) + ∑ p ∈ P5 X, Δ (X - p) := by
    rw [sum_add_distrib, h3col, hT']
  rw [hrows, h3row, hdiag]
  simp only [show (3 + 3 : ℕ) = 6 by rfl, show 2 * 3 = 6 by rfl, e6, ite_self]
  ring

/-- `r(N)`: unordered partitions `N = p + q`, `p ≤ q` odd primes. -/
def r (N : ℕ) : ℕ := ((OP N ×ˢ OP N).filter (fun x => x.1 ≤ x.2 ∧ x.1 + x.2 = N)).card

/-- The class race `D(X) = Σ_{N ≤ X} ε(N) r(N)`. -/
def D (X : ℕ) : ℤ := ∑ N ∈ range (X + 1), eps N * r N

lemma r_eq {N X : ℕ} (h : N ≤ X) :
    r N = ((OP X ×ˢ OP X).filter (fun x => x.1 ≤ x.2 ∧ x.1 + x.2 = N)).card := by
  unfold r
  congr 1
  ext x
  simp only [mem_filter, mem_product, OP, mem_range]
  constructor
  · rintro ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, c, d⟩; exact ⟨⟨⟨by omega, a2⟩, ⟨by omega, b2⟩⟩, c, d⟩
  · rintro ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, c, d⟩; exact ⟨⟨⟨by omega, a2⟩, ⟨by omega, b2⟩⟩, c, d⟩

lemma D_eq (X : ℕ) :
    D X = ∑ x ∈ (OP X ×ˢ OP X).filter (fun x => x.1 ≤ x.2 ∧ x.1 + x.2 ≤ X), eps (x.1 + x.2) := by
  set s := (OP X ×ˢ OP X).filter (fun x => x.1 ≤ x.2 ∧ x.1 + x.2 ≤ X)
  rw [← sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2) (t := range (X + 1))
    (fun x hx => by simp only [s, mem_filter] at hx; simp only [mem_range]; omega)]
  unfold D
  apply sum_congr rfl
  intro N hN
  rw [mem_range] at hN
  rw [r_eq (by omega : N ≤ X)]
  have hset : (OP X ×ˢ OP X).filter (fun x => x.1 ≤ x.2 ∧ x.1 + x.2 = N) =
      s.filter (fun x => x.1 + x.2 = N) := by
    ext x
    simp only [s, mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
  rw [hset, sum_congr rfl (fun x hx => by
    simp only [mem_filter] at hx; rw [hx.2]), sum_const, nsmul_eq_mul, mul_comm]

/-- `2 D(X) = O(X) + Diag(X)`: unordered pairs counted twice are the ordered pairs plus the
diagonal. -/
lemma two_D (X : ℕ) : 2 * D X = O X + Diag X := by
  set F : ℕ → ℕ → ℤ := fun p q => if p + q ≤ X then eps (p + q) else 0 with hF
  have hO : O X = ∑ p ∈ OP X, ∑ q ∈ OP X, F p q := rfl
  have split : ∀ p q, F p q = (if p < q then F p q else 0) + (if q < p then F p q else 0) +
      (if p = q then F p q else 0) := by
    intro p q
    rcases lt_trichotomy p q with h | rfl | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp
    · simp [h, h.ne', not_lt.mpr h.le]
  have hsym : (∑ p ∈ OP X, ∑ q ∈ OP X, if q < p then F p q else 0) =
      ∑ p ∈ OP X, ∑ q ∈ OP X, if p < q then F p q else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _
    simp only [hF, add_comm q p]
  have hdiag : (∑ p ∈ OP X, ∑ q ∈ OP X, if p = q then F p q else 0) = Diag X := by
    unfold Diag
    apply sum_congr rfl; intro p hp
    rw [sum_ite_eq (OP X) p (fun q => F p q)]
    simp only [hp, ite_true, hF, two_mul]
  have hD : D X = ∑ p ∈ OP X, ∑ q ∈ OP X, ((if p < q then F p q else 0) +
      (if p = q then F p q else 0)) := by
    rw [D_eq, sum_filter, sum_product]
    apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _
    rcases lt_trichotomy p q with h | rfl | h
    · simp [hF, h, h.le, h.ne]
    · simp [hF]
    · simp [hF, h, not_le.mpr h, h.ne', not_lt.mpr h.le]
  rw [hO, sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => split p q))]
  simp only [sum_add_distrib] at hD ⊢
  rw [hsym, hdiag, hD, hdiag]
  ring

/-- **Theorem Q (a)**, in the run's form:
`2 D(X) = Σ_{5 ≤ p ≤ X} Δ(X - p) + Δ(X/2) - 2 Δ(X - 3)`. -/
theorem theoremQ_a (X : ℕ) :
    2 * D X = (∑ p ∈ P5 X, Δ (X - p)) + Δ (X / 2) - 2 * Δ (X - 3) := by
  rw [two_D, theoremQa]

/-- **Theorem Q (c)**, core: if `N ≡ 1 (mod 3)` and `N = p + s²` with `p, s` prime, then
`s = 3` or `p = 3` (every prime square `s² ≠ 9` is `1 mod 3`). -/
lemma prime_sq_split {N p s : ℕ} (hN : N % 3 = 1) (hp : p.Prime) (hs : s.Prime)
    (h : p + s ^ 2 = N) : s = 3 ∨ p = 3 := by
  by_contra hc
  push Not at hc
  have hs3 : s % 3 ≠ 0 := fun h0 => hc.1
    ((hs.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by norm_num)).symm
  have hsq : s ^ 2 % 3 = 1 := by
    rcases (by omega : s % 3 = 1 ∨ s % 3 = 2) with h1 | h1 <;>
      simp [pow_two, Nat.mul_mod, h1]
  have hp3 : p % 3 = 0 := by omega
  exact hc.2 ((hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hp3)).resolve_left
    (by norm_num)).symm

/-- `A(N) = #{(p, s) : p, s prime, p + s² = N}`. -/
def A (N : ℕ) : ℕ :=
  ((range (N + 1) ×ˢ range (N + 1)).filter (fun x => x.1.Prime ∧ x.2.Prime ∧ x.1 + x.2 ^ 2 = N)).card

/-- **Theorem Q (c)**: `A(N) ≤ 2` for `N ≡ 1 (mod 3)`. -/
theorem A_le_two {N : ℕ} (hN : N % 3 = 1) : A N ≤ 2 := by
  unfold A
  refine (card_le_card (t := {(N - 9, 3), (3, Nat.sqrt (N - 3))}) ?_).trans (card_le_two)
  intro x hx
  simp only [mem_filter] at hx
  obtain ⟨_, hp, hs, h⟩ := hx
  simp only [mem_insert, mem_singleton, Prod.ext_iff]
  rcases prime_sq_split hN hp hs h with h3 | h3
  · left; constructor <;> [skip; exact h3]
    rw [h3] at h; omega
  · right; refine ⟨h3, ?_⟩
    have : N - 3 = x.2 * x.2 := by rw [pow_two] at h; omega
    rw [this, Nat.sqrt_eq]

end GoldbachObservations.RaceQ
