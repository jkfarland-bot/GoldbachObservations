import GoldbachObservations.RXD

/-!
# Theorem RX-C: the junction structure behind the count of extremal order types

Lane T2 (v20 run), `RX_NOTE.md` s.3. With Lemma D (`RXD.lean`) every cross triple of an
extremal set `Y = A | B` has a forced shape:

* `junction_cup`: a triple `x < x'` in `A`, `q` in `B` is a cup or flat (`x' - x ≤ q - x'`), and it is
  flat only at the junction triple `(min A, max A, min B)`;
* `junction_cap`: a triple `p` in `A`, `q < q'` in `B` is a cap or flat (`q' - q ≤ q - p`), and it is
  flat only at the junction triple `(max A, min B, max B)`.

So the sign pattern of `Y` is fixed by the patterns of `A` and `B` and two junction bits; this is
the step `N(k,l) ≤ 4 N(k-1,l) N(k,l-1)` of RX-C. `count_recursion` is the arithmetic that turns
`N = 4 N N` with `N(3,l) = 2^(l-3)`, `N(k,3) = 2^(k-3)` into `N(k,l) = 2^(C(k+l-4,k-2) - 2)`.
-/

namespace GoldbachObservations.RX

open Finset

/-- Cross triples `(x, x', q)` with `x < x'` in `A`, `q ∈ B` are cups or flat; flat only at the
junction `(min A, max A, min B)`. -/
theorem junction_cup {a b : ℕ} {Y : Finset ℝ} (hY : Ext (a + 1) (b + 1) Y)
    {x x' q : ℝ} (hx : x ∈ Y \ cupEnds Y (a + 3)) (hx' : x' ∈ Y \ cupEnds Y (a + 3))
    (hq : q ∈ cupEnds Y (a + 3)) :
    x' - x ≤ q - x' ∧ (x' - x = q - x' →
      (∀ z ∈ Y \ cupEnds Y (a + 3), x ≤ z ∧ z ≤ x') ∧ ∀ z ∈ cupEnds Y (a + 3), q ≤ z) := by
  obtain ⟨-, hLDA⟩ := lemmaD a b Y hY
  refine ⟨hLDA x' hx' q hq x hx x' hx', fun heq => ⟨fun z hz => ⟨?_, ?_⟩, fun z hz => ?_⟩⟩
  · have := hLDA x' hx' q hq z hz x' hx'
    linarith
  · by_contra h
    have := hLDA z hz q hq x hx z hz
    linarith
  · have := hLDA x' hx' z hz x hx x' hx'
    linarith

/-- Cross triples `(p, q, q')` with `p ∈ A`, `q < q'` in `B` are caps or flat; flat only at the
junction `(max A, min B, max B)`. -/
theorem junction_cap {a b : ℕ} {Y : Finset ℝ} (hY : Ext (a + 1) (b + 1) Y)
    {p q q' : ℝ} (hp : p ∈ Y \ cupEnds Y (a + 3)) (hq : q ∈ cupEnds Y (a + 3))
    (hq' : q' ∈ cupEnds Y (a + 3)) :
    q' - q ≤ q - p ∧ (q' - q = q - p →
      (∀ z ∈ Y \ cupEnds Y (a + 3), z ≤ p) ∧ ∀ z ∈ cupEnds Y (a + 3), q ≤ z ∧ z ≤ q') := by
  obtain ⟨hLDB, -⟩ := lemmaD a b Y hY
  refine ⟨hLDB p hp q hq q hq q' hq', fun heq => ⟨fun z hz => ?_, fun z hz => ⟨?_, ?_⟩⟩⟩
  · have := hLDB z hz q hq q hq q' hq'
    linarith
  · by_contra h
    have := hLDB p hp z hz z hz q' hq'
    linarith
  · have := hLDB p hp q hq q hq z hz
    linarith

/-- `e(k,l) + 2` for `k = a + 3`, `l = b + 3`. -/
def ecount (a b : ℕ) : ℕ := Nat.choose (a + b + 2) (a + 1)

lemma ecount_zero_left (b : ℕ) : ecount 0 b = b + 2 := by
  simp [ecount]

lemma ecount_zero_right (a : ℕ) : ecount a 0 = a + 2 := by
  rw [ecount, show a + 0 + 2 = a + 2 by ring, show a + 1 = (a + 2) - 1 by omega,
    Nat.choose_symm (by omega)]
  simp

lemma ecount_step (a b : ℕ) : ecount (a + 1) (b + 1) = ecount a (b + 1) + ecount (a + 1) b := by
  rw [ecount, ecount, ecount, show a + 1 + (b + 1) + 2 = (a + b + 3) + 1 by ring,
    Nat.choose_succ_succ, show a + (b + 1) + 2 = a + b + 3 by ring,
    show a + 1 + b + 2 = a + b + 3 by ring, add_comm]

lemma two_le_ecount (a b : ℕ) : 2 ≤ ecount a b := by
  induction a generalizing b with
  | zero => rw [ecount_zero_left]; omega
  | succ a ih =>
    cases b with
    | zero => rw [ecount_zero_right]; omega
    | succ b => rw [ecount_step]; have := ih (b + 1); omega

/-- RX-C arithmetic: `M a b := 2 ^ (C(k+l-4, k-2) - 2)` satisfies the junction recursion
`M = 4 · M · M` and the boundary values `2^(l-3)`, `2^(k-3)` (with `k = a + 3`, `l = b + 3`). -/
theorem count_recursion (a b : ℕ) :
    2 ^ (ecount (a + 1) (b + 1) - 2) = 4 * 2 ^ (ecount a (b + 1) - 2) * 2 ^ (ecount (a + 1) b - 2) ∧
    2 ^ (ecount 0 b - 2) = 2 ^ b ∧ 2 ^ (ecount a 0 - 2) = 2 ^ a := by
  refine ⟨?_, by rw [ecount_zero_left]; simp, by rw [ecount_zero_right]; simp⟩
  have h1 := two_le_ecount a (b + 1)
  have h2 := two_le_ecount (a + 1) b
  rw [ecount_step, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
  congr 1
  omega

/-- Uniqueness: any function with the junction recursion and boundary values is `2^(e-2)`. -/
theorem count_unique (M : ℕ → ℕ → ℕ) (h0 : ∀ b, M 0 b = 2 ^ b) (h1 : ∀ a, M a 0 = 2 ^ a)
    (hs : ∀ a b, M (a + 1) (b + 1) = 4 * M a (b + 1) * M (a + 1) b) :
    ∀ a b, M a b = 2 ^ (ecount a b - 2) := by
  intro a
  induction a with
  | zero => intro b; rw [h0, (count_recursion 0 b).2.1]
  | succ a ih =>
    intro b
    induction b with
    | zero => rw [h1, (count_recursion (a + 1) 0).2.2]
    | succ b ihb => rw [hs, ih, ihb, (count_recursion a b).1]

end GoldbachObservations.RX
