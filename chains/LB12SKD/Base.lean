import Mathlib

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides.
SK-D Theorem 3 (exact valuation law, skunk/SK-D/NOTES2.md s.11; BP15 confirmed Theorems 1, 2, period law, fixed points) and
Corollary C7 (period of every point, NOTES2 s.12), exhaustively at a small level.
Bit vectors are Nats; bit 0 is x_0 = 1 (the element 3 of A); bit, phi, G copied verbatim from LB-11 (LB11SKD2, where bit_G proves
that G is the parity transform: bit (G n x) k = xor over a <= a', a + a' = k of x_a x_a'). Level L means positions 0..L-1, i.e. x_1..x_(L-1). -/

namespace LB12SKD

def bit (x i : ℕ) : Bool := decide (x / 2 ^ i % 2 = 1)

def phi (x k : ℕ) : Bool :=
  (List.range (k + 1)).foldr (fun a acc => if 2 * a ≤ k then xor acc (bit x a && bit x (k - a)) else acc) false

/-- G truncated to positions 0..n-1. -/
def G (n x : ℕ) : ℕ := (List.range n).foldr (fun k acc => acc + if phi x k then 2 ^ k else 0) 0
/-- m-fold iterate of G at level L. -/
def Gi (L : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | m + 1, x => Gi L m (G L x)

/-- v = val f: least a in [1, L) with x_a = 1 (L if none, i.e. f = 0 at this level). -/
def vv (L x : ℕ) : ℕ := ((List.range L).filter (fun a => 0 < a && bit x a)).headD L

/-- s = least s >= 1 with v + s < L and x_(v+s) = 1; if there is none, s := v (then rho = v, as in C7's reading). -/
def ss (L x : ℕ) : ℕ := ((List.range L).filter (fun s => 0 < s && vv L x + s < L && bit x (vv L x + s))).headD (vv L x)

def rho (L x : ℕ) : ℕ := min (ss L x) (vv L x)

/-- Theorem 3's exponent: val h_(2^j) = 2v, 3v, (2^j + 1) v + rho (j >= 2). -/
def ex (L x j : ℕ) : ℕ := if j = 0 then 2 * vv L x else if j = 1 then 3 * vv L x else (2 ^ j + 1) * vv L x + rho L x

/-- Theorem 3 at level L for j < J: G^(2^j)(x) agrees with x below the exponent and differs at it (when it is < L). -/
abbrev T3 (L J x : ℕ) : Prop := ∀ j < J, (∀ k < min (ex L x j) L, bit (Gi L (2 ^ j) x) k = bit x k) ∧
    (ex L x j < L → bit (Gi L (2 ^ j) x) (ex L x j) ≠ bit x (ex L x j))

/-- C7: the period at level L (n = L - 1 coordinates). -/
def per (L x : ℕ) : ℕ :=
  if L - 1 < 2 * vv L x then 1 else if L - 1 < 3 * vv L x then 2 else if L - 1 < 5 * vv L x + rho L x then 4
  else if L - 1 < 9 * vv L x + rho L x then 8 else if L - 1 < 17 * vv L x + rho L x then 16 else 32

abbrev C7 (L x : ℕ) : Prop := Gi L (per L x) x = x ∧ (1 < per L x → Gi L (per L x / 2) x ≠ x)

end LB12SKD
