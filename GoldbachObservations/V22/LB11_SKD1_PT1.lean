import Mathlib

namespace V22_LB11_SKD1_PT1


/-! LB-11, v22 run15h_1229. Not for circulation: J.S. decides.
SK-D (skunk/SK-D/NOTES.md s.1 PT-1, s.5 Theorem 2 base j = 2), tied to the literal r'_A definition.
A = {3 + 2i : x_i = true} (odd numbers >= 3), r'_A(N) = #{(a, a') in A^2 : a <= a', a + a' = N}.
G, rd, mulT copied verbatim from lean/LB-10/SKD1_E43.lean (LB-10 proved A_2 = R1, B_2 = R3 there for this G). -/

namespace LB11SKD

def rd {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then x ⟨i, h⟩ else false
def G {n : ℕ} (x : Fin n → Bool) : Fin n → Bool := fun k =>
  (List.range (k.val + 1)).foldr (fun a acc => if 2 * a ≤ k.val then xor acc (rd x a && rd x (k.val - a)) else acc) false
def mulT {n : ℕ} (u v : Fin n → Bool) : Fin n → Bool := fun k =>
  (List.range (k.val + 1)).foldr (fun a acc => xor acc (rd u a && rd v (k.val - a))) false

/-- the set A as a list of odd numbers. -/
def Aset {n : ℕ} (x : Fin n → Bool) : List ℕ := ((List.range n).filter (fun i => rd x i)).map (fun i => 3 + 2 * i)
/-- r'_A(N), literally: unordered pairs a <= a' of elements of A with a + a' = N. -/
def rA {n : ℕ} (x : Fin n → Bool) (N : ℕ) : ℕ :=
  ((Aset x).flatMap (fun a => (Aset x).map (fun b => (a, b)))).countP (fun ab => ab.1 ≤ ab.2 && ab.1 + ab.2 == N)
/-- coefficient of t^k in F^2 over Z (ordered pairs). -/
def sqC {n : ℕ} (x : Fin n → Bool) (k : ℕ) : ℕ :=
  ((List.range (k + 1)).filter (fun i => rd x i && rd x (k - i))).length
/-- coefficient of t^k in F(t^2). -/
def dgC {n : ℕ} (x : Fin n → Bool) (k : ℕ) : ℕ := if k % 2 = 0 && rd x (k / 2) then 1 else 0

/-- PT-1 over Z, level 9 (all 512 x): sum_k r'_A(6 + 2k) t^k = (F^2 + F(t^2)) / 2 coefficientwise, k <= 8. -/
theorem PT1_Z9 : ∀ x : Fin 9 → Bool, ∀ k : Fin 9, 2 * rA x (6 + 2 * k.val) = sqC x k.val + dgC x k.val := by
  decide +kernel

/-- PT-1 mod 2, level 9: r'_A(6 + 2k) mod 2 = G(F)_k (so LB-10's Boolean G is the parity transform of NOTES s.1). -/
theorem PT1_mod2_9 : ∀ x : Fin 9 → Bool, ∀ k : Fin 9, rA x (6 + 2 * k.val) % 2 = (G x k).toNat := by
  decide +kernel

/-- Theorem 2 base j = 2, A_2 (64 cases, x : Fin 7, x 0 = true): G^4 F = F + x_1 t^6 mod t^7. -/
theorem A2 : ∀ x : Fin 7 → Bool, x 0 = true → ∀ k : Fin 7,
    (G^[4] x) k = xor (x k) (decide (k.val = 6) && x 1) := by decide +kernel

/-- Theorem 2 base j = 2, B_2 (16 cases): Pi_4 = F G(F) G^2(F) G^3(F) = 1 + x_1 t^4 mod t^5. -/
theorem B2 : ∀ x : Fin 5 → Bool, x 0 = true →
    mulT (mulT (mulT x (G x)) (G^[2] x)) (G^[3] x) = (fun k : Fin 5 => decide (k.val = 0) || (decide (k.val = 4) && x 1)) := by
  decide +kernel

/-- A_2 is sharp in the sense of NOTES s.5: the deviation at t^6 is x_1 (G^4 is not the identity at level 7 when x_1 = 1). -/
theorem A2_sharp : ∀ x : Fin 7 → Bool, x 0 = true → x 1 = true → G^[4] x ≠ x := by decide +kernel

end LB11SKD



end V22_LB11_SKD1_PT1
