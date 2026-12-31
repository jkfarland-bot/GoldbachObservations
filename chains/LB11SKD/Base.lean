import Mathlib

/-! LB-11, v22 run15h_1229. Not for circulation: J.S. decides.
SK-D2 requests R1-R3 (lean/REQUESTS.md, skunk/SK-D/NOTES2.md s.11, s.13), and E4-3 C1 (b) THEOREM COV-199 (lanes/E4/E4-3/LAB.md).
Bit vectors are natural numbers: bit k of x is x_k (x_0 = 1 stands for the element 3 of A, as in SK-D1). G is the parity transform
  (G x)_k = xor over a <= a', a + a' = k of (x_a && x_a')  =  x_k + sum_{1 <= a < a', a + a' = k} x_a x_a' + [k even] x_(k/2)  (mod 2)
(the a = 0 term is x_0 x_k = x_k), truncated to positions k < n. Every intermediate vector is a Nat literal. -/

namespace LB11SKD2

def bit (x i : ℕ) : Bool := decide (x / 2 ^ i % 2 = 1)

def phi (x k : ℕ) : Bool :=
  (List.range (k + 1)).foldr (fun a acc => if 2 * a ≤ k then xor acc (bit x a && bit x (k - a)) else acc) false

/-- G truncated to positions 0..n-1. -/
def G (n x : ℕ) : ℕ := (List.range n).foldr (fun k acc => acc + if phi x k then 2 ^ k else 0) 0

theorem G_succ (n x : ℕ) : G (n + 1) x = G n x + (if phi x n then 2 ^ n else 0) := by
  unfold G
  rw [List.range_succ, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil, zero_add]
  generalize (if phi x n = true then 2 ^ n else 0) = c
  induction (List.range n) generalizing c with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons]; rw [ih]; omega

theorem G_lt (n x : ℕ) : G n x < 2 ^ n := by
  induction n with
  | zero => simp [G]
  | succ n ih => rw [G_succ, pow_succ]; split <;> omega

/-- G's bits are the defining xor (positions below n): G is the parity transform, literally. -/
theorem bit_G (x : ℕ) : ∀ n k, k < n → bit (G n x) k = phi x k := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [G_succ]
    have hl := G_lt n x
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [← ih k hk]
      have h2 : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add]; congr 1; omega
      have he : 2 ^ (n - k) % 2 = 0 := by
        obtain ⟨j, hj⟩ : ∃ j, n - k = j + 1 := ⟨n - k - 1, by omega⟩
        rw [hj, pow_succ]; simp
      have key : (G n x + (if phi x n then 2 ^ n else 0)) / 2 ^ k % 2 = G n x / 2 ^ k % 2 := by
        split
        · rw [h2, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod, he]; simp
        · simp
      unfold bit; rw [key]
    · unfold bit
      have hd : G k x / 2 ^ k = 0 := Nat.div_eq_of_lt hl
      split <;> rename_i h
      · rw [h, Nat.add_div_right _ (by positivity), hd]; simp
      · simp [hd, h]

/-- iterate. -/
def G4 (n x : ℕ) : ℕ := G n (G n (G n (G n x)))

/-- (R1), n = 12 (positions 1..12; position 0 is the element 3): all 1024 vectors with x_1 = 0, x_2 = 1,
i.e. x = 5 + 8 m, m < 1024.  (G^4 x)_k = x_k for k <= 10; (G^4 x)_11 = x_11 + x_3; if x_3 = 0 then (G^4 x)_12 = x_12 + 1. -/
theorem R1 : ∀ m < 1024, (∀ k < 11, bit (G4 13 (5 + 8 * m)) k = bit (5 + 8 * m) k) ∧
    bit (G4 13 (5 + 8 * m)) 11 = xor (bit (5 + 8 * m) 11) (bit (5 + 8 * m) 3) ∧
    (bit (5 + 8 * m) 3 = false → bit (G4 13 (5 + 8 * m)) 12 = !bit (5 + 8 * m) 12) := by
  decide +kernel


/-- (R2) statement for one vector x (positions 0..18; x_1 = x_2 = 0, x_3 = 1). -/
abbrev Q2 (x : ℕ) : Prop := (∀ k < 16, bit (G4 19 x) k = bit x k) ∧
    bit (G4 19 x) 16 = xor (bit x 16) (bit x 4) ∧
    (bit x 4 = false → bit (G4 19 x) 17 = xor (bit x 17) (bit x 5)) ∧
    (bit x 4 = false → bit x 5 = false → bit (G4 19 x) 18 = !bit x 18)


/-- (R3) witness W: x_k = 1 iff k = 0, k = 1, k = 1 + 3 2^i or k = 2 + 3 (2^i - 1) (k <= 200; i <= 7 suffices).
For every k = 0 mod 3, 6 <= k <= 200: #{(i, i') : i <= i', i + i' = k, x_i = x_i' = 1} is even. -/
def W (k : ℕ) : Bool := k == 0 || k == 1 || (List.range 8).any (fun i => k == 1 + 3 * 2 ^ i || k + 3 == 2 + 3 * 2 ^ i)

def rW (k : ℕ) : ℕ := ((List.range (k + 1)).filter (fun i => 2 * i ≤ k && W i && W (k - i))).length

theorem R3 : ∀ k < 201, k % 3 = 0 → 6 ≤ k → rW k % 2 = 0 := by decide +kernel

/-- the one exception at N = 12 (k = 3): r'_W(12) is odd. -/
theorem R3_k3 : rW 3 % 2 = 1 := by decide

theorem W_list : (List.range 201).filter W = [0, 1, 2, 4, 5, 7, 11, 13, 23, 25, 47, 49, 95, 97, 191, 193] := by decide +kernel

end LB11SKD2

namespace LB11COV

def P31 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

/-- the certificate: for each odd prime p <= 211, some l in P31 divides X0 - p. -/
theorem cov_data : ∀ p < 212, p.Prime → p ≠ 2 → ∃ l ∈ P31, (103175475632 - p) % l = 0 := by decide +kernel

theorem X0_res : 103175475632 % 3 = 2 ∧ 103175475632 % 5 = 2 ∧ 103175475632 % 7 = 5 ∧ 103175475632 % 11 = 9 ∧
    103175475632 % 13 = 8 ∧ 103175475632 % 17 = 7 ∧ 103175475632 % 19 = 3 ∧ 103175475632 % 23 = 20 ∧
    103175475632 % 29 = 23 ∧ 103175475632 % 31 = 13 ∧ 103175475632 < 200560490130 ∧
    (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 = 200560490130) := by decide

/-- E4-3 C1 (b) THEOREM COV-199: every even X = 103175475632 (mod 31#), X > 242, has X - p composite (divisible by a prime <= 31)
for every odd prime p <= 211. -/
theorem COV199 (X : ℕ) (hX : X % 200560490130 = 103175475632) (_h242 : 242 < X) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp211 : p ≤ 211) : ¬ (X - p).Prime := by
  obtain ⟨l, hl, hmod⟩ := cov_data p (by omega) hp hp2
  have hdl : l ∣ 200560490130 := by
    simp only [P31, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hl31 : 2 ≤ l ∧ l ≤ 31 := by
    simp only [P31, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hX' : X = 200560490130 * (X / 200560490130) + 103175475632 := by have := Nat.div_add_mod X 200560490130; omega
  have hdiv : l ∣ X - p := by
    have e : X - p = 200560490130 * (X / 200560490130) + (103175475632 - p) := by omega
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hdl _) (Nat.dvd_of_mod_eq_zero hmod)
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd l hdiv with h | h <;> omega

/-- the companion class for p <= 199 (X0' = 35076316328). -/
theorem cov_data' : ∀ p < 200, p.Prime → p ≠ 2 → ∃ l ∈ P31, (35076316328 - p) % l = 0 := by decide +kernel

end LB11COV

#print axioms LB11SKD2.bit_G
#print axioms LB11SKD2.R1
#print axioms LB11SKD2.R3
#print axioms LB11SKD2.R3_k3
#print axioms LB11SKD2.W_list
#print axioms LB11COV.COV199
#print axioms LB11COV.cov_data'
