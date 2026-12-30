import LB12SKD.Base

/-! LB-12. Not for circulation: J.S. decides. SK-D Theorem 3 (j <= 3) and C7 at level 11 (x_1..x_10), all 1024 vectors. -/

namespace LB12SKD

set_option maxHeartbeats 0 in
theorem L11_0 : ∀ m < 128, 0 ≤ m → T3 11 4 (1 + 2 * m) ∧ C7 11 (1 + 2 * m) := by decide +kernel
set_option maxHeartbeats 0 in
theorem L11_128 : ∀ m < 256, 128 ≤ m → T3 11 4 (1 + 2 * m) ∧ C7 11 (1 + 2 * m) := by decide +kernel
set_option maxHeartbeats 0 in
theorem L11_256 : ∀ m < 384, 256 ≤ m → T3 11 4 (1 + 2 * m) ∧ C7 11 (1 + 2 * m) := by decide +kernel
set_option maxHeartbeats 0 in
theorem L11_384 : ∀ m < 512, 384 ≤ m → T3 11 4 (1 + 2 * m) ∧ C7 11 (1 + 2 * m) := by decide +kernel
set_option maxHeartbeats 0 in
theorem L11_512 : ∀ m < 640, 512 ≤ m → T3 11 4 (1 + 2 * m) ∧ C7 11 (1 + 2 * m) := by decide +kernel
set_option maxHeartbeats 0 in
theorem L11_640 : ∀ m < 768, 640 ≤ m → T3 11 4 (1 + 2 * m) ∧ C7 11 (1 + 2 * m) := by decide +kernel
set_option maxHeartbeats 0 in
theorem L11_768 : ∀ m < 896, 768 ≤ m → T3 11 4 (1 + 2 * m) ∧ C7 11 (1 + 2 * m) := by decide +kernel
set_option maxHeartbeats 0 in
theorem L11_896 : ∀ m < 1024, 896 ≤ m → T3 11 4 (1 + 2 * m) ∧ C7 11 (1 + 2 * m) := by decide +kernel

/-- Theorem 3 (j = 0, 1, 2, 3) and Corollary C7 hold for every vector at level 11. -/
theorem level11 : ∀ m < 1024, T3 11 4 (1 + 2 * m) ∧ C7 11 (1 + 2 * m) := by
  intro m hm
  by_cases h0 : m < 128
  · exact L11_0 m h0 (by omega)
  by_cases h128 : m < 256
  · exact L11_128 m h128 (by omega)
  by_cases h256 : m < 384
  · exact L11_256 m h256 (by omega)
  by_cases h384 : m < 512
  · exact L11_384 m h384 (by omega)
  by_cases h512 : m < 640
  · exact L11_512 m h512 (by omega)
  by_cases h640 : m < 768
  · exact L11_640 m h640 (by omega)
  by_cases h768 : m < 896
  · exact L11_768 m h768 (by omega)
  exact L11_896 m hm (by omega)
end LB12SKD

#print axioms LB12SKD.level11
