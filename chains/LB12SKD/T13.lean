import LB12SKD.Base
namespace LB12SKD
set_option maxHeartbeats 0 in
theorem L13_0 : ∀ m < 128, 0 ≤ m → T3 13 4 (1 + 2 * m) ∧ C7 13 (1 + 2 * m) := by decide +kernel
end LB12SKD
