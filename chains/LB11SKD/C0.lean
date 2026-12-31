import LB11SKD.Base

namespace LB11SKD2

theorem R2_0 : ∀ m < 1024, Q2 (9 + 16 * (0 + m)) := by decide +kernel

theorem R2_1 : ∀ m < 1024, Q2 (9 + 16 * (1024 + m)) := by decide +kernel

theorem R2_2 : ∀ m < 1024, Q2 (9 + 16 * (2048 + m)) := by decide +kernel

theorem R2_3 : ∀ m < 1024, Q2 (9 + 16 * (3072 + m)) := by decide +kernel

theorem R2_4 : ∀ m < 1024, Q2 (9 + 16 * (4096 + m)) := by decide +kernel

theorem R2_5 : ∀ m < 1024, Q2 (9 + 16 * (5120 + m)) := by decide +kernel

theorem R2_6 : ∀ m < 1024, Q2 (9 + 16 * (6144 + m)) := by decide +kernel

theorem R2_7 : ∀ m < 1024, Q2 (9 + 16 * (7168 + m)) := by decide +kernel

end LB11SKD2
