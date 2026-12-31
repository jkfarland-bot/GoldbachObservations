import LB11SKD.C0
import LB11SKD.C1
import LB11SKD.C2
import LB11SKD.C3

namespace LB11SKD2

/-- (R2), n = 18: all 32768 vectors with x_1 = x_2 = 0, x_3 = 1, i.e. x = 9 + 16 m, m < 32768. -/
theorem R2 : ∀ m < 32768, Q2 (9 + 16 * m) := by
  intro m hm
  have e : m = 1024 * (m / 1024) + m % 1024 := (Nat.div_add_mod m 1024).symm
  have hr : m % 1024 < 1024 := Nat.mod_lt _ (by norm_num)
  have hq : m / 1024 < 32 := by omega
  generalize m / 1024 = q at e hq
  generalize m % 1024 = r at e hr
  subst e
  interval_cases q
  · have := R2_0 r hr; rwa [show 0 + r = 1024 * 0 + r by omega] at this
  · have := R2_1 r hr; rwa [show 1024 + r = 1024 * 1 + r by omega] at this
  · have := R2_2 r hr; rwa [show 2048 + r = 1024 * 2 + r by omega] at this
  · have := R2_3 r hr; rwa [show 3072 + r = 1024 * 3 + r by omega] at this
  · have := R2_4 r hr; rwa [show 4096 + r = 1024 * 4 + r by omega] at this
  · have := R2_5 r hr; rwa [show 5120 + r = 1024 * 5 + r by omega] at this
  · have := R2_6 r hr; rwa [show 6144 + r = 1024 * 6 + r by omega] at this
  · have := R2_7 r hr; rwa [show 7168 + r = 1024 * 7 + r by omega] at this
  · have := R2_8 r hr; rwa [show 8192 + r = 1024 * 8 + r by omega] at this
  · have := R2_9 r hr; rwa [show 9216 + r = 1024 * 9 + r by omega] at this
  · have := R2_10 r hr; rwa [show 10240 + r = 1024 * 10 + r by omega] at this
  · have := R2_11 r hr; rwa [show 11264 + r = 1024 * 11 + r by omega] at this
  · have := R2_12 r hr; rwa [show 12288 + r = 1024 * 12 + r by omega] at this
  · have := R2_13 r hr; rwa [show 13312 + r = 1024 * 13 + r by omega] at this
  · have := R2_14 r hr; rwa [show 14336 + r = 1024 * 14 + r by omega] at this
  · have := R2_15 r hr; rwa [show 15360 + r = 1024 * 15 + r by omega] at this
  · have := R2_16 r hr; rwa [show 16384 + r = 1024 * 16 + r by omega] at this
  · have := R2_17 r hr; rwa [show 17408 + r = 1024 * 17 + r by omega] at this
  · have := R2_18 r hr; rwa [show 18432 + r = 1024 * 18 + r by omega] at this
  · have := R2_19 r hr; rwa [show 19456 + r = 1024 * 19 + r by omega] at this
  · have := R2_20 r hr; rwa [show 20480 + r = 1024 * 20 + r by omega] at this
  · have := R2_21 r hr; rwa [show 21504 + r = 1024 * 21 + r by omega] at this
  · have := R2_22 r hr; rwa [show 22528 + r = 1024 * 22 + r by omega] at this
  · have := R2_23 r hr; rwa [show 23552 + r = 1024 * 23 + r by omega] at this
  · have := R2_24 r hr; rwa [show 24576 + r = 1024 * 24 + r by omega] at this
  · have := R2_25 r hr; rwa [show 25600 + r = 1024 * 25 + r by omega] at this
  · have := R2_26 r hr; rwa [show 26624 + r = 1024 * 26 + r by omega] at this
  · have := R2_27 r hr; rwa [show 27648 + r = 1024 * 27 + r by omega] at this
  · have := R2_28 r hr; rwa [show 28672 + r = 1024 * 28 + r by omega] at this
  · have := R2_29 r hr; rwa [show 29696 + r = 1024 * 29 + r by omega] at this
  · have := R2_30 r hr; rwa [show 30720 + r = 1024 * 30 + r by omega] at this
  · have := R2_31 r hr; rwa [show 31744 + r = 1024 * 31 + r by omega] at this

end LB11SKD2

#print axioms LB11SKD2.R2
