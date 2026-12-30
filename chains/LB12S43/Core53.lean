import LB12S43.Core

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. Coordinates for E1-19 THEOREM R_53#. -/

namespace LB12

def R53 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
theorem R53pos : ∀ r ∈ R53, 0 < r := by decide
theorem R53prime : ∀ r ∈ R53, r.Prime := by simp only [R53, List.forall_mem_cons]; norm_num
theorem R53prod : 2 * R53.prod = 32589158477190044730 := by decide

end LB12
