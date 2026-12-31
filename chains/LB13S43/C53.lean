import LB13S43.Core
import LB12S43.Core53

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. Residue-cached checker chkH for E1-19 R_53# (coordinates R53). -/

namespace LB13
open LB12

theorem chkH_univ53 (SC : List (ℕ × ℕ)) (S : List ℕ) (hS : SC.map Prod.fst = S) (hg : Good R53 SC)
    (ps : List (ℕ × ℕ)) (c : Cert2) (h : chkH R53 16 c (filtC SC ps) (rsOf R53 ps) = true) :
    Univ (filt S ps) (rsOf R53 ps) := by
  have := chkH_sound R53 R53pos 16 c _ _ (filtC_good R53 SC hg ps) h (rsOf_sub R53 ps)
  rwa [filtC_map, hS] at this

end LB13
