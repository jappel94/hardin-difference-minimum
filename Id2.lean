import Base
namespace Hardin
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
theorem certificate (x : Int) (t : Nat) :
    four (fun a => four fun b => pathPoly x (fun z => levelPoly x t (z-b)) a b)
      = 60 * hardinRHS (t+1) x := by
  norm_num [four, pathPoly, levelPoly, hardinRHS, pow_succ]
  ring


end Hardin
