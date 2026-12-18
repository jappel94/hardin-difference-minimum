import Fin2

-- The exact desired statement, with coefficients written independently
-- in Horner order, from highest to lowest degree.
namespace Hardin

theorem audited (n k : Nat) (hn : 0 < n) :
    let x : Int := k
    432 * arrays n k =
      (((((-4*x-54)*x-100)*x-78)*x+356)*x-48)*x +
      (2:Int)^n * ((((((36*x+432)*x+1692)*x+3708)*x+1944)*x-468)*x) +
      (3:Int)^n * ((((((-60*x-798)*x-3840)*x-10302)*x-11328)*x-4128)*x) +
      (4:Int)^n * ((((((31*x+450)*x+2458)*x+7440)*x+10759)*x+7086)*x+1728) := by
  dsimp only
  rw [hardin n k hn]
  unfold hardinRHS
  ring

#print axioms Hardin.transfer
#print axioms Hardin.hardin
#print axioms Hardin.audited
end Hardin
