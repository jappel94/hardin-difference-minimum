import Arrays
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Hardin
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
def pathPoly (x : Int) (g : Nat → Int) (a b : Nat) : Int :=
  if a = 0 ∧ b = 0 then (720) * g 0 + (1440 * x) * g 1 + (1440 * x^2 + 720 * x) * g 2 + (960 * x^3 + 1440 * x^2 + 480 * x) * g 3 else
  if a = 0 ∧ b = 1 then (720) * g 1 + (1440 * x) * g 2 + (1440 * x^2 + 720 * x) * g 3 else
  if a = 0 ∧ b = 2 then (720) * g 2 + (1440 * x) * g 3 else
  if a = 0 ∧ b = 3 then (720) * g 3 else
  if a = 1 ∧ b = 0 then (720 * x + 720) * g 0 + (1080 * x^2 + 1080 * x) * g 1 + (840 * x^3 + 1440 * x^2 + 600 * x) * g 2 + (420 * x^4 + 1200 * x^3 + 1020 * x^2 + 240 * x) * g 3 else
  if a = 1 ∧ b = 1 then (720) * g 1 + (1440 * x) * g 2 + (1440 * x^2 + 720 * x) * g 3 else
  if a = 1 ∧ b = 2 then (720) * g 2 + (1440 * x) * g 3 else
  if a = 1 ∧ b = 3 then (720) * g 3 else
  if a = 2 ∧ b = 0 then (360 * x^2 + 1080 * x + 720) * g 0 + (480 * x^3 + 1440 * x^2 + 960 * x) * g 1 + (300 * x^4 + 1080 * x^3 + 1140 * x^2 + 360 * x) * g 2 + (120 * x^5 + 600 * x^4 + 1080 * x^3 + 840 * x^2 + 240 * x) * g 3 else
  if a = 2 ∧ b = 1 then (720 * x + 720) * g 1 + (1080 * x^2 + 1080 * x) * g 2 + (720 * x^3 + 1080 * x^2 + 360 * x) * g 3 else
  if a = 2 ∧ b = 2 then (720) * g 2 + (1440 * x) * g 3 else
  if a = 2 ∧ b = 3 then (720) * g 3 else
  if a = 3 ∧ b = 0 then (120 * x^3 + 720 * x^2 + 1320 * x + 720) * g 0 + (120 * x^4 + 720 * x^3 + 1320 * x^2 + 720 * x) * g 1 + (60 * x^5 + 420 * x^4 + 1020 * x^3 + 1020 * x^2 + 360 * x) * g 2 + (20 * x^6 + 180 * x^5 + 620 * x^4 + 1020 * x^3 + 800 * x^2 + 240 * x) * g 3 else
  if a = 3 ∧ b = 1 then (360 * x^2 + 1080 * x + 720) * g 1 + (360 * x^3 + 1080 * x^2 + 720 * x) * g 2 + (180 * x^4 + 720 * x^3 + 900 * x^2 + 360 * x) * g 3 else
  if a = 3 ∧ b = 2 then (720 * x + 720) * g 2 + (720 * x^2 + 720 * x) * g 3 else
  if a = 3 ∧ b = 3 then (720) * g 3 else
  0

theorem cases4 {a : Nat} (ha : a ≤ 3) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
def levelPoly (x : Int) (t : Nat) : Nat → Int
  | 0 => (-17 * x^3 + 15 * x^2 - 4 * x) * (1:Int)^t + (90 * x^3 + 72 * x^2 - 18 * x) * (2:Int)^t + (-135 * x^3 - 243 * x^2 - 108 * x) * (3:Int)^t + (62 * x^3 + 156 * x^2 + 130 * x + 36) * (4:Int)^t
  | 1 => (27 * x^2 - 9 * x) * (1:Int)^t + (-72 * x^2 - 72 * x) * (2:Int)^t + (45 * x^2 + 81 * x + 36) * (3:Int)^t
  | 2 => (-36 * x) * (1:Int)^t + (36 * x + 36) * (2:Int)^t
  | 3 => (36) * (1:Int)^t
  | _ => 0

def addPoly (x : Int) (g : Nat → Int) : Nat → Int
  | 0 => 6*g 0 + 6*x*g 1 + 3*x*(x+1)*g 2 + x*(x+1)*(x+2)*g 3
  | 1 => 6*g 1 + 6*x*g 2 + 3*x*(x+1)*g 3
  | 2 => 6*g 2 + 6*x*g 3
  | 3 => 6*g 3
  | _ => 0

def hardinRHS (n : Nat) (x : Int) : Int :=
  (-48*x+356*x^2-78*x^3-100*x^4-54*x^5-4*x^6)
  + (2:Int)^n * (-468*x+1944*x^2+3708*x^3+1692*x^4+432*x^5+36*x^6)
  + (3:Int)^n * (-4128*x-11328*x^2-10302*x^3-3840*x^4-798*x^5-60*x^6)
  + (4:Int)^n * (1728+7086*x+10759*x^2+7440*x^3+2458*x^4+450*x^5+31*x^6)


end Hardin
