import Height
import Width2
import Id2
namespace Hardin
set_option maxHeartbeats 4000000
theorem four_scale (c : Int) (f : Nat → Int) :
    c * four f = four (fun i => c * f i) := by simp [four, mul_add]

theorem combine (k t a b : Nat) (ha : a ≤ 3) (hb : b ≤ 3) :
    36 * (720 * top k a b (fun z => levels t k (z-b))) =
      pathPoly k (fun z => levelPoly k t (z-b)) a b := by
  rw [top_exact _ _ _ _ ha hb, pathPoly_scale _ _ _ _ ha hb]
  have h : ∀ z, z ≤ 3 → 36 * levels t k (z-b) = levelPoly k t (z-b) :=
    fun z hz => levels_exact t k (z-b) (by omega)
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  rcases cases4 ha with rfl|rfl|rfl|rfl <;> rcases cases4 hb with rfl|rfl|rfl|rfl <;>
    norm_num [pathPoly, h0, h1, h2, h3]

theorem hardin (n k : Nat) (hn : 1 ≤ n) : 432 * arrays n k = hardinRHS n k := by
  cases n with
  | zero => omega
  | succ t =>
    apply mul_left_cancel₀ (show (60:Int) ≠ 0 by decide)
    rw [show 60 * (432 * arrays (t+1) k) = 36 * (720 * arrays (t+1) k) by ring,
      transfer, ← certificate]
    simp only [four_scale]
    apply digits
    intro a ha
    apply digits
    intro b hb
    exact combine k t a b ha hb

#print axioms hardin

end Hardin
