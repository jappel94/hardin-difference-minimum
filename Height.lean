import Base
namespace Hardin
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
theorem extra_exact (k : Nat) (g : Nat → Int) (a : Nat) (ha : a ≤ 3) :
    6 * extra k a g = addPoly k g a := by
  induction k generalizing a with
  | zero =>
    rcases cases4 ha with rfl|rfl|rfl|rfl <;> norm_num [extra, addPoly]
  | succ k ih =>
    have e0 := ih 0 (by decide)
    have e1 := ih 1 (by decide)
    have e2 := ih 2 (by decide)
    have e3 := ih 3 (by decide)
    rcases cases4 ha with rfl|rfl|rfl|rfl <;>
      rw [extra] <;> norm_num [four, mul_add, e0, e1, e2, e3, addPoly] <;> ring


theorem addPoly_scale (x : Int) (g : Nat → Int) (a : Nat) (ha : a ≤ 3) :
    36 * addPoly x g a = addPoly x (fun z => 36 * g z) a := by
  rcases cases4 ha with rfl|rfl|rfl|rfl <;> simp only [addPoly] <;> ring
theorem levels_exact (t k u : Nat) (hu : u ≤ 3) :
    36 * levels t k u = levelPoly k t u := by
  induction t generalizing u with
  | zero =>
    rcases cases4 hu with rfl|rfl|rfl|rfl <;> norm_num [levels, levelPoly] <;> ring
  | succ t ih =>
    have h0 := ih 0 (by decide)
    have h1 := ih 1 (by decide)
    have h2 := ih 2 (by decide)
    have h3 := ih 3 (by decide)
    apply mul_left_cancel₀ (show (6 : Int) ≠ 0 by decide)
    rw [levels, mul_left_comm]

    rcases cases4 hu with rfl|rfl|rfl|rfl
    · simp only [four, Nat.reduceAdd, mul_add]
      rw [extra_exact k (fun z => levels t k (z-0)) 0 (by decide), addPoly_scale _ _ 0 (by decide)]
      rw [extra_exact k (fun z => levels t k (z-1)) 1 (by decide), addPoly_scale _ _ 1 (by decide)]
      rw [extra_exact k (fun z => levels t k (z-2)) 2 (by decide), addPoly_scale _ _ 2 (by decide)]
      rw [extra_exact k (fun z => levels t k (z-3)) 3 (by decide), addPoly_scale _ _ 3 (by decide)]
      norm_num [addPoly, h0, h1, h2, h3, levelPoly, pow_succ] <;> ring
    · simp only [four, Nat.reduceAdd, mul_add]
      rw [extra_exact k (fun z => levels t k (z-0)) 1 (by decide), addPoly_scale _ _ 1 (by decide)]
      rw [extra_exact k (fun z => levels t k (z-1)) 2 (by decide), addPoly_scale _ _ 2 (by decide)]
      rw [extra_exact k (fun z => levels t k (z-2)) 3 (by decide), addPoly_scale _ _ 3 (by decide)]
      rw [extra_zero k 4 (fun z => levels t k (z-3)) (by decide)]
      norm_num [addPoly, h0, h1, h2, h3, levelPoly, pow_succ] <;> ring
    · simp only [four, Nat.reduceAdd, mul_add]
      rw [extra_exact k (fun z => levels t k (z-0)) 2 (by decide), addPoly_scale _ _ 2 (by decide)]
      rw [extra_exact k (fun z => levels t k (z-1)) 3 (by decide), addPoly_scale _ _ 3 (by decide)]
      rw [extra_zero k 4 (fun z => levels t k (z-2)) (by decide)]
      rw [extra_zero k 5 (fun z => levels t k (z-3)) (by decide)]
      norm_num [addPoly, h0, h1, h2, h3, levelPoly, pow_succ] <;> ring
    · simp only [four, Nat.reduceAdd, mul_add]
      rw [extra_exact k (fun z => levels t k (z-0)) 3 (by decide), addPoly_scale _ _ 3 (by decide)]
      rw [extra_zero k 4 (fun z => levels t k (z-1)) (by decide)]
      rw [extra_zero k 5 (fun z => levels t k (z-2)) (by decide)]
      rw [extra_zero k 6 (fun z => levels t k (z-3)) (by decide)]
      norm_num [addPoly, h0, h1, h2, h3, levelPoly, pow_succ] <;> ring


end Hardin
