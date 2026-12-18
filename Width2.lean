import Base
namespace Hardin
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
theorem top_exact (k : Nat) (g : Nat → Int) (a b : Nat) (ha : a ≤ 3) (hb : b ≤ 3) :
    720 * top k a b g = pathPoly k g a b := by
  induction k generalizing a b with
  | zero =>
    rcases cases4 ha with rfl|rfl|rfl|rfl <;> rcases cases4 hb with rfl|rfl|rfl|rfl <;>
      norm_num [top, pathPoly]
  | succ k ih =>
    have h00 := ih 0 0 (by decide) (by decide)
    have h01 := ih 0 1 (by decide) (by decide)
    have h02 := ih 0 2 (by decide) (by decide)
    have h03 := ih 0 3 (by decide) (by decide)
    have h10 := ih 1 0 (by decide) (by decide)
    have h11 := ih 1 1 (by decide) (by decide)
    have h12 := ih 1 2 (by decide) (by decide)
    have h13 := ih 1 3 (by decide) (by decide)
    have h20 := ih 2 0 (by decide) (by decide)
    have h21 := ih 2 1 (by decide) (by decide)
    have h22 := ih 2 2 (by decide) (by decide)
    have h23 := ih 2 3 (by decide) (by decide)
    have h30 := ih 3 0 (by decide) (by decide)
    have h31 := ih 3 1 (by decide) (by decide)
    have h32 := ih 3 2 (by decide) (by decide)
    have h33 := ih 3 3 (by decide) (by decide)
    rcases cases4 ha with rfl|rfl|rfl|rfl <;> rcases cases4 hb with rfl|rfl|rfl|rfl
    · rw [top]
      norm_num [four, ok, mul_add, h00, h01, h02, h03, h11, h12, h13, h22, h23, h33]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h01, h02, h03, h12, h13, h23]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h02, h03, h13]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h03]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h00, h01, h02, h03, h10, h11, h12, h13, h21, h22, h23, h32, h33]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h11, h12, h13, h22, h23, h33]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h12, h13, h23]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h13]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h31, h32, h33]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h11, h12, h13, h21, h22, h23, h32, h33]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h22, h23, h33]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h23]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h11, h12, h13, h21, h22, h23, h31, h32, h33]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h22, h23, h32, h33]
      norm_num [pathPoly] <;> ring
    · rw [top]
      norm_num [four, ok, mul_add, h33]
      norm_num [pathPoly] <;> ring
theorem pathPoly_scale (x : Int) (g : Nat → Int) (a b : Nat) (ha : a ≤ 3) (hb : b ≤ 3) :
    36 * pathPoly x g a b = pathPoly x (fun z => 36 * g z) a b := by
  rcases cases4 ha with rfl|rfl|rfl|rfl <;> rcases cases4 hb with rfl|rfl|rfl|rfl <;> norm_num [pathPoly] <;> ring

end Hardin
