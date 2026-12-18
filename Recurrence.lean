import Fin2

namespace Hardin
set_option maxHeartbeats 30000000
set_option maxRecDepth 8000

/-- Seventh differences vanish for every height, including OEIS rows 6 and 7. -/
theorem seventh (n k : Nat) (hn : 0 < n) :
    arrays n (k+7) = 7*arrays n (k+6) - 21*arrays n (k+5)
      + 35*arrays n (k+4) - 35*arrays n (k+3) + 21*arrays n (k+2)
      - 7*arrays n (k+1) + arrays n k := by
  have h (j : Nat) := hardin n j hn
  have h0 := h k
  have h1 := h (k+1)
  have h2 := h (k+2)
  have h3 := h (k+3)
  have h4 := h (k+4)
  have h5 := h (k+5)
  have h6 := h (k+6)
  have h7 := h (k+7)
  have hh : hardinRHS n (k+7) = 7*hardinRHS n (k+6) - 21*hardinRHS n (k+5)
      + 35*hardinRHS n (k+4) - 35*hardinRHS n (k+3) + 21*hardinRHS n (k+2)
      - 7*hardinRHS n (k+1) + hardinRHS n k := by
    unfold hardinRHS
    ring
  push_cast at h1 h2 h3 h4 h5 h6 h7
  omega

#print axioms seventh
end Hardin
