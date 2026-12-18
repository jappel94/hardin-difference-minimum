import Std

/- The array count as a direct nested sum. Each free digit has four branches.
   Only the two adjacent block tests can discard a branch. No transfer
   coefficients or polynomial restrictions occur in the definition. -/
namespace Hardin
set_option maxHeartbeats 3000000

def four (f : Nat → Int) : Int := f 0 + f 1 + f 2 + f 3

-- Columns (a,b) and (c,d), in top-to-bottom order.
def ok (a b c d : Nat) : Bool :=
  decide (c + b ≤ d + a ∧ min a b ≤ min c d)

-- Enumerate the rest of a row, underneath a :: xs, starting at b.
-- f consumes the tail of the completed bottom row.
def fill (a : Nat) (xs : List Nat) (b : Nat) (f : List Nat → Int) : Int :=
  match xs with
  | [] => f []
  | c :: cs => four fun d =>
    if ok a b c d then fill c cs d (fun ds => f (d :: ds)) else 0

-- Enumerate all t remaining rows under a :: xs.
def rows : Nat → Nat → List Nat → Int
  | 0, _, _ => 1
  | t+1, a, xs => four fun b => fill a xs b (rows t b)

-- Choose the first two rows from left to right, then visit the lower rows.
def pairs : Nat → Nat → Nat → (List Nat → Int) → Int
  | 0, _, _, f => f []
  | k+1, a, b, f => four fun c => four fun d =>
    if ok a b c d then pairs k c d (fun ds => f (d :: ds)) else 0

-- n+1 rows, k+1 columns. The main theorem requires n positive.
def arrays (n k : Nat) : Int :=
  four fun a => four fun b => pairs k a b (rows (n-1) b)

def mono (a : Nat) : List Nat → Prop
  | [] => True
  | c :: cs => a ≤ c ∧ c ≤ 3 ∧ mono c cs

def last (a : Nat) : List Nat → Nat
  | [] => a
  | c :: cs => last c cs

theorem bounds {a : Nat} {xs : List Nat} (ha : a ≤ 3) (h : mono a xs) :
    a ≤ last a xs ∧ last a xs ≤ 3 := by
  induction xs generalizing a with
  | nil => simp [last, ha]
  | cons c cs ih =>
    simp only [mono] at h
    simp only [last]
    exact ⟨Nat.le_trans h.1 (ih h.2.1 h.2.2).1, (ih h.2.1 h.2.2).2⟩

theorem lower {a b c d : Nat} (h : ok a b c d = true) : b ≤ d := by
  simp only [ok, decide_eq_true_eq] at h
  omega

theorem digits {f g : Nat → Int} (h : ∀ i, i ≤ 3 → f i = g i) : four f = four g := by
  unfold four
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

def top : Nat → Nat → Nat → (Nat → Int) → Int
  | 0, _, b, g => g b
  | k+1, a, b, g => four fun c => four fun d =>
    if ok a b c d then top k c d g else 0

theorem pairs_end (k a b : Nat) (f : List Nat → Int) (g : Nat → Int)
    (h : ∀ xs, mono b xs → xs.length = k → f xs = g (last b xs)) :
    pairs k a b f = top k a b g := by
  induction k generalizing a b f with
  | zero => exact h [] (by simp [mono]) rfl
  | succ k ih =>
    rw [pairs, top]
    apply digits
    intro c _
    apply digits
    intro d hd
    split
    next hv =>
      apply ih
      intro ds hm hl
      exact h (d :: ds) ⟨lower hv, hd, hm⟩ (by simp [hl])
    next => rfl

-- If s is the smallest possible final value, sum over extra increments.
def extra : Nat → Nat → (Nat → Int) → Int
  | 0, s, g => if s ≤ 3 then g s else 0
  | k+1, s, g => four fun z => if s ≤ z then extra k z g else 0

theorem extra_zero (k s : Nat) (g : Nat → Int) (h : 3 < s) : extra k s g = 0 := by
  cases k <;> simp [extra, four, show ¬s ≤ 0 by omega, show ¬s ≤ 1 by omega,
    show ¬s ≤ 2 by omega, show ¬s ≤ 3 by omega]

theorem shift (k p q : Nat) (g : Nat → Int) :
    (four fun d => if p ≤ d then extra k (d+q) g else 0) = extra (k+1) (p+q) g := by
  rw [extra]
  by_cases hq : q ≤ 3
  · by_cases hp : p ≤ 3
    · have P : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
      have Q : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases P with rfl|rfl|rfl|rfl <;> rcases Q with rfl|rfl|rfl|rfl <;>
        simp [four, extra_zero k 4 g (by decide), extra_zero k 5 g (by decide),
          extra_zero k 6 g (by decide)]
    · apply digits
      intro d hd
      simp [show ¬p ≤ d by omega, show ¬p+q ≤ d by omega]
  · apply digits
    intro d hd
    simp [extra_zero k (d+q) g (by omega), show ¬p+q ≤ d by omega]

theorem fill_end (a : Nat) (xs : List Nat) (b : Nat) (f : List Nat → Int) (g : Nat → Int)
    (ha : a ≤ 3) (hb : b ≤ 3) (hm : mono a xs)
    (h : ∀ ys, mono b ys → ys.length = xs.length → f ys = g (last b ys)) :
    fill a xs b f = extra xs.length (b+(last a xs-a)) g := by
  induction xs generalizing a b f with
  | nil => simpa [fill, last, extra, hb] using h [] (by simp [mono]) rfl
  | cons c cs ih =>
    simp only [mono] at hm
    have hc := bounds hm.2.1 hm.2.2
    rw [fill, List.length_cons, last,
      show b + (last c cs - a) = b+(c-a)+(last c cs-c) by omega, ← shift]
    apply digits
    intro d hd
    have ho : ok a b c d = true ↔ b + (c-a) ≤ d := by
      simp only [ok, decide_eq_true_eq]
      omega
    simp only [ho]
    split
    next hle =>
      apply ih c d _ hm.2.1 hd hm.2.2
      intro ds hm' hl
      exact h (d :: ds) ⟨by omega,hd,hm'⟩ (by simp [hl])
    next => rfl

def levels : Nat → Nat → Nat → Int
  | 0, _, _ => 1
  | t+1, k, u => four fun b => extra k (b+u) (fun z => levels t k (z-b))

theorem rows_end (t a : Nat) (xs : List Nat) (ha : a ≤ 3) (hm : mono a xs) :
    rows t a xs = levels t xs.length (last a xs-a) := by
  induction t generalizing a xs with
  | zero => rfl
  | succ t ih =>
    rw [rows, levels]
    apply digits
    intro b hb
    apply fill_end a xs b _ _ ha hb hm
    intro ys hys hl
    rw [ih b ys hb hys, hl]

theorem transfer (t k : Nat) :
    arrays (t+1) k = four (fun a => four fun b =>
      top k a b (fun z => levels t k (z-b))) := by
  unfold arrays
  apply digits
  intro a _
  apply digits
  intro b hb
  apply pairs_end
  intro xs hm hl
  simp only [Nat.add_sub_cancel, rows_end t b xs hb hm, hl]

end Hardin
