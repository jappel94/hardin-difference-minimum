# Review checklist

## Meaning of the array count

- In Arrays.lean, check that each call to four visits exactly 0, 1, 2 and 3.
- For the adjacent columns (a,b), (c,d), the test c+b ≤ d+a is equivalent over integers to c−a ≤ d−b. The other conjunct compares the two column minima. The test uses natural-number addition to avoid truncated subtraction.
- The function pairs chooses successive columns of the first two rows. The function fill chooses each digit below a row already present. In both functions the continuation receives the complete tail of the lower row in column order.
- For n ≥ 1 the count starts with two rows and chooses n−1 additional rows. There are k boundaries and k+1 columns. Every choice of entries has one branch. Failed blocks contribute zero and each surviving branch contributes one.
- Check that the substitution of top and levels for these direct sums happens in a theorem. The input definition uses neither polynomial values nor the weak-composition recurrence.

## Scope

The formal target is the integer identity with both sides scaled by 432 for entries 0 through 3. The handwritten argument uses a separate compression proof and applies to arbitrary maximum entry. The Lean target uses a recursive enumeration of all digit assignments. A separate equivalence with a set cardinality expressed using matrices has not been formalized.

## Questions for an independent reader

1. Does the digit-by-digit count above match the original OEIS wording at all boundaries?
2. Does the coefficient table match the empirical formula after clearing denominators, including the sign of the constant-base polynomial?
3. Is there an earlier proof of the rise-dependent bound or the general minimum-rule identity, perhaps indexed under a different sequence?
4. Does a fresh build reproduce the stated axiom report? The author of this package has not obtained independent human review.
