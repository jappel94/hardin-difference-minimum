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

## Internal review on 18 December 2026

The OEIS definition agrees with the order of the two tests in Arrays.lean. Every pair of adjacent rows is traversed once, including the first two. At k = 0 the count is 4^(n+1). The four coefficient rows agree with the empirical formula after multiplication by 432. Both Python checks of the 28 entries passed.

The full-column argument in Section 5 gives a second proof of the degree bound. The new script column_check.py uses neither the first-pair counting code nor the polynomial coefficients. It reproduced every coefficient of the two generating function numerators. This is an internal check by a different method. No independent referee has reviewed the manuscript.

Earlier fixed-height proofs by [Salofe](https://github.com/lefttosolve2/open-math-agents/pull/42515) and [marcusbuffett](https://github.com/lefttosolve2/open-math-agents/pull/44903) must be distinguished from the [statement review for A250858](https://github.com/lefttosolve2/open-math-agents/issues/236501) and [that for A250859](https://github.com/lefttosolve2/open-math-agents/issues/200474). Proofs for the recurrence-defined object and the public transfer argument are prior work. The present formalization starts with raw digits. No priority claim follows from these searches.

## Earlier answers in the review threads

[ckpxgfnksd-max (9 December)](https://github.com/lefttosolve2/open-math-agents/issues/236501#issuecomment-7547555735) gave the full-column rank argument, sharp degree for arbitrary alphabets and seven-row counts. [Cameron-Lyons (15 December)](https://github.com/lefttosolve2/open-math-agents/issues/200474#issuecomment-7732496400) reported a Lean equivalence with the original eight-row count and gave the eight-row path counts. The two fixed-height calculations here reproduce those results. The all-heights Lean proof is presented for review without a claim of priority.

Before submission, have a reader compare the nested enumeration against the array definition and search for earlier proofs of the general minimum family. Confirm authorship, AI disclosure and the target venue's requirements.
