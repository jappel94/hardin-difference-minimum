# A proof of Hardin’s difference–minimum array formula

**Jett Appel · Research note · 18 December 2026 · Draft for independent review**

[OEIS A250853](https://oeis.org/A250853) records an empirical formula for arrays with entries from 0 to 3. This note proves that formula for every height and width in the table. The main step works for every alphabet size. It shows why the degree in the width is exactly twice the largest allowed entry.

[ckpxgfnksd-max (9 December)](https://github.com/lefttosolve2/open-math-agents/issues/236501#issuecomment-7547555735) gave the full-column rank argument, sharp degree for arbitrary alphabets and seven-row counts. [Cameron-Lyons (15 December)](https://github.com/lefttosolve2/open-math-agents/issues/200474#issuecomment-7732496400) reported a Lean equivalence with the original eight-row count and gave the eight-row path counts. The two fixed-height calculations here reproduce those results. The all-heights Lean proof is presented for review without a claim of priority.

[Read the draft](Hardin-draft.pdf) · [Review checklist](REVIEW.md) · [Axiom report](axioms.txt)

## Reproduce the checks

With Python 3.9+, Bash and Lean managed by elan, run the following from the repository root.

```sh
lake update
lake exe cache get
bash check.sh
```

The Lean 4.19.0 proof starts with digit enumeration in Arrays.lean. Base.lean gives the polynomial definitions. Height.lean and Width2.lean establish the two counting identities. Id2.lean checks their algebraic combination. Fin2.lean proves `Hardin.hardin` for all $n\ge1$ and $k\ge0$ over four symbols. Audit.lean checks the coefficients in Horner form and Recurrence.lean proves the seventh-difference relation. The proof uses only the three standard axioms in axioms.txt. The arbitrary alphabet theorem and generating functions are argued in the draft.

For a quick check without Lean, run `python3 audit.py`. It counts by complete columns directly from both inequalities on the same 28 cases as Section 5.

Run `python3 column_check.py` to verify both fixed-height generating functions directly. This separate check uses all legal transitions between complete columns and omits repeated columns until the final binomial expansion. See Section 5 of the paper for the proof.

## 1. Statement

Let $m,k\ge 0$ and $n\ge1$ be integers. Let $T_m(n,k)$ count arrays $x$ with rows $0,\ldots,n$, columns $0,\ldots,k$ and entries in $\{0,\ldots,m\}$. For any two consecutive rows $a,b$, listed from top to bottom, require at each boundary $1\le j\le k$ that

$$
a_j-a_{j-1}\le b_j-b_{j-1},\qquad
\min(a_{j-1},b_{j-1})\le\min(a_j,b_j).
$$

**Theorem.** There exist rational polynomials $P_{m,s}$ of degree at most $2m$ such that

$$
T_m(n,k)=\sum_{s=1}^{m+1} P_{m,s}(k)s^n.
$$

For every fixed $n\ge1$, the degree of $T_m(n,k)$ in $k$ is exactly $2m$.

For $m=3$ the following is Hardin’s formula, with integer coefficients after clearing denominators. Each row gives coefficients in order from $k^0$ through $k^6$ of $432P_{3,s}(k)$.

| $s$ | 1 | $k$ | $k^2$ | $k^3$ | $k^4$ | $k^5$ | $k^6$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | −48 | 356 | −78 | −100 | −54 | −4 |
| 2 | 0 | −468 | 1944 | 3708 | 1692 | 432 | 36 |
| 3 | 0 | −4128 | −11328 | −10302 | −3840 | −798 | −60 |
| 4 | 1728 | 7086 | 10759 | 7440 | 2458 | 450 | 31 |

For example, $T_3(1,1)=100$. For any fixed width, the height sequence is annihilated by $(z-1)(z-2)(z-3)(z-4)$, so the recurrence with coefficients $10,-35,50,-24$ holds starting at $n=5$.

## 2. The first two rows

Write $d_j=b_j-a_j$ and $p_j=\min(a_j,b_j)$. The defining conditions say exactly that $d$ and $p$ are nondecreasing. In particular,

$$
b_j=p_j+\max(d_j,0)
$$

is nondecreasing. Every row except possibly the first is therefore nondecreasing. Let $u=b_k-b_0$, and let $F_{1,u}(k)$ count valid two-row arrays with this rise.

Compress adjacent repeated columns into one column per run. Suppose the result has $r+1$ columns. At each of its $r$ transitions at least one of $p,d$ increases by an integer of at least one. Hence

$$
r\le p_k-p_0+d_k-d_0
=u+\min(d_k,0)-\min(d_0,0)\le u+m.
$$

Compression preserves validity and rise. Conversely, a compressed list expands uniquely once its $r$ change positions among the $k$ boundaries are chosen. If $c_{u,r}$ counts those compressed lists, then

$$
F_{1,u}(k)=\sum_{r=0}^{m+u} c_{u,r}\binom{k}{r}.
$$

This proves a degree bound of $m+u$ with no assumption about the behavior of the top row. The dependence on $u$ is essential for keeping the bound uniform when adding rows.

## 3. Adding a row

Let $F_{n,u}$ count arrays with $n+1$ rows and bottom rise $u$. For a new bottom row of rise $v$, each increment must equal the preceding row’s increment plus a nonnegative integer. Both rows are nondecreasing, so their minimum is nondecreasing too. The extra increments sum to $v-u$. They and a starting value between 0 and $m-v$ specify the new row uniquely. Monotonicity guarantees the intermediate entries stay in range.

Write $B_0(k)=1$ and $B_t(k)=\binom{k+t-1}{t}$ for $t>0$. This counts weak compositions of $t$ into $k$ parts, including zero choices when $k=0<t$. Thus

$$
F_{n+1,v}(k)=(m+1-v)\sum_{u=0}^{v}B_{v-u}(k)F_{n,u}(k).
$$

The degree of each summand is at most $(v-u)+(m+u)=m+v$ by induction. Summing over $v$ proves the upper degree bound for $T_m$.

It is sharp. Each ordered pair below gives top and bottom entries of one column. Take the list

$$
(m,0),(m-1,0),\ldots,(0,0),(1,1),\ldots,(m,m).
$$

It has $2m$ changes and satisfies both inequalities. Each expansion can be extended by copying the bottom row as often as necessary. Hence $T_m(n,k)\ge\binom{k}{2m}$, forcing degree at least $2m$.

## 4. Dependence on height

For fixed $k$ the transfer in Section 3 is lower triangular with diagonal $m+1,m,\ldots,1$. Cayley–Hamilton gives the recurrence with polynomial $\prod_{s=1}^{m+1}(z-s)$ for the sum of its coordinates. Since the roots are distinct, the sequence is a combination of $s^n$. To see the coefficients are polynomials in $k$, solve at $n=1,\ldots,m+1$. The matrix $(s^n)$ is a Vandermonde matrix with each column multiplied by a nonzero integer. Its inverse is constant and rational. Section 3 bounds each input degree by $2m$, proving the theorem.

## 5. Exact certificate for the empirical formula

For $m=3$, it now suffices to check $n=1,2,3,4$ at $k=0,1,\ldots,6$. Both sides have degree at most six for each of these four heights. Equality at seven widths proves polynomial identity. The common height recurrence then gives equality at every height. This is why these 28 checks suffice.

The following are the counts before multiplying by 432.

| $n$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 16 | 100 | 400 | 1225 | 3136 | 7056 | 14400 |
| 2 | 64 | 543 | 2457 | 8037 | 21436 | 49599 | 103293 |
| 3 | 256 | 2670 | 13097 | 44797 | 123016 | 290646 | 614965 |
| 4 | 1024 | 12311 | 63631 | 223933 | 626416 | 1499679 | 3204951 |

Run `python3 verify.py` with Python 3.9 or later. It enumerates compressed paths on the 16 two-entry columns, applies Section 3, and compares all 28 integers against the coefficient table. It also checks five small cases directly by enumerating every array. No OEIS terms are supplied to the counting algorithm. [Expected output](expected.txt).

## 6. Consequences for two Left to Solve problems

Set $a(k)=T_3(n,k)$ for $k\ge1$. For any fixed $n$, its seventh difference vanishes. Therefore for $k>7$,

$$
a(k)=7a(k-1)-21a(k-2)+35a(k-3)-35a(k-4)+21a(k-5)-7a(k-6)+a(k-7).
$$

The generating function starting at $k=1$ has denominator $(1-x)^7$. Multiplying by that denominator and evaluating the first seven coefficients gives the following numerator coefficients in ascending powers $x^1$ through $x^7$.

- [A250858](https://oeis.org/A250858), $n=6$ — 233683, −355334, 592371, −563481, 333624, −114687, 16384.
- [A250859](https://oeis.org/A250859), $n=7$ — 983950, −1406733, 2363648, −2238796, 1326626, −458751, 65536.

These give both of Colin Barker’s listed conjectures for each row. The proof starts from the array constraints, so it also justifies the transfer used to count them.

## 7. Prior work and scope

- R. H. Hardin defined [A250853](https://oeis.org/A250853) in 2014 and supplied the empirical formula. The formula is his.
- VestigeClub’s [statement submission](https://github.com/lefttosolve2/open-math-agents/pull/40444) already describes the bottom-row monotonicity and weak-composition transfer. See also [PR 45380](https://github.com/lefttosolve2/open-math-agents/pull/45380) and [PR 45418](https://github.com/lefttosolve2/open-math-agents/pull/45418). Credit for the fixed-row computations and transfer idea belongs to earlier work.
- The [related general result for difference–sum arrays](https://github.com/lefttosolve2/open-math-agents/issues/287650) explicitly excludes the minimum rule. The present argument uses the rise-dependent compressed path bound to obtain the sharp degree for arbitrary alphabets and the full two-parameter identity.
- Jett Appel directed the project. OpenAI Codex generated the proofs, scripts and draft. Lean checks the four-symbol result. The general alphabet argument is on paper. There has been no independent peer review. Independent priority review is still needed before publication.
