# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the alternating construction attain the least power with a non-square self-conjugate partition?

## Original statement

    Fix a base $m\ge 2$. Starting with the one-cell Ferrers diagram, apply $R$ and then $M$, and repeat this pair of operations $m$ times. The resulting diagram $D_m=(MR)^m(1)$ is a non-square self-conjugate CMP with $m^{m+1}$ cells, as shown in the paper.
    
    Does $D_m$ always attain the least size among non-square self-conjugate CMPs whose size is a power of $m$? In full, for every integer $m\ge 2$, every nonnegative integer $e$, and every non-square self-conjugate CMP of $m^e$, must $m^{m+1}\le m^e$ hold?

## Source or original work

    Geoffrey D. Dietz, Timothy B. Flowers, and Shannon R. Lockard, A study of m-ary partitions whose conjugates are q-ary, Journal of Algebra Combinatorics Discrete Structures and Applications, 2026, volume 13, issue 3, pages 385–407. Section Five, Question Five dot Thirteen, printed page 404, publisher PDF page 20. The comparison class follows the scope stated at the start of Section Five and in the conclusion.

## Definitions and assumptions

    A conjugate $m$-ary partition (CMP) is a Ferrers diagram whose positive row and column lengths are all powers of $m$ with nonnegative integer exponents. A self-conjugate diagram equals its transpose. A square diagram of side length $s$ consists of all cells $(r,c)$ with $0\le r<s$ and $0\le c<s$.
    
    The operator $R$ multiplies each part multiplicity by $m$. The operator $M$ replaces one largest part of size $m^k$ by a part of size $m^{k+1}$. With rows and columns numbered from zero, $D_m$ is the union, over integers $0\le j\le m$, of the upper-left rectangles of height $m^j$ and width $m^{m-j}$.
