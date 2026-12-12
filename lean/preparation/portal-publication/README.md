# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Finite nonzero limit for the normalized coefficients of OEIS A397346

## Original statement

    Conjecture that there exists a real number $L\ne 0$ such that
    
    $$
    \lim_{n\to\infty}\frac{a(n)}{2^n(n!)^2}=L.
    $$
    
    The second comment reports $\frac{a(1000)}{2^{1000}(1000!)^2}\approx 0.382102660872332$. The third comment, by Vaclav Kotesovec, gives $0.3826765335026818528153913189789551639080451893299\ldots$ as a numerical estimate of the limit.

## Source or original work

    Paul D. Hanna, OEIS A397346. The entry name and offset specify the sequence, and the second item under Comments states the conjecture. The third item gives a numerical estimate.

## Definitions and assumptions

    Let $a(n)$ be the integer sequence starting at $n=0$ whose ordinary generating function satisfies the following identity of formal power series over $\mathbb{Q}$.
    
    $$
    A(x)=\sum_{n\ge 0}a(n)x^n
    =\exp\!\left(x+\sum_{n\ge 2}\frac{2n^2-1}{2n^2}\,a(n)x^n\right).
    $$
