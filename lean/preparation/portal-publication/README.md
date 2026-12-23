# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact threshold and growth of Foltz’s concurrence sequence

## Original statement

    For each integer $n\ge1$, set $$u=2n(n+1),\qquad x=\frac{u}{u+1},\qquad L=\log(2+\sqrt{3}).$$ For each integer $k\ge0$, put $$C_n(k)=\frac{2x^k}{1+x^{2k}}.$$ Let $a(n)$ be the least $k$ with $C_n(k)<1/2$.
    
    Set $N=1+1/n$. The amplitude ratio $2N/(N^2+1)$ equals $x$. For the transmitted state with relative amplitudes $1$ and $(2N/(N^2+1))^k$, twice their product divided by the sum of their squares equals $C_n(k)$.
    
    For all $k\ge0$, $C_n(k)<1/2$ is equivalent to $x^k<2-\sqrt{3}$. Equality is impossible in either comparison.
    
    The exact threshold is
    
    $$a(n)=\left\lfloor\frac{L}{\log(1+1/u)}\right\rfloor+1=\left\lceil\frac{L}{\log(1+1/u)}\right\rceil.$$
    
    As $n\to\infty$, $a(n)\sim 2L n^2$.

## Source or original work

    Scott M. Foltz gave the physical model, threshold, logarithmic quotient and asymptotic. Paolo Xausa supplied the equivalent ceiling expression in the Mathematica entry.

## Definitions and assumptions

    Use natural logarithms and positive square roots. Start with the Bell state $(|HH\rangle+|VV\rangle)/\sqrt{2}$. Model one photon passing through identical glass faces at Brewster’s angle. Assume unit transmission of the p component and intensity transmission $(2N/(N^2+1))^2$ of the s component. Use real nonnegative amplitudes conditional on transmission.
