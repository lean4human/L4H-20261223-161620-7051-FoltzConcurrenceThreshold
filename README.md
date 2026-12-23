# Exact threshold and growth of Foltz’s concurrence sequence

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

A floor conjecture for the first drop in concurrence below one half

https://raw.githubusercontent.com/oeis/oeisdata/57bbd254e161585873f56950ff19ba6dc4aeb66c/seq/A401/A401168.seq

Paper 6b2b7d02ca2843b0b39962b8 / 7 / root

SHA-256: 4ebf4c3c78052f874a1afb4c1401996a64d6814434bdd91e90702685639c6b11

OEIS A401168, revision fourteen, lines five through seven, nine, eleven and thirteen, physical model, strict threshold, exact formula, asymptotic and ceiling

%N A401168 a(n) = least k such that 2*x^k/(1 + x^(2*k)) < 1/2, where x = u/(u+1) and u = 2*n*(n+1).
%C A401168 Physical meaning: one photon of the polarization Bell pair (|HH> + |VV>)/sqrt(2) passes through k glass faces at Brewster's angle, in glass of refractive index N = 1 + 1/n. Each face transmits all p-polarized light and the fraction (2*N/(N^2+1))^2 of s-polarized light, and 2*N/(N^2+1) = u/(u+1). The concurrence of the pair after k faces is 2*x^k/(1 + x^(2*k)), so a(n) is the least number of faces that brings the concurrence below 1/2.
%C A401168 The inequality is equivalent to x^k < 2 - sqrt(3); equality is impossible because 2 + sqrt(3) is irrational.
%H A401168 Paolo Xausa, <a href="/A401168/b401168.txt">Table of n, a(n) for n = 1..10000</a>
%F A401168 a(n) = floor(log(2+sqrt(3))/log(1+1/u)) + 1 with u = 2*n*(n+1).
%F A401168 Conjecture: a(n) = floor(log(2+sqrt(3))*(2*n^2 + 2*n + 1/2)) + 1; true for n <= 10^8.
%F A401168 a(n) ~ 2*log(2+sqrt(3))*n^2.
%e A401168 For n=1, x = 4/5; 2*x^5/(1+x^10) = 0.5918... and 2*x^6/(1+x^12) = 0.4905..., so a(1) = 6.
%t A401168 A401168[n_] := Ceiling[Log[1 + 1/(2*n*(n + 1)), 2 + Sqrt[3]]];
%t A401168 Array[A401168, 50] (* _Paolo Xausa_, Oct 27 2026 *)
