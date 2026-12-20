# Axiom Zero

[![Lean proofs](https://github.com/michaelelliot/axiom-zero/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/michaelelliot/axiom-zero/actions/workflows/lean.yml)

**When does a rule for two equal inputs determine how every pair combines?**

**[Explore it yourself](https://michaelelliot.github.io/axiom-zero/)** · Unroll the torus and try two clock rules that agree on every double.

Start with a circle. Pick any continuous way to combine two points, written $x \star y$. Suppose there is a point that acts as a two-sided identity. Ask for just one grouping rule, called *left alternativity*.

$$
(x \star x) \star y = x \star (x \star y)
$$

The surprising part is what happens when all three inputs are different. **Full associativity follows.** In fact, after a continuous change of coordinates with continuous inverse, the operation is addition modulo one. The same conclusion holds on every finite-dimensional torus.

[Read the paper](paper/Torus-Rigidity.pdf) · [Inspect the Lean theorem](Torus/Verified.lean) · [Reproduce the check](VERIFYING.md) · [Compare earlier work](paper/Torus-Verification.pdf)

## Why the name?

This started with a question about division by numbers approaching zero. On the real projective line the two ends of the number line meet at one point, infinity. That space is a circle, so a question about infinity became a question about operations on a circle.

Here is a concrete example. Suppose a continuous, left-alternative operation on the projective line satisfies

$$
x \star x = \frac{2x}{1-x^2}
$$

for every finite $x$ except $1$ and $-1$. That information fixes the entire operation, even when an input or the output is infinity. In homogeneous coordinates it is

$$
[a:b] \star [c:d] = [ad+bc:bd-ac].
$$

For example, $100 \star 0.01 = \infty$ and $\infty \star \infty = 0$. These are statements about this particular operation. Ordinary division by zero remains undefined.

[See the projective proof](Torus/Homogeneous.lean) · [See why weaker rules leave room for other operations](Torus/Projective.lean)

## The general result

Let $F$ be a continuous operation on $\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$ for $n \ge 1$. Put $L_x(y)=F(x,y)$. Fix **one** integer $m \ge 2$, define $D(x)=L_x^{m-1}(x)$, and assume

$$
L_{D(x)}=L_x^m \quad \text{for every }x.
$$

Here powers of maps mean iteration. For $m=2$ this is the rule at the top of the page. The general theorem needs no identity element or cancellation assumption.

The only possible degrees of $D$ are $0,1,m,\ldots,m^n$. The following are equivalent.

1. The degree of $D$ exceeds $m^{n-1}$, so it equals $m^n$.
2. $F$ is homotopic to addition.
3. There is a homeomorphism $h$, homotopic to the identity, with $h(F(x,y))=h(x)+h(y)$.

The bound is sharp. At degree $m^{n-1}$, [associativity can fail](Torus/Sharpness.lean). At maximal degree a realizable $D$ determines exactly $(m-1)^n$ operations. For squaring, that means **one**.

## What Lean checked

The [main equivalence](Torus/Verified.lean) is `torus_rigidity`. The version with a two-sided identity is `torus_unital`. The formalization uses the determinant of the integer winding matrix for degree. Parts of the proof follow a different route from the paper.

The [recorded run](verification.log) used Lean 4.35.0-rc3. The [audit](Audit.lean) checked all 891 theorem declarations across 45 modules, including generated lemmas, against Lean's standard three axioms. See the [build instructions and proof map](VERIFYING.md) for dependency pins, credits and the boundaries of the formalization.

## Open for review

This is an AI-assisted research project developed with ChatGPT. The paper and formalization are open for independent review. Priority is unresolved.

Two questions would be especially helpful to answer.

- Does the Lean statement capture the mathematical claim in the paper?
- Is there an earlier theorem that gets the same conclusion from one fixed power identity, perhaps using homotopy to addition in place of the degree condition?

Please [open an issue](https://github.com/michaelelliot/axiom-zero/issues) with corrections, references or a simpler proof. The [companion note](paper/Torus-Verification.pdf) compares the hypotheses with earlier work and describes gaps in the literature search.
