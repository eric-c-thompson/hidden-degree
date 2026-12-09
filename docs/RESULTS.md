# Summary of Mathematical Results

## Hidden Degree in Real Polynomial Solution Spectra

Author: Eric C. Thompson

## 1. Quadratic Extremal Degree Growth

The extremal minimum realizing degree satisfies

$$
D(M)=\Theta(M^2).
$$

A prescribed spectrum whose largest real fiber contains at most
M distinct solutions can require a polynomial of quadratic degree.

## 2. Exact Combinatorial Characterization

The minimum polynomial realization problem admits an exact
reduction to a weighted-walk optimization problem.

This establishes a bridge between real polynomial geometry
and finite combinatorial optimization.

## 3. Asymptotic Bounds

The established asymptotic bounds are

$$
\frac18
\leq
\liminf_{M\to\infty}\frac{D(M)}{M^2}
\leq
\limsup_{M\to\infty}\frac{D(M)}{M^2}
\leq
\frac{\sqrt7-2}{4}.
$$

Determining the unrestricted sharp asymptotic behavior remains
an open research direction.

## 4. Arithmetic Progressions and Routing Complexity

The worst-case routing error has order

$$
\Theta(Mr_3(M)),
$$

where $r_3(M)$ denotes the maximum cardinality of a subset
of the first M positive integers containing no nontrivial
three-term arithmetic progression.

This establishes a quantitative connection with extremal
additive combinatorics.

## 5. Single-Cardinality Complexity Collapse

Adding a single solution cardinality can reduce the minimum
realizing polynomial degree from quadratic to linear order.

Thus, enlarging the prescribed spectrum can substantially
reduce its minimum algebraic realization complexity.

## 6. Parity Counterexample

Explicit extremal examples disprove a proposed global
parity relationship.

The paper contains the corresponding constructions
and mathematical arguments.

## 7. Formal Verification

A Lean 4 formalization is under development and verification.

The final formalization will be accompanied by a theorem map,
verification report, and documented reproducibility instructions.

## References

The original manuscript contains the complete mathematical
definitions, hypotheses, theorem statements, and proofs.

https://doi.org/10.5281/zenodo.24839196
