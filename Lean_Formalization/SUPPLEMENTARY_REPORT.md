# Supplementary verification report

Eric C. Thompson, *Hidden Degree in Real Polynomial Solution Spectra*. Lean 4.24.0 and Mathlib v4.24.0.

Sixteen of the manuscript’s eighteen numbered statements have unconditional proofs. The full implication in Theorem 6.2 takes the Bloom–Sisask quantitative bound on progression-free sets as an argument. The near-quadratic lower construction, both limits and the saturation statements are unconditional. The three rate improvements in Remark 6.3 take the Raghavan estimate as an argument. [Mathematical dependencies](DEPENDENCY_AUDIT.md) · [Exact inputs](HiddenDegree/EntryRates.lean)

The clean build covered 444 Lean modules, including the import-only entry point. Lean returned transitive axiom reports for 3,102 named theorems, including 1,509 source-private proofs. Kernel replay accepted 10,047 distinct project constants and 17 additional generated theorem copies in 17 ordered blocks covering 444 modules. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`. [Build](logs/build.txt) · [Axiom inventory](logs/declarations.tsv) · [Kernel replay](logs/replay-20261212T005109Z/summary.txt)

The polynomial and walk models agree in both directions. The project proves the ordered critical-value existence theorem using a simplex fixed point, establishes the continuous turning-point minimum, and proves the routing and extremal coefficient results. The finite census gives $D(25)=103$ and $D(26)=108$. The first failure of the one-degree parity identity occurs at parameter 13. The checks include both cut extrema through radius 22, both figures, the 38 weak-order spectra through degree 8, the 258 nontrivial rooted prefixes at radius 7, and the exact families in Appendix A. [Correspondence](THEOREM_MAP.md)

For every $q≥2$ in the primitive count-five family, the minimum after adjoining five lies in the interval $[32q+1,64q+3]$. The original minimum is $11+16q^2+16q\,\mathbf{1}_{q\text{ odd}}$. The degree ratio tends to zero. [Exact degrees and bounds](HiddenDegree/PolynomialConsequences.lean) · [Excursions](HiddenDegree/ExcursionCosts.lean) · [Figure 2](HiddenDegree/FigureTwo.lean)

A separate literal comparison checked 96 numerical rows against the five supplied output files. The Lean proofs cover the underlying mathematical assertions, including universal bounds over feasible supports and unbounded legal walk lengths. The reference implementations supplied candidate data. Program execution, plotting code, visual styling, historical priority and open research questions lie outside the logical conclusions. [Reference index](logs/supplement-reference.tsv) · [Reference hashes](logs/supplement-reference-audit.txt) · [Executed comparison](logs/reference-comparison.txt)

[Reproduction instructions](README.md) · [Full verification report](VERIFICATION_REPORT.md)
