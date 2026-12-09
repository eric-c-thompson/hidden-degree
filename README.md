# Hidden Degree in Real Polynomial Solution Spectra

**Author:** Eric C. Thompson

[![Paper](https://img.shields.io/badge/Paper-Zenodo-blue)](https://zenodo.org/records/24839196)
![Research](https://img.shields.io/badge/Research-Mathematics-blue)
![Lean 4](https://img.shields.io/badge/Lean_4-Formalization_in_progress-orange)

## Overview

How much algebraic complexity can be concealed within a finite set of integers?

This research investigates the minimum degree of a real polynomial required to realize a prescribed spectrum of distinct real solution counts.

For a nonconstant real polynomial p, define the number of distinct real solutions at level y:

```math
N_p(y)=\left|\lbrace x\in\mathbb{R}:p(x)=y\rbrace\right|
```

Its solution spectrum is

```math
S(p)=\lbrace N_p(y):y\in\mathbb{R}\rbrace
```

Although every individual fiber contains at most M real solutions, realizing a prescribed spectrum can require a polynomial whose degree grows quadratically in M.

## Main Results

- **Quadratic hidden degree:** The extremal minimum realizing degree grows as $\Theta(M^2)$.
- **Exact combinatorial representation:** Polynomial spectrum realization reduces to a weighted-walk optimization problem.
- **Single-cardinality collapse:** Adding one permitted solution count can reduce minimum realizing degree from quadratic to linear.
- **Arithmetic progression obstruction:** The extremal routing error is governed by $\Theta(Mr_3(M))$, where $r_3(M)$ is the maximum size of a three-term-progression-free subset of $\{1,\ldots,M\}$.
- **Parity counterexample:** Explicit extremal examples disprove a proposed global parity relationship.

## Publication

Eric C. Thompson, *Hidden Degree in Real Polynomial Solution Spectra* (2026).

[Read the paper on Zenodo](https://zenodo.org/records/24839196)

## Formal Verification

A Lean 4 formalization is currently undergoing verification and will be added to this repository.

The release will include:

- Lean source files
- Theorem correspondence map
- Build and verification instructions
- Axiom audit
- Kernel replay results
- Computational certificates

## Research Directions

- Extremal additive combinatorics
- Progression-free sets
- Algebraic realization complexity
- Structural complexity collapse
- Hidden geometric and arithmetic complexity

## Citation

If you use results from this research, please cite the original publication linked above.

Mathematical feedback, independent verification, and research discussion are welcome.
