# Verification report

The clean build covered 444 Lean modules, including the import-only entry point. Lean returned transitive axiom reports for 3,102 named theorems, including 1,509 source-private proofs. Kernel replay accepted 10,047 distinct project constants and 17 additional generated theorem copies in 17 ordered blocks covering 444 modules. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`. [Build](logs/build.txt) · [Axiom inventory](logs/declarations.tsv) · [Kernel replay](logs/replay-20261212T005109Z/summary.txt)

Sixteen of the manuscript’s eighteen numbered statements have unconditional proofs. The full implication in Theorem 6.2 takes the Bloom–Sisask quantitative bound on progression-free sets as an argument. The near-quadratic lower construction, both limits and the saturation statements are unconditional. The three rate improvements in Remark 6.3 take the Raghavan estimate as an argument. [Mathematical dependencies](DEPENDENCY_AUDIT.md) · [Exact inputs](HiddenDegree/EntryRates.lean)

## Evidence

The compiler was the official Lean 4.24.0 toolchain on Windows. The local runner sets the executable search path for the workspace installation. A fresh Elan installation can use the [documented reproduction commands](README.md). The project includes the adapted simplex proof and its original license. [Compiler](logs/lean-version.txt) · [Lake](logs/lake-version.txt) · [Git](logs/git-version.txt) · [Provenance](THIRD_PARTY.md)

The clean package log records the command and exit code. The ordered object record contains exactly one SHA-256 per local module. The driver checks the source and script identities at both ends of verification. It rejects missing imports, unsupported tokens in mathematical sources, duplicate or missing reports, additional axioms, and missing replay modules. [Clean](logs/clean.txt) · [Initial identities](logs/clean-start.sha256) · [Ordered target hashes](logs/clean-targets.sha256) · [Build manifest](logs/clean-build.sha256) · [Verified inputs](logs/verified-inputs.sha256)

All 1,593 public proofs and 1,509 private proofs have individual axiom output. The private command resolves each qualified user-facing name to one internal theorem and invokes the same Lean command. Independent replay imports the pinned external libraries and previously checked prerequisites, then submits fresh logical constants to `Lean.Environment.replay`. A repeated theorem name requires matching types and universe parameters and an individual proof check. The driver validates imports, inventories, subprocess statuses and the source and object hashes before and after replay. [Commands](scripts/Axioms.lean) · [Raw output](logs/axioms.txt) · [Replay implementation](scripts/ReplayShard.lean) · [Driver output](logs/kernel-replay.txt)

## Mathematical audit

The clean build log contains 66 warnings. 19 report that the elaborator left a large power unreduced at its configured exponentiation threshold. The other 47 concern unused arguments, redundant tactics or simplification style. Every affected declaration passed elaboration and kernel replay. [Complete build log](logs/build.txt)

The base type has positive polynomial degree and real coefficients. Each fiber is a finite set of real roots. Root multiplicity enters the derivative charge. Realizability witnesses are required for degree minima, the zero cap has an empty feasible family, and the finite tables use exact maxima for parity columns and cumulative maxima for $D$. Admissibility fixes the initial height, end height and positivity restrictions. The continuous argument counts genuine local extrema and proves a single two-sided neighborhood for simultaneous events. [Fibers](HiddenDegree/PolynomialFibers.lean) · [Zero cap](HiddenDegree/EmptyCap.lean) · [Continuous events](HiddenDegree/ContinuousEventLevels.lean) · [Census definitions](HiddenDegree/ExactMaximum.lean)

The polynomial and walk models agree in both directions. The project proves the ordered critical-value existence theorem using a simplex fixed point, establishes the continuous turning-point minimum, and proves the routing and extremal coefficient results. The finite census gives $D(25)=103$ and $D(26)=108$. The first failure of the one-degree parity identity occurs at parameter 13. The checks include both cut extrema through radius 22, both figures, the 38 weak-order spectra through degree 8, the 258 nontrivial rooted prefixes at radius 7, and the exact families in Appendix A. [Correspondence](THEOREM_MAP.md)

For every $q≥2$ in the primitive count-five family, the minimum after adjoining five lies in the interval $[32q+1,64q+3]$. The original minimum is $11+16q^2+16q\,\mathbf{1}_{q\text{ odd}}$. The degree ratio tends to zero. [Exact degrees and bounds](HiddenDegree/PolynomialConsequences.lean) · [Excursions](HiddenDegree/ExcursionCosts.lean) · [Figure 2](HiddenDegree/FigureTwo.lean)

A separate literal comparison checked 96 numerical rows against the five supplied output files. The Lean proofs cover the underlying mathematical assertions, including universal bounds over feasible supports and unbounded legal walk lengths. The reference implementations supplied candidate data. Program execution, plotting code, visual styling, historical priority and open research questions lie outside the logical conclusions. [Reference index](logs/supplement-reference.tsv) · [Reference hashes](logs/supplement-reference-audit.txt) · [Executed comparison](logs/reference-comparison.txt)

The guarded Windows run scheduled Lean serially on a 12 GB computer. The highest recorded working set for an individual Lean process was 2,894,647,296 bytes (2.70 GiB). Peak private commit was 2,740,932,608 bytes. The lowest sampled available physical memory was 519,733,248 bytes. The guard recorded 0 interrupted process records. [Measurements](logs/windows-memory.tsv)

The chronological driver logs include each start, recovery and exit. [clean-driver-20261211T142107Z](logs/clean-driver-20261211T142107Z.txt)

## Input identities and audit totals

All five original manuscript and supplement files matched their recorded SHA-256 digests. The [input manifest](logs/manuscript-inputs.sha256) and [comparison record](logs/release-input-comparison.txt) identify the authoritative files. Mathlib was pinned to commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

Of the 3,102 named proofs, 20 use no axioms, 212 use only `propext`, 1,366 use `propext` and `Quot.sound`, and 1,504 use all three allowed foundational axioms. The two external rate inputs are recorded in the types of conditional theorems. The [unified theorem correspondence](logs/theorem-correspondence.tsv) distinguishes those assumptions from the transitive axiom inventory.
