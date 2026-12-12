# Hidden Degree in Real Polynomial Solution Spectra

Lean formalization of Eric C. Thompson’s supplied December 2026 manuscript.

Sixteen of the manuscript’s eighteen numbered statements have unconditional proofs. The full implication in Theorem 6.2 takes the Bloom–Sisask quantitative bound on progression-free sets as an argument. The near-quadratic lower construction, both limits and the saturation statements are unconditional. The three rate improvements in Remark 6.3 take the Raghavan estimate as an argument. [Mathematical dependencies](DEPENDENCY_AUDIT.md) · [Exact inputs](HiddenDegree/EntryRates.lean)

The clean build covered 444 Lean modules, including the import-only entry point. Lean returned transitive axiom reports for 3,102 named theorems, including 1,509 source-private proofs. Kernel replay accepted 10,047 distinct project constants and 17 additional generated theorem copies in 17 ordered blocks covering 444 modules. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`. [Build](logs/build.txt) · [Axiom inventory](logs/declarations.tsv) · [Kernel replay](logs/replay-20261212T005109Z/summary.txt)

The polynomial and walk models agree in both directions. The project proves the ordered critical-value existence theorem using a simplex fixed point, establishes the continuous turning-point minimum, and proves the routing and extremal coefficient results. The finite census gives $D(25)=103$ and $D(26)=108$. The first failure of the one-degree parity identity occurs at parameter 13. The checks include both cut extrema through radius 22, both figures, the 38 weak-order spectra through degree 8, the 258 nontrivial rooted prefixes at radius 7, and the exact families in Appendix A. [Correspondence](THEOREM_MAP.md)

For every $q≥2$ in the primitive count-five family, the minimum after adjoining five lies in the interval $[32q+1,64q+3]$. The original minimum is $11+16q^2+16q\,\mathbf{1}_{q\text{ odd}}$. The degree ratio tends to zero. [Exact degrees and bounds](HiddenDegree/PolynomialConsequences.lean) · [Excursions](HiddenDegree/ExcursionCosts.lean) · [Figure 2](HiddenDegree/FigureTwo.lean)

## Reproduce the verification

Install Python 3.9 or newer, Git and Elan. Extract the archive in a short path and open a terminal in the directory containing `lakefile.toml`. Keep a separate extraction for the original signed-off logs, because repeating the verification writes new logs. The pinned toolchain and Lake manifest select the exact compiler and library commits.

```text
lean --version
lake exe cache get
```

For Windows with 12 GB of RAM use the guarded verification driver.

```text
python scripts/windows_verify.py --replay-block-mib 360
```

On other platforms use the serial driver directly.

```text
python3 scripts/verify.py --replay-block-mib 360
```

The driver cleans the local package, checks that its old objects are gone, builds each dependency in order, checks the default target with Lake, then executes `lake build`. It checks each named proof with `#print axioms` and replays the logical declarations in independent Lean processes. The block size sets a target volume of project objects. Individual large objects can occupy their own block.

If interrupted during the build, repeat the command with `--resume-clean`. The script authenticates the clean log, source files, toolchain pins, verification scripts and hashes of the completed prefix. After the clean build, `--audit-only` repeats the audits on the recorded objects. For interrupted block replay add `--audit-only --resume-replay logs/replay-TIMESTAMP`, using the interrupted directory name and the original block-size setting.

To reproduce the literal comparison, supply the original computational certificate archive as a separate input.

```text
python scripts/compare_reference.py ../Hidden_Degree_in_Real_Polynomial_Solution_Spectra_Computational_Certificates.zip
```

The complete Lean certificate data and all proof scripts are already present in the source distribution. [Numerical index](logs/supplement-reference.tsv) · [Axiom commands](scripts/Axioms.lean) · [Toolchain](lean-toolchain) · [Pinned revisions](lake-manifest.json) · [Third-party proofs](THIRD_PARTY.md)

[Verification report](VERIFICATION_REPORT.md) · [Supplementary report](SUPPLEMENTARY_REPORT.md) · [Memory report](MEMORY_REPORT.md)

## Verify the archive

Before rebuilding, run `python release/repack.py` in the extracted project to check every archived member against SHA256SUMS. Run `python release/repack.py --output ../repacked.zip` to produce a new archive from those verified bytes. This command refuses to overwrite a file. Identical compression libraries reproduce the same ZIP bytes. Independent Lean runs can have different elapsed times and local paths in their logs.

[Unified theorem correspondence](logs/theorem-correspondence.tsv) · [Original input digests](logs/manuscript-inputs.sha256)
