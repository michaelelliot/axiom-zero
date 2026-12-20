# When one power identity forces addition on a torus

Research code and verification record · 20 December 2026

Start with [Verified.lean](Torus/Verified.lean) for the theorem or [verification.log](verification.log) for the transcript. The [companion note](paper/Torus-Verification.pdf) compares the formal and informal proofs. Its [LaTeX source](paper/Torus-Verification.tex) is included.

## What is proved

Let the underlying space be a nonempty finite product of circles of period 1, indexed by a finite type of cardinality n ≥ 1. For a continuous binary operation F and one integer m ≥ 2, write Lₓ(y) = F(x,y) and D(x) = Lₓ iterated m−1 times on x. The hypothesis equates L at D(x) to the m-fold iterate of Lₓ at every x.

The main equivalence in `TorusProof.Winding.torus_rigidity` says that the degree of D exceeds m^(n−1) precisely when a homeomorphism homotopic to the identity changes F into ordinary addition. There are no hidden assumptions about division, existence of a unit, differentiability, compact transformation groups, dense orbits, or fixed points in that theorem. Inspect the expanded statement in the transcript. Auxiliary results earlier in the dependency graph take further hypotheses, all supplied for this theorem.

## Automated verification

The [Lean proofs workflow](.github/workflows/lean.yml) runs on pushes and pull requests. To start a fresh check, open [Actions → Lean proofs](https://github.com/michaelelliot/axiom-zero/actions/workflows/lean.yml) and select **Run workflow**.

Each run builds the `Torus` import graph from source with the pinned toolchain and checks that every Lean file under `Torus/` was included. It runs `Audit.lean` against the new build, then uses Lean’s bundled `leanchecker` to replay the compiled project declarations. The run summary reports the audit counts. Open the replay step to see each module.

## Recheck on macOS or Linux

Prerequisites are Git, [elan](https://github.com/leanprover/elan) with its Lean and Lake commands on your PATH, internet access for the first build and space for Mathlib. The independent source rebuild also needs Python 3.9 or later and uses its standard library. Run the following commands from a fresh checkout.

```sh
shasum -a 256 -c SHA256SUMS
lake env lean --version
lake exe cache get
lake build +Torus
lake env lean -DwarningAsError=true Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Torus
```

The toolchain file selects Lean 4.35.0-rc3. The cache command fetches precompiled Mathlib artifacts and may be skipped at the cost of a larger source build. Keep the supplied manifest and toolchain. Updating them changes the experiment. If the cache is unavailable, the dependencies must be built from source. Commands above describe the public Git-based build path.

For an optional source rebuild that ignores the Torus project's existing compiled modules, run

```sh
RECHECK_JOBS=2 lake env python3 recheck.py
```

The script sorts local modules by their imports, compiles them into an empty temporary directory and runs the audit against that directory. Reduce the job count to 1 on a memory-constrained machine. The final line for this release should read

```text
PASS. Scanned 1057 declarations from 45 project modules. All 891 theorem declarations (including generated lemmas) passed the axiom allowlist.
```

The supplied transcript is from a clean project rebuild on x86-64 Linux, with the dependencies already staged at their pinned revisions. A local Lake package-path override pointed to those dependencies in place of a fresh Git download. The override is machine-specific and is omitted. The compiler, source check and audit ran here. The fresh-network macOS setup was not exercised. The repository holds source and pins, and requires the external libraries.

## Audit boundaries

[Audit.lean](Audit.lean) prints definitions and selected signatures, prints the axiom dependencies of the principal results, rejects project axiom declarations and walks every theorem declaration in imported Torus modules using Lean's transitive axiom collector. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. This excludes proofs using `sorryAx`. The count includes private theorems, compiler-generated lemmas and lemmas of the adapted fixed point proof. It does not measure originality or count published results.

The checker verifies the propositions as written with the standard Lean kernel and its imported libraries. No separate kernel implementation was run. Review the definitions and theorem statements when comparing to informal mathematics. The argument for the main result differs from the paper, especially at the step establishing conjugacy. Degree means the determinant of the winding matrix. The project proves lift existence and independence and does not identify this definition with top singular homology. Regularity means finite C^r with r ≥ 1 in lifted coordinates. The manifold-atlas equivalence and an analytic regularity theorem for the trigonometric example are outside the check.

## Source map

| Subject | File and starting declaration |
| --- | --- |
| Main theorem, maximal degree, homotopy and unital case | [Verified](Torus/Verified.lean) · `torus_rigidity`, `torus_max_degree_iff`, `torus_homotopy_iff`, `torus_unital` |
| Lifts and spectrum | [Homology](Torus/Homology.lean) · `diagonal_degree_spectrum` |
| Boundary and all intermediate degrees | [Sharpness](Torus/Sharpness.lean) · `sharp_threshold`, `mixed_degree`, `zero_degree` |
| Periodic approximation and uniform control of powers | [Periodic](Torus/Periodic.lean) · `periodic_drift` and [Compact](Torus/Compact.lean) · `compact_drift` |
| From a semiconjugacy to a homeomorphism | [Section](Torus/Section.lean) · `homeo_of_section` |
| One dense orbit in a Hausdorff space | [Separate](Torus/Separate.lean) · `dense_diagonal_separate`, `dense_diagonal_compact` |
| Realization and exact count | [Verified](Torus/Verified.lean) · `torus_realization`, `torus_count_of_realizable` and [DenseLaw](Torus/DenseLaw.lean) · `torus_exact_count` |
| Uniform error and existence test | [Limit](Torus/Limit.lean) · `scalingLimit_bound`, `scalingLimit_diagnostic` |
| Smooth conjugacy | [Smooth](Torus/Smooth.lean) · `smooth_rigidity` |
| Circle test without a degree hypothesis | [Free](Torus/Free.lean) · `circle_free_power_iff` |
| Projective number line | [Homogeneous](Torus/Homogeneous.lean) · `tangent_diagonal_forces_law` and [RationalDegree](Torus/RationalDegree.lean) · `rational_rows_unique` |
| Separation from power associativity | [Counterexample](Torus/Counterexample.lean) · `exponent_criterion`, `eight_element_example` |

## Proof dependencies and credit

The exact Git revisions are in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json).

- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/1a547d8a48a8fa7877d2decb69d7294723bb0187) supplies the foundational mathematical library.
- [HSFormal](https://github.com/adbrw/HS_proof/tree/5dee3407a627f35a2cdeb0a34ac9e0f1ee98f862/HSFormal/Newman) supplies the prime-order Newman theorem.
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/c7af81f021f76fa11afcd61c894e5fc861ab6e78/TauCeti/RepresentationTheory/Compact) supplies the compact group representation results used for separation by continuous characters.
- Three modules ported from [harfe's cubical fixed point proof](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838) are included under the original [MIT license](Torus/Harfe/LICENSE). See the [adaptation notes](Torus/Harfe/README.md).

For literature evidence, see sections 5, 6, 9 and 10 of the [companion note](paper/Torus-Verification.pdf). Mathematical verification and priority are independent questions.
