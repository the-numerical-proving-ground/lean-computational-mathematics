# Lean Computational Mathematics

Lean Computational Mathematics is a Lean 4 library for numerical analysis,
randomized linear algebra, high-dimensional probability, conservation laws,
finite volume methods, and optimization. It builds on Mathlib to formalize
algorithms and prove how rounding, perturbations, and random sampling affect
their results.

[Build and use](#build-and-use) · [Find an import](docs/LIBRARY_LOOKUP.md) · [Repository structure](#repository-structure) · [Library size](#library-size)

## Mathematical coverage

### How does summation order affect rounding error?

Summing 1,024 numbers from left to right exposes the first term to as many
as **1,023** rounding errors. In a balanced pairwise sum, each term passes
through **10** additions. This difference in depth appears in the proofs.

Let $u$ be the unit roundoff and $\gamma_k = ku/(1-ku)$ for $ku < 1$.
The [floating-point model](ComputationalMathematics/FloatingPoint/Model.lean)
assumes that adding a number to zero is exact. For $n \ge 1$ inputs, both
proofs bound the absolute difference between the computed and exact sums.

| Algorithm | Absolute error bound |
| --- | --- |
| [Left-to-right summation](ComputationalMathematics/Algorithms/Summation/Recursive/Core.lean#L221) | $\gamma_{n-1} \sum_i \lvert x_i \rvert$ |
| [Pairwise summation](ComputationalMathematics/Algorithms/Summation/Pairwise/Core.lean#L198) for $n = 2^r$ | $\gamma_r \sum_i \lvert x_i \rvert$ |

Use `#check` to see the two statements and their hypotheses in Lean.

```lean
import ComputationalMathematics.Algorithms.Summation.Pairwise.Core
import ComputationalMathematics.Algorithms.Summation.Recursive.Core

#check NumStability.recursiveSum_forward_error_bound
#check NumStability.pairwiseSum_forward_error_bound
```

### Selected results

| Area | What the library proves |
| --- | --- |
| Floating-point arithmetic | [Sterbenz's lemma](ComputationalMathematics/Analysis/FloatingPointArithmetic/ExactSubtraction.lean#L2015) gives exact round-to-even subtraction for representable $x,y$ with $y/2 \le x \le 2y$. |
| Polynomial evaluation | [Horner's method](ComputationalMathematics/Source/PolynomialEvaluation/Horner/Horner/Basic.lean#L1093) in rounded arithmetic evaluates a perturbed polynomial exactly. For degree $n$ and $2nu < 1$, each coefficient changes by at most $\gamma_{2n}$ times its magnitude. |
| Numerical linear algebra | For triangular factors with nonzero diagonals and $nu < 1$, [forward and back substitution](ComputationalMathematics/Algorithms/LinearSystems/Triangular/Combined.lean#L31) solve a nearby system exactly. Each entry of either factor changes by at most $\gamma_n$ times its magnitude. |
| Randomized linear algebra | For $0 < \varepsilon,\delta < 1$, [CountSketch](ComputationalMathematics/Algorithms/RandomizedLinearAlgebra/Preconditioning/CountSketch/OrthonormalEmbedding.lean#L209) with at least $(d^2+d)/(\varepsilon^2\delta)$ rows preserves all squared norms in a fixed $d$-dimensional subspace within a factor of $1 \pm \varepsilon$ with probability at least $1-\delta$. |
| Concentration of measure | [Gaussian concentration](ComputationalMathematics/Source/MeasureConcentration/GaussianSpace/GaussianConcentration/Contract.lean) gives a dimension-independent sub-Gaussian bound for a centered Lipschitz function of a standard Gaussian vector. |
| Random matrices | The [matrix Bernstein inequality](ComputationalMathematics/Source/RandomMatrices/MatrixConcentration/MatrixBernsteinInequality/Contract.lean) bounds the probability that the operator norm of a sum of independent, centered, bounded real symmetric random matrices exceeds a given threshold. |
| Random projections | The [Johnson–Lindenstrauss lemma](ComputationalMathematics/Source/RandomVectors/RandomProjections/JohnsonLindenstraussLemma/Contract.lean) shows that a suitably scaled, uniformly random orthogonal projection of rank $m \ge C\varepsilon^{-2}\log N$ preserves all pairwise distances among $N$ points within a factor of $1 \pm \varepsilon$ with high probability. |
| Conservation laws | For a real hyperbolic linear system, superposing waves along an eigenbasis gives a [self-similar Riemann solution](ComputationalMathematics/Source/ConservationLaws/RiemannProblems/LinearRiemannEigensolution.lean) that satisfies integral conservation on rectangles. |
| Finite volume methods | [Two-point diffusion fluxes](ComputationalMathematics/Source/FiniteVolume/Diffusion/DiffusionConservationTarget.lean) cancel across a shared face of two rectangular cells. For positive-speed advection with initial data $x^2$, the [Godunov scheme](ComputationalMathematics/Source/ConservationLaws/RiemannProblems/GodunovGlobalSharpness.lean#L81) has first-order cell-average error at fixed positive time and a fixed Courant number strictly between zero and one. |
| Optimization | [Positive semidefinite quadratic forms](ComputationalMathematics/Source/Optimization/Convexity/PSDQuadratic.lean) are convex. A [feasible local minimum is global](ComputationalMathematics/Source/Optimization/Convexity/LocalGlobalClarified.lean) when the feasible set is convex and the objective is convex on a domain containing it. |

The `Signature.lean` files give the full statements for
[Gaussian concentration](ComputationalMathematics/Source/MeasureConcentration/GaussianSpace/GaussianConcentration/Signature.lean),
[matrix Bernstein](ComputationalMathematics/Source/RandomMatrices/MatrixConcentration/MatrixBernsteinInequality/Signature.lean),
and [Johnson–Lindenstrauss](ComputationalMathematics/Source/RandomVectors/RandomProjections/JohnsonLindenstraussLemma/Signature.lean).

## Repository structure

Use `import ComputationalMathematics` for the [full library](ComputationalMathematics/All.lean)
or `import ComputationalMathematics.Core` for [rounding and error analysis](ComputationalMathematics/Core.lean).
To import a specific file, drop `.lean` from its path and replace each `/`
with a dot, as in the summation example above.

Most declarations live in the `NumStability` namespace. The Lake package name
is `numStability`.

| Location | What to look for |
| --- | --- |
| [FloatingPoint](ComputationalMathematics/FloatingPoint) and [Analysis](ComputationalMathematics/Analysis) | Arithmetic models, IEEE operations, forward and backward errors, matrix norms, conditioning, and perturbation bounds. |
| [Algorithms](ComputationalMathematics/Algorithms) | Exact and rounded algorithms, including summation, matrix factorizations (LU, QR, Cholesky), least squares, leverage-score sampling, sketching, and low-rank approximation. |
| [HDP](ComputationalMathematics/HDP) and [Geometry](ComputationalMathematics/Geometry) | High-dimensional probability, random vectors and matrices, covering and packing, coding, and geometric tools for concentration. |
| [Optimization](ComputationalMathematics/Optimization) | Convexity, discrete domains, and mathematical models of optimization problems. |
| [Source](ComputationalMathematics/Source) | Specialized results built on the reusable modules, including matrix powers, iterative refinement, Fourier methods, nonlinear solvers, wave propagation, and finite volume schemes. |
| [NumStabilityTest](NumStabilityTest) and [experiments](experiments) | Lean import and interface tests, plus separate Python and C experiments on floating-point arithmetic and summation. |
| [docs](docs) and [tools/architecture](tools/architecture) | Import guides, module placement rules, and checks for dependencies, proof placeholders, licensing, and links. |

The [library lookup](docs/LIBRARY_LOOKUP.md) lists subject-specific imports.
The [architecture guide](ARCHITECTURE.md) explains how the layers depend on
each other and where new results belong.

## Library size

At [`46f8ca2`](https://github.com/the-numerical-proving-ground/lean-computational-mathematics/tree/46f8ca21df895a52c0455048c16fbb88fe991834),
the library contains **52,736 theorem and lemma declarations**.

| Measure | Library | Tests |
| --- | ---: | ---: |
| Lean modules | 6,034 | 184 |
| Lines of Lean code | 1,583,911 | 1,480 |
| Total lines including comments and blanks | 4,351,932 | 2,276 |
| `theorem` declarations | 49,541 | 6 |
| `lemma` declarations | 3,195 | 0 |
| `def` declarations | 13,233 | 45 |
| `structure` declarations | 508 | 0 |
| `instance` declarations | 1,454 | 0 |

The counts cover `ComputationalMathematics` and `NumStabilityTest`, each
including its root file and import-only modules. Code lines exclude blank
and comment-only lines. We count explicit declarations, including private
helpers. Dependencies, tools, and compiler-generated declarations are excluded.

The [architecture checks](#verification-and-contribution) classified every
library module and found no import cycles or unresolved project imports.

<details>
<summary>Reproduce the counts from a clean checkout</summary>

Run this from the repository root with Python 3. It uses the architecture
scanner to remove Lean comments before counting declaration keywords.

```bash
python3 - <<'PY'
from collections import Counter
from pathlib import Path
import re
from tools.architecture.generate_baseline import remove_lean_comments

decl = re.compile(r"(?m)^[ \t]*(?:@\[[^\n]*?\][ \t]*)*"
                  r"(?:(?:public|private|protected|noncomputable|local)[ \t]+)*"
                  r"(theorem|lemma|def|structure|instance)\b")
for root in ("ComputationalMathematics", "NumStabilityTest"):
    files = [Path(root + ".lean"), *Path(root).rglob("*.lean")]
    counts = Counter()
    for path in files:
        source = path.read_text(encoding="utf-8-sig")
        code = remove_lean_comments(source)
        counts["lines"] += len(source.splitlines())
        counts["code"] += sum(bool(line.strip()) for line in code.splitlines())
        counts.update(decl.findall(code))
    print(root, len(files), dict(counts))
PY
```

</details>

## Build and use

Install Git and [elan](https://github.com/leanprover/elan), then run the
following commands.

```bash
git clone https://github.com/the-numerical-proving-ground/lean-computational-mathematics.git
cd lean-computational-mathematics
lake exe cache get
lake build ComputationalMathematics NumStabilityTest
lake test
```

The repository pins Lean 4.36.0 and Mathlib v4.36.0. The Lake manifest
also pins Batteries Recycling for the red-black tree modules.
[Lean toolchain](lean-toolchain) · [Lake configuration](lakefile.toml)

To use the library from another Lake package, add a dependency to your
`lakefile.toml` and replace `<commit-sha>` with the revision you want to pin.

```toml
[[require]]
name = "numStability"
git = "https://github.com/the-numerical-proving-ground/lean-computational-mathematics"
rev = "<commit-sha>"
```

## Verification and contribution

Run the source checks alongside the Lean build and tests.

```bash
python3 tools/architecture/check_layout.py
python3 tools/architecture/check_tiers.py
python3 tools/architecture/check_placeholders.py
python3 tools/architecture/check_provenance.py
python3 tools/architecture/check_links.py
python3 tools/architecture/generate_baseline.py --skip-declarations --strict-source \
  --output-dir benchmark-results/architecture --name source-check
```

The CI workflow also checks the reviewed compiler warnings and lint baselines.
[Architecture guide](ARCHITECTURE.md) · [CI workflow](.github/workflows/lean_action_ci.yml)

## License

The library is available under the MIT License. Files with third-party notices
use the licenses stated in those files.
[MIT License](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md)
