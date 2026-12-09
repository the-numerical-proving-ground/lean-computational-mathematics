# Lean Computational Mathematics

Lean 4 library for numerical analysis, finite volume methods, probability, and
optimization. It defines exact and rounded computations and proves bounds for
their errors, conditioning, and convergence.

## Mathematical coverage

| Area | Selected results | Entry point |
| --- | --- | --- |
| Floating-point arithmetic | Formats, rounding, relative error models, and standard error bounds | `ComputationalMathematics.FloatingPoint` |
| Numerical linear algebra | Matrix norms, conditioning, perturbation bounds, factorizations, and linear and least-squares solves | `ComputationalMathematics.Algorithms.LinearSystems` |
| Numerical analysis | Summation, polynomial evaluation, matrix powers, iterative refinement, Fourier methods, and nonlinear solvers | `ComputationalMathematics.Source.NumericalAnalysis` |
| Randomized linear algebra | Leverage-score sampling, subspace embeddings, sketching, and low-rank approximation | `ComputationalMathematics.Algorithms.RandomizedLinearAlgebra` |
| Probability and geometry | Concentration, random vectors and matrices, covering and packing, and coding | `ComputationalMathematics.HDP` |
| Conservation laws | Characteristics, Riemann solutions, wave propagation, and fluxes | `ComputationalMathematics.Source.ConservationLaws` |
| Finite volumes | Mesh geometry, discrete flux balances, and finite volume constructions | `ComputationalMathematics.Source.FiniteVolume` |
| Optimization | Convexity, optimality, and continuous and discrete problem models | `ComputationalMathematics.Source.Optimization` |

Import `ComputationalMathematics` for the full library or
`ComputationalMathematics.Core` for the rounding and error foundations.
See the [library lookup](docs/LIBRARY_LOOKUP.md) for narrower imports.

## Library size

| Measure | Count |
| --- | ---: |
| Production Lean modules | 5,067 |
| Test Lean modules | 184 |
| Production modules classified by architectural role | 5,067 |
| Unresolved project imports | 0 |

The strict source scan counts production modules, including import-only entry
points. The test count includes `NumStabilityTest.lean`.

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

For example, import recursive summation to access its forward-error bound.

```lean
import ComputationalMathematics.Algorithms.Summation.Recursive.Core

#check NumStability.recursiveSum_forward_error_bound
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
