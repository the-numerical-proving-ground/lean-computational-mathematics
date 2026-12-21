# Lean Computational Mathematics

Lean Computational Mathematics is a Lean 4 library for numerical analysis,
randomized linear algebra, high-dimensional probability, conservation laws,
finite volume methods, and optimization. It builds on Mathlib to formalize
algorithms and prove how rounding, perturbations, and random sampling affect
their results.

[Build and use](#build-and-use) · [Find an import](docs/LIBRARY_LOOKUP.md) · [Repository structure](#repository-structure) · [Library size](#library-size)

## Repository structure

Use `import ComputationalMathematics` for the [full library](ComputationalMathematics/All.lean)
or `import ComputationalMathematics.Core` for [rounding and error analysis](ComputationalMathematics/Core.lean).
To import a specific file, drop `.lean` from its path and replace each `/`
with a dot.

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
