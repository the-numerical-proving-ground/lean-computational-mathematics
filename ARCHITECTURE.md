# Lean Computational Mathematics architecture

`ComputationalMathematics` is the module root. The Lake package is
`numStability`, the test root is `NumStabilityTest`, and authored declarations
generally use the `NumStability` namespace.

## Module roles

The [tier inventory](docs/architecture/TIERS.md) classifies production modules.
Reusable foundations and algorithms support specialized results under
`ComputationalMathematics.Source`. Internal modules contain proof support, and
upstream modules preserve the applicable third-party notices. Aggregate modules
provide documented import entry points. The test library and experiments
exercise the mathematical and computational interfaces.

## Dependency direction

Definitions and exact specifications support reusable algorithms and error
analysis. Those reusable modules support specialized developments. Tests can
use either layer. Production modules must never import test or generated audit
artifacts. Exact algorithm specifications must not import their rounded-error
analyses.

## Entry points

- `ComputationalMathematics` and `ComputationalMathematics.All` expose the complete library.
- `ComputationalMathematics.Core` provides the reusable rounding and error foundations.
- `ComputationalMathematics.Algorithms` and `ComputationalMathematics.Analysis`
  expose their respective subject families.
- `ComputationalMathematics.Source` exposes the specialized mathematical developments.

The [library lookup](docs/LIBRARY_LOOKUP.md) lists narrower imports by subject.

## Placement rules

Place definitions with the mathematical concepts they describe. Give new
theorems descriptive names, and put shared lemmas in the closest common owner.
Order dependencies so that each definition or theorem is available when its
consumers elaborate. Group related results by mathematical subject.

Keep imports precise and alphabetized within their import groups. Each umbrella
contains imports and a module docstring explaining its scope. Split files where
the mathematical responsibilities or dependencies justify a boundary.

## Evidence and quality gates

The architecture checks track the import graph, enforce tier boundaries and
verify supported entry points. Lean CI builds the library and tests and checks
the reviewed warning and lint baselines. Review changes to public imports and
declarations under the [naming and compatibility guidance](docs/architecture/NAMING.md).

The [contribution checks](README.md#verification-and-contribution) cover local
validation. The [provenance policy](docs/architecture/PROVENANCE.md) governs
licensing and upstream notices.
