# Canonical module naming and layout

This document defines the target organization for Lean Computational Mathematics. It applies to
new and touched canonical modules immediately. Historical compatibility modules
are listed in [`COMPATIBILITY.md`](migrations/COMPATIBILITY-0.1.x.md). Other pre-migration debt
is grandfathered only when named in
[`layout-exceptions.json`](layout-exceptions.json); the layout check requires
the exact reviewed set to be updated whenever debt decreases and rejects any
unreviewed addition.

## Project identity and mathematical terminology

The project name describes the whole library. Preserve names that describe
stability as a mathematical subject, property or result. Do not globally replace `stability` or `stable`.
Package names, module roots and namespaces require an exact migration map and
an explicit compatibility policy; a repository rename alone does not decide
those interfaces. The [identity migration report](../migrations/lean-computational-mathematics/README.md)
records their current status.

Canonical modules use `ComputationalMathematics`. Authored declarations
continue to use their existing mathematical namespaces.

## Organizing principle

Group modules and results by mathematical subject and dependency.

```text
ComputationalMathematics/
  FloatingPoint/
    Format/
    IEEE/
    Rounding/
  Analysis/
    Error/
    Conditioning/
    Perturbation/
    LinearAlgebra/
    Probability/
  Algorithms/
    Arithmetic/
      DotProduct/
      Summation/
    PolynomialEvaluation/
    LinearSystems/
      Triangular/
      LU/
      Cholesky/
      SymmetricIndefinite/
      QR/
      LeastSquares/
      Underdetermined/
      IterativeRefinement/
    MatrixEquations/
      Sylvester/
    MatrixFunctions/
    Transforms/
    RandomizedLinearAlgebra/
    TestMatrices/
  Source/
    NumericalAnalysis.lean
    TriangularSolves/
    ProbabilityResults.lean
    Probability/
  Upstream/
    Mathlib/
```

The tree is a target pattern, not a request to create empty directories. Add a
directory when migrated modules need it.

## Module roles

Each production module has exactly one primary role in
[`tiers.json`](tiers.json):

- `reusable`: source-independent definitions, algorithms, and theorems;
- `source`: specialized mathematical results that use the reusable library;
- `internal`: unsupported proof support owned by a nearby family;
- `upstream`: copied or adapted external code with preserved provenance;
- `aggregate`: a documented import-only entry point;
- `compatibility`: a documented import-only historical path;
- `mixed`: a temporary reviewed split queue, never a final role.

Reusable modules must not directly or transitively import source modules.

## Reusable names

1. Use UpperCamelCase Lean module components.
2. Name modules for mathematical concepts or algorithmic roles.
3. Use descriptive mathematical names for paths and declarations.
4. Do not use proof-progress words in canonical public paths, including
   `Actual`, `Bridge`, `Closure`, `Endpoint`, `Operational`, `Prose`,
   `Remaining`, generic `Source`, `Support`, and `Whole`.
5. Use no underscores in canonical filenames.
6. Use the established acronym allowlist: `IEEE`, `LU`, `QR`, `FFT`, `SVD`,
   `FMA`, `SPD`, `PSD`, `MGS`, and `LSQR`. Spell out project-local abbreviations
   unless this document is amended to standardize them.

When a banned word names a genuine mathematical concept, document the exception
in the module docstring and architecture review. Otherwise choose a semantic
name or place unsupported scaffolding in an `Internal/` directory below its
closest owner.

## Specialized result names

Use the same mathematical naming conventions for specialized results. Organize
larger developments around the algorithm, hypothesis, or conclusion they
study. An import-only umbrella can collect related results in a family. Arrange
declarations so that each proof can access its dependencies.

## Families and umbrellas

A single cohesive topic may remain a leaf file. Use a directory when a family
has multiple implementations, semantic stages, or independently useful
subtopics.

If `Foo.lean` and `Foo/` coexist, `Foo.lean` must:

- contain a module docstring explaining the family and its completeness
  contract;
- import supported canonical children with sorted, unique imports;
- contain no declarations;
- avoid compatibility and `Internal` imports unless its contract explicitly
  includes them.

Top-level entry points import family umbrellas and standalone subjects. CI verifies advertised
reachability.

Do not create `Basic`, `Defs`, `Lemmas`, or `Internal` modules merely for visual
symmetry. Every boundary needs a mathematical or dependency rationale.

## Documentation

Every canonical declaration-bearing module has a `/-! ... -/` module docstring
covering:

- its architectural role and mathematical scope;
- principal public declarations;
- important implementation boundaries and applicable upstream notices.

Keep root community files conventional: `README.md`,
`LICENSE`, `CHANGELOG.md`, and `CITATION.cff`. Below `docs/`, use descriptive
lowercase paths, archive superseded dated audits, and avoid filenames named for
temporary tools or contributors.

## Compatibility

Old paths remain import-only wrappers until a declared breaking release. They
retain historical spelling and are not examples for new modules. A wrapper must
appear in the compatibility and tier manifests and have an isolated old-only
import test.

Declaration renames are separate API changes and are not performed merely
because a module moves.
