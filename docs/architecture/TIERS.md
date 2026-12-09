# Executable tier inventory

[`tiers.json`](tiers.json) is the machine-readable classification used by the
architecture generator. Exact module rules take precedence over prefix rules.
The source audit reports classified import edges and treats every direct or
transitive path from `reusable` into `source` or `mixed` as forbidden. This
prevents aggregate, compatibility, internal, or not-yet-classified
intermediate modules from hiding a dependency inversion.

The inventory is complete. Since the R09/R10 integration, sustained after the
R0014/R0015 landing, classification coverage is 100% with 0 unclassified and 0
mixed modules. The generated baseline reports classification coverage together
with the unclassified queue; that queue is empty.

A zero forbidden-edge count is conclusive only when classification coverage is
100% and no `mixed` modules remain. That precondition now holds, so the strict
source audit's forbidden-edge count is conclusive for the
physical-source-target gate.

When a module is reviewed:

1. classify it by mathematical role, not pathname;
2. add the narrowest exact or prefix rule that does not misclassify siblings;
3. run the strict source audit;
4. resolve any new reusable-to-source edge or document why the proposed tier is
   wrong;
5. split mixed modules before claiming complete coverage.

`compatibility` is a transitional tier for old import-only paths, and
`aggregate` is used for umbrella entry points. Neither is a destination for new
mathematical declarations. `mixed` marks a reviewed module that still contains
more than one declaration tier; it is an explicit split queue, not a permanent
architecture category.

## Current inventory

The pre-identity baseline `718beac641a8094611dc249c3508a2f5415381a3`
classifies all 3,198 production modules: 1,355 source, 443 aggregate, 797
compatibility, 593 reusable, 5 internal and 5 upstream. Its source checks
found no unclassified or mixed modules. The approved identity map relocates
the 2,401 non-compatibility modules under `ComputationalMathematics` and
retains all 3,198 old imports as compatibility modules; those wrappers do not
add mathematical results.

Live canonical/compatibility counts and final validation outcomes are recorded
by [`tiers.json`](tiers.json) and the
[migration validation](../migrations/lean-computational-mathematics/validation.md).
The `ComputationalMathematics.Algorithms` direct-import ceilings are read
from `direct_import_ceilings` in
[`layout-exceptions.json`](layout-exceptions.json), with no relaxation of the
reviewed limits. The three
formerly declaration-bearing source parents (`Equation23`, `Equation25`, and
`Table01` under `ComputationalMathematics.Source.BlockFactorizations`) are now
declaration-free import umbrellas over their semantic children.

Because structural aggregates do not themselves own declarations,
`reusable_entrypoints` separately lists aggregates whose entire reachable
surface must obey the reusable-to-source dependency gate. This keeps structural
role and dependency semantics distinct. The Phase 11B1 reusable seeds include
`Analysis.Norms.Core` and the `Analysis.Asymptotics`, `Conditioning`,
`LinearOperators`, `MatrixNorms`, `OperatorNorms`, `SingularValues`, and
`VectorNorms` family umbrellas. Existing reusable seeds such as `Core`,
`FloatingPoint`, `FloatingPoint.IEEE`, `Analysis.Equidistribution`, and
`Analysis.LeadingDigits` remain import-only aggregates while still seeding the
transitive forbidden-edge audit. Phase 12A additionally seeds
`Analysis.FirstOrder`, `Algorithms.LinearSystems`,
`Algorithms.LinearSystems.LU`, and `Algorithms.LinearSystems.LU.BlockLU` so
that no structural layer can hide a reusable-to-source path.
