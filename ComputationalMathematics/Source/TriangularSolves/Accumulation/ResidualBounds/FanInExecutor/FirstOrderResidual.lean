-- ComputationalMathematics/Source/TriangularSolves/Accumulation/ResidualBounds/FanInExecutor/FirstOrderResidual.lean
--
-- Documented declaration-free bridge module delivered by reorganization wave R03
-- (phase branch B0005, projection P0005) under the reviewed fanIn7 private-closure
-- repair recorded in reviews/R03-route-amendment.md.
--
-- The pre-activation route split the related development
-- between this module and the destination, but the owner's private helper
-- `fanIn7AbsApply_nonneg` is used by BOTH of its public theorems, and a Lean
-- private declaration is module-scoped, so that split could not compile. The amended
-- route delivers the indivisible three-declaration component at the
-- destination; this module remains so the frozen R0005 consumer postimages and the
-- historical wrapper, which import it, keep resolving with an identical surface.

import ComputationalMathematics.Source.TriangularSolves.Accumulation.AsymptoticBounds.FanInExecutor.FirstOrderForwardError

/-!
# FirstOrderResidual (declaration-free bridge)

The first-order residual theorem
`NumStability.fanIn7Executor_residual_family_firstOrder` lives at
`ComputationalMathematics.Source.TriangularSolves.Accumulation.AsymptoticBounds.FanInExecutor.FirstOrderForwardError`
together with the theorem and their shared private helper, per the
reviewed R03 route amendment. This module re-exports that destination.
-/
