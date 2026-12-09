# Third-party notices

This file records attribution for code adapted or backported from other
projects. It does not replace the applicable license texts.

The files listed below carry Apache-2.0 notices. The Apache License,
Version 2.0 is available at
[`LICENSES/Apache-2.0.txt`](LICENSES/Apache-2.0.txt).

## mathlib4: Lindemann–Weierstrass development

`ComputationalMathematics/Upstream/Lindemann/AlgebraicPart.lean` is adapted from
mathlib4 PR #28013 at commit `30beed1f8df8513bf7a53bcfc4c093162ea038b4`.

The following files trace their adaptations to commit
`5abb7c68488b527e4d7ecf5d7bbe085db8d2a388` of the same PR:

- `ComputationalMathematics/Upstream/Lindemann/Basic.lean`
- `ComputationalMathematics/Upstream/Lindemann/FinsuppQuotient.lean`
- `ComputationalMathematics/Upstream/Lindemann/SymmetricEval.lean`

They retain:

> Copyright (c) 2022 Yuyang Zhao. All rights reserved.
> Authors: Yuyang Zhao

Upstream: <https://github.com/leanprover-community/mathlib4/pull/28013>

## mathlib4: monoid-algebra compatibility API

`ComputationalMathematics/Upstream/Lindemann/MonoidAlgebraCompat.lean` originally
backported APIs from the PRs below. With Mathlib 4.36 it re-exports the upstream
API and retains a coefficient-domain compatibility lemma.

- mathlib4 PR #36762,
  <https://github.com/leanprover-community/mathlib4/pull/36762>,
  commit `cbdf82d6b083de3a961936dbea002185060b46c3`;
- mathlib4 PR #37797,
  <https://github.com/leanprover-community/mathlib4/pull/37797>,
  commit `d8255d64167683fc82500473c77d08285b6804ed`.

It retains:

> Copyright (c) 2017 Johannes Hölzl. All rights reserved.
> Authors: Johannes Hölzl, Yury Kudryashov, Kim Morrison

## Mathlib implicit function compatibility

`ComputationalMathematics/Source/NonlinearSolvers/Newton.lean` adapts the
`IsContDiffImplicitAt` record from the [Mathlib implicit function interface](https://github.com/leanprover-community/mathlib4/blob/e8ea1afc32790ce1d4e1a4e45cc412ba9388716b/Mathlib/Analysis/Calculus/ImplicitContDiff.lean).
It retains Winston Yin's Apache 2.0 notice.
