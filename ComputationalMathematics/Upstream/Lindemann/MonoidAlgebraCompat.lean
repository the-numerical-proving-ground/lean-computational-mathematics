/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: Johannes Hölzl, Yury Kudryashov, Kim Morrison
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.TransferInstance
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Compatibility surface for the Lindemann–Weierstrass development

Mathlib supplies the coefficient and automorphism operations used by this
development. Keep the module as a public entry point for existing imports.
-/

public section

namespace MonoidAlgebra

variable {R M N : Type*} [Semiring R]

@[to_additive]
theorem ofCoeff_mapDomain (f : M → N) (x : M →₀ R) :
    ofCoeff (Finsupp.mapDomain f x) = mapDomain f (ofCoeff x) := rfl

end MonoidAlgebra
