/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: Yuyang Zhao
-/
/-
Adapted from mathlib4 PR #28013
https://github.com/leanprover-community/mathlib4/pull/28013
at commit 5abb7c68488b527e4d7ecf5d7bbe085db8d2a388, with the original
Apache-2.0 notice above.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval

/-! # Symmetric polynomial evaluation over the roots of a polynomial

Re-export Mathlib's evaluation API and preserve the existing root-count form
of the base-ring membership theorem.
-/

public section

open scoped Polynomial

namespace Polynomial

/-- A scaled sum of evaluations at the roots belongs to the base ring. -/
theorem sum_map_aroots_aeval_mem_range_algebraMap {R A : Type*}
    [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
    (p : R[X]) (k : R) (e : ℕ) (q : R[X]) (hk : p.leadingCoeff ∣ k) (he : q.natDegree ≤ e)
    (inj : Function.Injective (algebraMap R A))
    (card_aroots : (p.aroots A).card = p.natDegree) :
    k ^ e • ((p.aroots A).map (q.aeval ·)).sum ∈ Set.range (algebraMap R A) := by
  apply pow_smul_sum_map_aroots_aeval_mem_range_algebraMap p q k e hk he
  rw [splits_iff_card_roots, ← aroots_def, natDegree_map_eq_of_injective inj]
  exact card_aroots

end Polynomial
