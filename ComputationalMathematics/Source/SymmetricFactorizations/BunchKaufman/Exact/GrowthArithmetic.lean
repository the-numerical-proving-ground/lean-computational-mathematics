import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.ActualSelector
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.Exact.Trace
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.Rounded.Execution
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.CompletePivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.PartialPivoting

/-!
# BunchKaufmanExactGrowthArithmetic

Canonical owner materialized from the reviewed route contract.
-/

/-
Copyright (c) 2026. Released under Apache 2.0.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.

# Exact-arithmetic completion for the literal Bunch--Kaufman producer

The rounded execution is also an exact execution when its floating-point
model has unit roundoff zero and every primitive is interpreted exactly.
This module proves that the total producer cannot take its explicit
two-by-two breakdown branch in that model.  The proof uses the nonsingularity
of the pivot selected by the algorithm, rather than assuming completion.
-/

namespace NumStability

/-- Exact real arithmetic, exposed through the same primitive interface as
the literal rounded producer. -/
noncomputable def bunchKaufmanExactArithmeticFP : FPModel :=
  FPModel.exactWithUnitRoundoff 0 (by norm_num)

/-- At an case-(4) stage, the exact-arithmetic GEPP kernel's
computed second pivot is nonzero.  This is derived from the selector's
nonsingular-pivot theorem and exact division by its nonzero first pivot. -/
theorem bunchKaufmanExactArithmetic_secondPivot_ne_zero {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4) :
    flSelectedTwoByTwoSecondPivot
      bunchKaufmanExactArithmeticFP (by omega) A ≠ 0 := by
  let i0 := firstIndex (show 0 < n + 2 by omega)
  let r := bunchKaufmanMaxRow (show 0 < n + 2 by omega) A
  have hcase := bunchKaufmanFirstBranch_spec
    (show 0 < n + 2 by omega) symmetricFactorBunchParlettAlpha A
  rw [hbranch] at hcase
  have hattain : |A r i0| =
      bunchKaufmanOmegaOne (show 0 < n + 2 by omega) A := by
    simpa [i0, r] using
      (bunchKaufmanMaxRow_attains_omegaOne
        (show 0 < n + 2 by omega) A hcase.1)
  have hpivot : A r i0 ≠ 0 := by
    intro hpivot0
    apply hcase.1
    rw [<- hattain, hpivot0, abs_zero]
  have hdet : A i0 i0 * A r r - A r i0 ^ 2 ≠ 0 := by
    simpa [i0, r] using
      (bunchKaufmanCase4_det_ne_zero
        (show 0 < n + 2 by omega) A hbranch)
  intro hsecond
  change A i0 r - A i0 i0 / A r i0 * A r r = 0 at hsecond
  rw [hA i0 r] at hsecond
  apply hdet
  field_simp [hpivot] at hsecond
  nlinarith

namespace RoundedBunchKaufmanPivotExecution

/-- Every literal execution in exact arithmetic completes: the explicit
breakdown constructor contradicts the exact selected-pivot lemma above. -/
theorem completed_exactArithmetic : forall {n : Nat}
    {A : RoundedBunchKaufmanMatrix n}
    (exec : RoundedBunchKaufmanPivotExecution
      bunchKaufmanExactArithmeticFP A), exec.Completed := by
  intro n A exec
  induction exec with
  | nil => trivial
  | noAction A hA hbranch tail ih => exact ih
  | case1 A hA hbranch tail ih => exact ih
  | case2 A hA hbranch tail ih => exact ih
  | case3 A hA hbranch tail ih => exact ih
  | case4 A hA hbranch hsecond tail ih => exact ih
  | case4Breakdown A hA hbranch hsecond =>
      exact (bunchKaufmanExactArithmetic_secondPivot_ne_zero
        A hA hbranch) hsecond

end RoundedBunchKaufmanPivotExecution

/-- Canonical, choice-fixed, literal producer in exact real
arithmetic. -/
noncomputable def exactArithmeticBunchKaufmanExecution {n : Nat}
    (A : RoundedBunchKaufmanMatrix n)
    (hA : IsSymmetricFiniteMatrix A) :
    RoundedBunchKaufmanPivotExecution
      bunchKaufmanExactArithmeticFP A :=
  roundedBunchKaufmanExecution
    bunchKaufmanExactArithmeticFP A hA

/-- The canonical exact-arithmetic producer always completes. -/
theorem exactArithmeticBunchKaufmanExecution_completed {n : Nat}
    (A : RoundedBunchKaufmanMatrix n)
    (hA : IsSymmetricFiniteMatrix A) :
    (exactArithmeticBunchKaufmanExecution A hA).Completed :=
  RoundedBunchKaufmanPivotExecution.completed_exactArithmetic _

end NumStability
