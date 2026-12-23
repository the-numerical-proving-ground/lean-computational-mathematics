/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.PositiveContractionSpec
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Positive Contraction -/

set_option autoImplicit false

namespace NumStability.OperatorTheory

theorem positiveContraction : Specifications.positiveContraction := by
  intro H _ _ _ A hA
  let := FiniteDimensional.completeSpace ℂ H
  have hnonneg : 0 ≤ A.toContinuousLinearMap :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((LinearMap.isPositive_toContinuousLinearMap_iff A).mpr hA)
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg A.toContinuousLinearMap hnonneg).trans
    ContinuousLinearMap.coe_le_coe_iff.symm

end NumStability.OperatorTheory
