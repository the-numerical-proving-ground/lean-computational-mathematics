/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.FiniteDimension
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerDimensionSpec
import Mathlib.Algebra.BigOperators.Fin

/-! # Tensor Power Dimension -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem tensorPowerDimension : Specifications.tensorPowerDimension.{u} := by
  intro H _ _ _ k _ T
  refine ⟨NumStability.finiteDimensional_piTensorProduct (fun _ : Fin k => H), ?_, ?_⟩
  · exact (NumStability.finrank_piTensorProduct (fun _ : Fin k => H)).trans
      (Fin.prod_const k (Module.finrank ℂ H))
  · intro A P
    have hP (x : Fin k → H) :
        P (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ (fun i => A (x i)) :=
      PiTensorProduct.map_tprod (fun _ : Fin k => A) x
    refine ⟨hP, fun Q hQ => ?_⟩
    apply PiTensorProduct.ext
    exact MultilinearMap.ext (fun x => (hQ x).trans (hP x).symm)

end NumStability.OperatorTheory
