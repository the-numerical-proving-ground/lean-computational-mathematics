/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.WedgeUnitSpec
import ComputationalMathematics.Analysis.InnerProductSpace.AlternatingTensors
import ComputationalMathematics.Analysis.InnerProductSpace.TensorGramDeterminants

/-! # Wedge Unit -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.OperatorTheory

theorem wedgeUnit : Specifications.wedgeUnit.{u} := by
  intro H _ _ _ k hk x
  let : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
    PiTensorProduct.productNormedAddCommGroup
  let : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
    PiTensorProduct.productSeminormedAddCommGroup
  let : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
    PiTensorProduct.productInnerProductSpace
  let : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
    PiTensorProduct.productNormedSpace
  intro hx
  simpa only [Specifications.normalizedWedge, Specifications.wedgeCoefficient,
    Fintype.card_fin, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, Function.comp_def, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℂ] using PiTensorProduct.norm_normalized_alternatization_tprod hx

end NumStability.OperatorTheory
