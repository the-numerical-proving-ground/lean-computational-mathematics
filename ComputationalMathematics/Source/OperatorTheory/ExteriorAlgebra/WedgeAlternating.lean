/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.WedgeAlternatingSpec
import Mathlib.LinearAlgebra.Alternating.Basic

/-! # Wedge Alternating -/

set_option autoImplicit false
universe u
namespace NumStability.OperatorTheory

theorem wedgeAlternating : Specifications.wedgeAlternating.{u} := by
  intro H _ _ _ k hk x
  let a : AlternatingMap ℂ H (PiTensorProduct ℂ (fun _ : Fin k => H)) (Fin k) :=
    Specifications.wedgeCoefficient k • MultilinearMap.alternatization (PiTensorProduct.tprod ℂ)
  have hw (z : Fin k → H) : Specifications.normalizedWedge k hk z = a z := by
    change Specifications.normalizedWedge k hk z = Specifications.wedgeCoefficient k •
      MultilinearMap.alternatization (PiTensorProduct.tprod ℂ) z
    simp only [Specifications.normalizedWedge, MultilinearMap.alternatization_apply,
      MultilinearMap.domDomCongr_apply, Units.smul_def,
      ← Int.cast_smul_eq_zsmul ℂ]
  constructor
  · intro i j hij
    rw [hw, hw]
    exact a.map_swap x hij
  · rintro ⟨i, j, hij, heq⟩
    rw [hw]
    exact a.map_eq_zero_of_eq x heq hij

end NumStability.OperatorTheory
