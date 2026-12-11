import ComputationalMathematics.HDP.Matrix.RealSpectral.FunctionalCalculus

/-!
# Reversal of positive semidefinite order under inversion

An invertible positive semidefinite real matrix is positive definite. Every
matrix above it is therefore invertible, and taking inverses reverses the order.
The proof writes the difference of inverses as a sum of two positive
semidefinite congruences, without a common eigenbasis or a commutation hypothesis.
-/

noncomputable section
open scoped MatrixOrder
namespace NumStability.HDP.Matrix.RealSpectral

/-- If an invertible positive semidefinite matrix lies below another matrix,
then the upper matrix is invertible and the inverses have reversed PSD order. -/
theorem isUnit_and_inverse_order_of_rawLE {n : ℕ} {X Y : RealMatrix n}
    (hX : RawPSD X) (hXY : RawLE X Y) (hu : IsUnit X) :
    IsUnit Y ∧ RawLE (Y⁻¹) (X⁻¹) := by
  have hx := (rawPSD_iff_posSemidef X).1 hX
  have hd := (rawPSD_iff_posSemidef (Y-X)).1 hXY
  have hxp : X.PosDef := hx.posDef_iff_isUnit.mpr hu
  have hyp : Y.PosDef := by
    have h := hxp.add_posSemidef hd
    exact (show X + (Y-X) = Y by abel) ▸ h
  have hyu : IsUnit Y := hyp.isUnit
  have hxd : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hu
  have hyd : IsUnit Y.det := Y.isUnit_iff_isUnit_det.mp hyu
  have ha := hx.conjTranspose_mul_mul_same (X⁻¹-Y⁻¹)
  have hb := hd.conjTranspose_mul_mul_same Y⁻¹
  have hs : Matrix.conjTranspose (X⁻¹-Y⁻¹) = X⁻¹-Y⁻¹ :=
    (hx.inv.isHermitian.sub hyp.posSemidef.inv.isHermitian).eq
  have hsi : Matrix.conjTranspose (Y⁻¹) = Y⁻¹ := hyp.posSemidef.inv.isHermitian.eq
  rw [hs] at ha
  rw [hsi] at hb
  refine ⟨hyu, (rawPSD_iff_posSemidef _).2 ?_⟩
  have heq : (X⁻¹-Y⁻¹)*X*(X⁻¹-Y⁻¹) + Y⁻¹*(Y-X)*Y⁻¹ = X⁻¹-Y⁻¹ := by
    simp only [sub_mul, mul_sub, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left X _ hxd,
      Matrix.mul_nonsing_inv X hxd, Matrix.mul_nonsing_inv Y hyd,
      Matrix.mul_one]
    abel
  rw [← heq]
  exact ha.add hb
end NumStability.HDP.Matrix.RealSpectral
