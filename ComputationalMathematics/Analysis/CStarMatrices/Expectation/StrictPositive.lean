import ComputationalMathematics.Analysis.CStarMatrices.FiniteMatrixAlgebra.StrictPositivity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Strictly positive matrix expectations

An integrable almost everywhere positive definite matrix variable has a
positive definite expectation on every probability space. Fixed-vector real
quadratic forms commute with the expectation; no uniform lower eigenvalue
bound or atom in the probability law is needed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Matrix
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace NumStability.CStarMatrixExpectation

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- The Borel measurable structure on complex C⋆-matrices. -/
local instance cstarMeasurableSpace : MeasurableSpace (CStarMatrix ι ι ℂ) := borel _
local instance cstarBorelSpace : BorelSpace (CStarMatrix ι ι ℂ) := ⟨rfl⟩


/-- Complex C⋆-matrices as a normed algebra over `ℚ`, by restriction of scalars from `ℂ`. -/
local instance cstarRatNormedAlgebra : NormedAlgebra ℚ (CStarMatrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _
local instance cstarContinuousStar : ContinuousStar (CStarMatrix ι ι ℂ) := by
  change ContinuousStar (Matrix ι ι ℂ)
  infer_instance


noncomputable local instance matrixFiniteDimensionalComplex :
    FiniteDimensional ℂ (CStarMatrix ι ι ℂ) :=
  FiniteDimensional.of_injective
    (CStarMatrix.ofMatrixL.symm.toLinearMap : CStarMatrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    CStarMatrix.ofMatrixL.symm.injective

noncomputable local instance matrixFiniteDimensionalReal :
    FiniteDimensional ℝ (CStarMatrix ι ι ℂ) := Module.Finite.trans ℂ (CStarMatrix ι ι ℂ)

/-- A fixed-vector complex quadratic form is linear in its matrix argument. -/
noncomputable def cstarMatrixQuadraticLinear (x : ι → ℂ) :
    CStarMatrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun M := ∑ i, ∑ j, star (x i) * M i j * x j
  map_add' M N := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z M := by simp [Finset.mul_sum, mul_assoc, mul_left_comm]

/-- Real-part quadratic forms commute with genuine Bochner expectations. -/
noncomputable def cstarMatrixQuadraticCLM (x : ι → ℂ) :
    CStarMatrix ι ι ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((cstarMatrixQuadraticLinear x).toContinuousLinearMap.restrictScalars ℝ)

omit [DecidableEq ι] in
theorem cstarMatrixQuadraticCLM_apply (x : ι → ℂ) (M : CStarMatrix ι ι ℂ) :
    cstarMatrixQuadraticCLM x M =
      (star x ⬝ᵥ ((CStarMatrix.ofMatrix.symm M) *ᵥ x)).re := by
  change (∑ i, ∑ j, star (x i) * M i j * x j).re = _
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] in
/-- An integrable, almost everywhere positive-definite matrix variable has
positive-definite expectation on any probability space. -/
theorem matrix_posDef_integral_of_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → CStarMatrix ι ι ℂ} (hYi : Integrable Y μ)
    (hY : ∀ᵐ ω ∂μ, Matrix.PosDef (CStarMatrix.ofMatrix.symm (Y ω))) :
    Matrix.PosDef (CStarMatrix.ofMatrix.symm (∫ ω, Y ω ∂μ)) := by
  have hstarComm : (∫ ω, star (Y ω) ∂μ) = star (∫ ω, Y ω ∂μ) := by
    simpa using (ContinuousLinearMap.integral_comp_comm
      (starL' ℝ : CStarMatrix ι ι ℂ ≃L[ℝ] CStarMatrix ι ι ℂ).toContinuousLinearMap hYi)
  have hHermC : star (∫ ω, Y ω ∂μ) = ∫ ω, Y ω ∂μ := by
    rw [← hstarComm]
    apply integral_congr_ae
    filter_upwards [hY] with ω hω
    exact hω.1
  have hHerm : Matrix.IsHermitian (CStarMatrix.ofMatrix.symm (∫ ω, Y ω ∂μ)) := hHermC
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro x hx
  apply Complex.pos_iff.mpr
  constructor
  · let q : Ω → ℝ := fun ω => cstarMatrixQuadraticCLM x (Y ω)
    have hqPos : ∀ᵐ ω ∂μ, 0 < q ω := by
      filter_upwards [hY] with ω hω
      change 0 < cstarMatrixQuadraticCLM x (Y ω)
      rw [cstarMatrixQuadraticCLM_apply]
      exact (Complex.pos_iff.mp (hω.dotProduct_mulVec_pos hx)).1
    have hqi : Integrable q μ := (cstarMatrixQuadraticCLM x).integrable_comp hYi
    have hsupp : μ (Function.support q) = 1 := by
      calc
        μ (Function.support q) = μ univ := by
          apply measure_congr
          filter_upwards [hqPos] with ω hω
          exact iff_of_true hω.ne' (mem_univ ω)
        _ = 1 := measure_univ
    have hpos : 0 < ∫ ω, q ω ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae (hqPos.mono fun _ h => h.le) hqi).mpr
        (by rw [hsupp]; exact zero_lt_one)
    have hcomm : (∫ ω, q ω ∂μ) = cstarMatrixQuadraticCLM x (∫ ω, Y ω ∂μ) := by
      simpa [q] using (cstarMatrixQuadraticCLM x).integral_comp_comm hYi
    rw [← cstarMatrixQuadraticCLM_apply, ← hcomm]
    exact hpos
  · exact (hHerm.im_star_dotProduct_mulVec_self x).symm

/-- Strict positivity survives a genuine Bochner expectation; no uniform
spectral lower bound or positive probability atom is required. -/
theorem cstarMatrix_integral_isStrictlyPositive_of_ae {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → CStarMatrix ι ι ℂ}
    (hYi : Integrable Y μ) (hY : ∀ᵐ ω ∂μ, IsStrictlyPositive (Y ω)) :
    IsStrictlyPositive (∫ ω, Y ω ∂μ) := by
  let e : Matrix ι ι ℂ ≃⋆ₐ[ℂ] CStarMatrix ι ι ℂ := CStarMatrix.ofMatrixStarAlgEquiv
  have hp := matrix_posDef_integral_of_ae hYi (hY.mono fun _ h =>
    ((h.isUnit.map e.symm).isStrictlyPositive (map_nonneg e.symm h.nonneg)).posDef)
  have hstrict := hp.isStrictlyPositive
  simpa only [StarAlgEquiv.apply_symm_apply] using!
    (hstrict.isUnit.map e).isStrictlyPositive (map_nonneg e hstrict.nonneg)


end NumStability.CStarMatrixExpectation
