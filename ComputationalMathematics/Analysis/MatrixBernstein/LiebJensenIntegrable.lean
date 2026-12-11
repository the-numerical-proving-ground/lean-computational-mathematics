import ComputationalMathematics.Analysis.Convex.JensenOnDomain
import ComputationalMathematics.Analysis.CStarMatrices.Expectation.StrictPositive
import ComputationalMathematics.Analysis.MatrixInequalities.GoldenThompson

/-!
# Lieb Jensen for integrable exponential laws

For any probability law, integrability of its positive matrix variable implies
integrability of the Lieb trace functional. Golden–Thompson gives an integrable
continuous linear upper bound. Jensen therefore applies without a bounded
order band. The exponential form requires a finite exponential first moment,
with no integrability or uniform bound on the exponent itself.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Matrix
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace NumStability.MatrixBernsteinGeneralLaw.IntegrableLieb
open NumStability.CStarMatrixExpectation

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

/-- The real trace is a real continuous linear functional. -/
noncomputable def cstarMatrixTraceRealCLM : CStarMatrix ι ι ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (({ toFun := cstarMatrixTrace
        map_add' := cstarMatrixTrace_add
        map_smul' := cstarMatrixTrace_smul } :
      CStarMatrix ι ι ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap.restrictScalars ℝ)

/-- The existing Lieb functional is continuous on its actual strict cone. -/
theorem continuousOn_liebTraceFunctional {H : CStarMatrix ι ι ℂ}
    (hH : IsSelfAdjoint H) :
    ContinuousOn (liebTraceFunctional H) (strictPositiveCStarMatrixCone (ι := ι)) := by
  have hlog : ContinuousOn CFC.log (strictPositiveCStarMatrixCone (ι := ι)) := by
    apply CFC.continuousOn_log.mono
    intro A hA
    exact ⟨IsSelfAdjoint.of_nonneg hA.nonneg, hA.isUnit⟩
  have heq : liebTraceFunctional H = fun A =>
      cstarMatrixTraceRealCLM (NormedSpace.exp (H + CFC.log A)) := by
    funext A
    exact liebTraceFunctional_eq_normedSpace_exp hH
  rw [heq]
  exact (cstarMatrixTraceRealCLM.continuous.comp NormedSpace.exp_continuous).comp_continuousOn
    (continuous_const.continuousOn.add hlog)

/-- General-law Jensen for the actual proved Lieb kernel. The scalar
integrability hypothesis is explicit in this lower-level theorem; it is
derived from integrability of Y alone below. -/
theorem integral_liebTraceFunctional_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H)
    {Y : Ω → CStarMatrix ι ι ℂ} (hYi : Integrable Y μ)
    (hY : ∀ᵐ ω ∂μ, IsStrictlyPositive (Y ω))
    (hgi : Integrable (fun ω => liebTraceFunctional H (Y ω)) μ) :
    (∫ ω, liebTraceFunctional H (Y ω) ∂μ) ≤
      liebTraceFunctional H (∫ ω, Y ω ∂μ) := by
  exact concaveOn_le_map_integral_of_integral_mem
    (liebTraceConcavityTarget_all hH) (continuousOn_liebTraceFunctional hH)
    hY hYi hgi (cstarMatrix_integral_isStrictlyPositive_of_ae hYi hY)


/-- Strict positivity defines a Borel subset of the finite matrix space. -/
theorem measurableSet_strictPositiveCStarMatrixCone :
    MeasurableSet (strictPositiveCStarMatrixCone (ι := ι)) := by
  borelize (CStarMatrix ι ι ℂ)
  change MeasurableSet ({A : CStarMatrix ι ι ℂ | 0 ≤ A} ∩ {A | IsUnit A})
  exact isClosed_Ici.measurableSet.inter Units.isOpen.measurableSet

/-- Multiplying by a fixed exponential and taking the real trace is continuous linear. -/
noncomputable def cstarMatrixLeftExpTraceCLM (H : CStarMatrix ι ι ℂ) :
    CStarMatrix ι ι ℂ →L[ℝ] ℝ :=
  cstarMatrixTraceRealCLM.comp
    ((LinearMap.mulLeft ℝ (NormedSpace.exp H)).toContinuousLinearMap)

/-- Integrability of a positive matrix law already controls its Lieb functional. -/
theorem integrable_liebTraceFunctional_of_integrable {μ : Measure Ω}
    {H : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H)
    {Y : Ω → CStarMatrix ι ι ℂ} (hYi : Integrable Y μ)
    (hY : ∀ᵐ ω ∂μ, IsStrictlyPositive (Y ω)) :
    Integrable (fun ω => liebTraceFunctional H (Y ω)) μ := by
  classical
  borelize (CStarMatrix ι ι ℂ)
  let g : CStarMatrix ι ι ℂ → ℝ :=
    strictPositiveCStarMatrixCone.piecewise (liebTraceFunctional H) (fun _ => 0)
  have hgm : Measurable g :=
    (continuousOn_liebTraceFunctional hH).measurable_piecewise continuousOn_const
      measurableSet_strictPositiveCStarMatrixCone
  have hm : AEStronglyMeasurable (fun ω => liebTraceFunctional H (Y ω)) μ := by
    apply (hgm.comp_aemeasurable hYi.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [hY] with ω hω
    simp only [Function.comp_apply, g, Set.piecewise, mem_strictPositiveCStarMatrixCone, ite_eq_left hω]
  apply ((cstarMatrixLeftExpTraceCLM H).integrable_comp hYi).mono' hm
  filter_upwards [hY] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (liebTraceFunctional_nonneg hH)]
  exact NumStability.MatrixInequalities.GoldenThompson.liebTraceFunctional_le_trace_exp_mul hH hω

/-- General-law Lieb Jensen with scalar integrability derived from the matrix first moment. -/
theorem integral_liebTraceFunctional_le_of_integrable {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H)
    {Y : Ω → CStarMatrix ι ι ℂ} (hYi : Integrable Y μ)
    (hY : ∀ᵐ ω ∂μ, IsStrictlyPositive (Y ω)) :
    (∫ ω, liebTraceFunctional H (Y ω) ∂μ) ≤
      liebTraceFunctional H (∫ ω, Y ω ∂μ) :=
  integral_liebTraceFunctional_le hH hYi hY
    (integrable_liebTraceFunctional_of_integrable hH hYi hY)


/-- An arbitrary integrable exponential law satisfies the Lieb trace inequality. -/
theorem integral_trace_exp_add_le_of_integrable_exp {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H)
    {Z : Ω → CStarMatrix ι ι ℂ} (hZ : ∀ᵐ ω ∂μ, IsSelfAdjoint (Z ω))
    (hZi : Integrable (fun ω => NormedSpace.exp (Z ω)) μ) :
    IsStrictlyPositive (∫ ω, NormedSpace.exp (Z ω) ∂μ) ∧
      Integrable (fun ω => (cstarMatrixTrace (NormedSpace.exp (H + Z ω))).re) μ ∧
      (∫ ω, (cstarMatrixTrace (NormedSpace.exp (H + Z ω))).re ∂μ) ≤
        (cstarMatrixTrace (NormedSpace.exp
          (H + CFC.log (∫ ω, NormedSpace.exp (Z ω) ∂μ)))).re := by
  have hpos : ∀ᵐ ω ∂μ, IsStrictlyPositive (NormedSpace.exp (Z ω)) :=
    hZ.mono fun ω hω => cstarMatrix_normedSpace_exp_isStrictlyPositive_of_isSelfAdjoint (Z ω) hω
  have hi := integrable_liebTraceFunctional_of_integrable hH hZi hpos
  have heq : (fun ω => liebTraceFunctional H (NormedSpace.exp (Z ω))) =ᵐ[μ]
      (fun ω => (cstarMatrixTrace (NormedSpace.exp (H + Z ω))).re) := by
    filter_upwards [hZ] with ω hω
    rw [liebTraceFunctional_eq_normedSpace_exp hH,
      cstarMatrix_log_normedSpace_exp_of_isSelfAdjoint (Z ω) hω]
  have hj := integral_liebTraceFunctional_le_of_integrable hH hZi hpos
  rw [integral_congr_ae heq, liebTraceFunctional_eq_normedSpace_exp hH] at hj
  exact ⟨cstarMatrix_integral_isStrictlyPositive_of_ae hZi hpos, hi.congr heq, hj⟩


end NumStability.MatrixBernsteinGeneralLaw.IntegrableLieb
