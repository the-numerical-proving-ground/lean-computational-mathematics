import ComputationalMathematics.Analysis.MatrixBernstein.BernsteinMGF

/-!
# Moment generating functions of bounded self-adjoint matrix laws

For any probability law, a bounded centered self-adjoint matrix has its actual
moment generating function bounded by the matrix exponential of a scaled second
moment. Both signs of the real parameter are included in the Bernstein window.
Boundedness also supplies the exponential expectation at every real parameter.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.MomentGeneratingFunction
open NumStability.MatrixBernsteinGeneralLaw.CGF
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The rational normed algebra structure on complex C⋆-matrices, by restriction of scalars from
`ℂ`. -/
local instance cstarRatNormedAlgebra : NormedAlgebra ℚ (CStarMatrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _
/-- The Borel σ-algebra on complex C⋆-matrices. -/
local instance cstarMeasurableSpace : MeasurableSpace (CStarMatrix ι ι ℂ) := borel _
local instance cstarBorelSpace : BorelSpace (CStarMatrix ι ι ℂ) := ⟨rfl⟩
local instance cstarFiniteDimComplex : FiniteDimensional ℂ (CStarMatrix ι ι ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix ι ι ℂ ≃L[ℂ] CStarMatrix ι ι ℂ).toLinearEquiv.finiteDimensional
local instance cstarFiniteDimReal : FiniteDimensional ℝ (CStarMatrix ι ι ℂ) :=
  FiniteDimensional.trans ℝ ℂ _

/-- Direct nonnegative-parameter MGF bound for a bounded centered matrix law. -/
theorem integral_exp_le_exp_variance_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → CStarMatrix ι ι ℂ} (hm : AEStronglyMeasurable X μ)
    (hsa : ∀ᵐ ω ∂μ, IsSelfAdjoint (X ω))
    (hmean : (∫ ω, X ω ∂μ) = 0)
    {theta K : ℝ} (htheta : 0 ≤ theta) (hwin : theta*K < 3)
    (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ K) :
    (∫ ω, NormedSpace.exp (theta • X ω : CStarMatrix ι ι ℂ) ∂μ) ≤
      NormedSpace.exp (bernsteinG theta K • (∫ ω, X ω*X ω ∂μ)) := by
  have hK : 0 ≤ K := by
    obtain ⟨ω, hω⟩ := hb.exists
    exact (norm_nonneg _).trans hω
  have hXi : Integrable X μ := (integrable_const K).mono' hm hb
  have hVi := integrable_square_of_bound μ hm hK hb
  obtain ⟨hEi, _⟩ := bounded_exp_data μ hm hsa htheta hK hb
  let V : CStarMatrix ι ι ℂ := ∫ ω, X ω*X ω ∂μ
  let E : CStarMatrix ι ι ℂ := ∫ ω, NormedSpace.exp (theta • X ω : CStarMatrix ι ι ℂ) ∂μ
  have hV : 0 ≤ V := by
    have hi := cstar_integral_mono_ae (integrable_const (0 : CStarMatrix ι ι ℂ)) hVi
      (by filter_upwards [hsa] with ω hω; exact cstarMatrix_selfAdjoint_mul_self_nonneg hω)
    simpa only [integral_zero] using hi
  have hpoly_i : Integrable
      (fun ω => (1 : CStarMatrix ι ι ℂ) + theta • X ω + bernsteinG theta K • (X ω*X ω)) μ :=
    ((integrable_const (1 : CStarMatrix ι ι ℂ)).add (hXi.smul theta)).add (hVi.smul (bernsteinG theta K))
  have hpoly : E ≤ (1 : CStarMatrix ι ι ℂ) + bernsteinG theta K • V := by
    have hi := cstar_integral_mono_ae hEi hpoly_i (by
      filter_upwards [hsa, hb] with ω hω hbω
      exact exp_smul_le_polynomial hω htheta hK hwin hbω)
    have hlin : (∫ ω, (1 : CStarMatrix ι ι ℂ) + theta • X ω +
        bernsteinG theta K • (X ω*X ω) ∂μ) =
        (1 : CStarMatrix ι ι ℂ) + bernsteinG theta K • V := by
      rw [integral_add
        (f := fun ω => (1 : CStarMatrix ι ι ℂ) + theta • X ω)
        (g := fun ω => bernsteinG theta K • (X ω*X ω))
        ((integrable_const (1 : CStarMatrix ι ι ℂ)).add (hXi.smul theta))
        (hVi.smul (bernsteinG theta K))]
      rw [integral_add (f := fun _ : Ω => (1 : CStarMatrix ι ι ℂ))
        (g := fun ω => theta • X ω)
        (integrable_const (1 : CStarMatrix ι ι ℂ)) (hXi.smul theta)]
      rw [integral_smul theta X,
        integral_smul (bernsteinG theta K) (fun ω => X ω*X ω), hmean]
      simp [V]
    exact hi.trans_eq hlin
  have hB : 0 ≤ bernsteinG theta K • V := by
    change 0 ≤ (bernsteinG theta K : ℂ) • V
    exact smul_nonneg (by exact_mod_cast bernsteinG_nonneg hwin) hV
  exact hpoly.trans (cstarMatrix_one_add_le_normedSpace_exp_of_nonneg hB)

/-- The direct MGF bound for both signs of the real parameter. -/
theorem integral_exp_le_exp_variance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → CStarMatrix ι ι ℂ} (hm : AEStronglyMeasurable X μ)
    (hsa : ∀ᵐ ω ∂μ, IsSelfAdjoint (X ω))
    (hmean : (∫ ω, X ω ∂μ) = 0)
    {theta K : ℝ} (hwin : |theta| * K < 3)
    (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ K) :
    (∫ ω, NormedSpace.exp (theta • X ω : CStarMatrix ι ι ℂ) ∂μ) ≤
      NormedSpace.exp (((theta^2/2)/(1-|theta| * K/3)) • (∫ ω, X ω*X ω ∂μ)) := by
  by_cases ht : 0 ≤ theta
  · have hp := integral_exp_le_exp_variance_nonneg μ hm hsa hmean ht
        (by simpa only [abs_of_nonneg ht] using hwin) hb
    simpa only [bernsteinG, abs_of_nonneg ht] using hp
  · have hn : theta ≤ 0 := le_of_not_ge ht
    have hsaN : ∀ᵐ ω ∂μ, IsSelfAdjoint (-X ω) := by
      filter_upwards [hsa] with ω hω
      exact hω.neg
    have hmeanN : (∫ ω, -X ω ∂μ) = 0 := by
      rw [integral_neg, hmean, neg_zero]
    have hbN : ∀ᵐ ω ∂μ, ‖-X ω‖ ≤ K := by
      simpa only [norm_neg] using hb
    have hp := integral_exp_le_exp_variance_nonneg μ hm.neg hsaN hmeanN
      (neg_nonneg.mpr hn) (by simpa only [abs_of_nonpos hn] using hwin) hbN
    simpa only [Pi.neg_apply, neg_smul, smul_neg, neg_neg, neg_mul_neg,
      bernsteinG, neg_sq, abs_of_nonpos hn] using hp

/-- Bounded-law data supply the exponential expectation for every real parameter. -/
theorem integrable_exp_smul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → CStarMatrix ι ι ℂ} (hm : AEStronglyMeasurable X μ)
    (hsa : ∀ᵐ ω ∂μ, IsSelfAdjoint (X ω))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ K) (theta : ℝ) :
    Integrable (fun ω => NormedSpace.exp (theta • X ω : CStarMatrix ι ι ℂ)) μ := by
  by_cases ht : 0 ≤ theta
  · exact (bounded_exp_data μ hm hsa ht hK hb).1
  · have hn : theta ≤ 0 := le_of_not_ge ht
    have hsaN : ∀ᵐ ω ∂μ, IsSelfAdjoint (-X ω) := by
      filter_upwards [hsa] with ω hω
      exact hω.neg
    have hbN : ∀ᵐ ω ∂μ, ‖-X ω‖ ≤ K := by
      simpa only [norm_neg] using hb
    have hi := (bounded_exp_data μ hm.neg hsaN (neg_nonneg.mpr hn) hK hbN).1
    simpa only [Pi.neg_apply, neg_smul, smul_neg, neg_neg] using hi

end NumStability.HDP.Matrix.MomentGeneratingFunction
