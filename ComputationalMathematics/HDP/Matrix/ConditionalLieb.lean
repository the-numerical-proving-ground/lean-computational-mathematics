import ComputationalMathematics.Probability.Independence.ConditionalIntegration
import ComputationalMathematics.Analysis.MatrixBernstein.BernsteinMGF

/-!
# Conditional Lieb elimination of an independent matrix

Conditioning on a full measurable first variable retains its actual sigma-algebra.
The genuine regular conditional-law identity and Lieb Jensen inequality give an
almost-sure conditional-expectation comparison, before taking total expectations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.ConditionalLieb
open NumStability
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.CGF
open NumStability.MatrixBernsteinGeneralLaw.SumMGF

/-- The Borel σ-algebra on complex `n × n` C⋆-matrices. -/
local instance complexMS (n : ℕ) : MeasurableSpace (CStarMatrix (Fin n) (Fin n) ℂ) := borel _
local instance complexBS (n : ℕ) : BorelSpace (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
local instance complexFD (n : ℕ) : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ]
    CStarMatrix (Fin n) (Fin n) ℂ).toLinearEquiv.finiteDimensional
local instance realFD (n : ℕ) : FiniteDimensional ℝ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  FiniteDimensional.trans ℝ ℂ _
/-- The rational normed algebra structure on complex `n × n` C⋆-matrices, by restriction of
scalars from `ℂ`. -/
local instance ratNA (n : ℕ) : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- The full conditional Lieb inequality for a bounded independent matrix.
The trace integrability and joint measurability are the ordinary prerequisites
for its actual conditional expectation, rather than a conditional-MGF oracle. -/
theorem conditional_lieb_step {n : ℕ}
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → A} {Y : Ω → CStarMatrix (Fin n) (Fin n) ℂ}
    (hT : Measurable T) (hY : Measurable Y) (hind : IndepFun T Y μ)
    (H : A → CStarMatrix (Fin n) (Fin n) ℂ)
    (hH : ∀ᵐ o ∂μ, IsSelfAdjoint (H (T o)))
    (hYs : ∀ᵐ o ∂μ, IsSelfAdjoint (Y o))
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ᵐ o ∂μ, ‖Y o‖ ≤ L)
    (hf : StronglyMeasurable (fun p : A × CStarMatrix (Fin n) (Fin n) ℂ =>
      trExp (H p.1 + p.2)))
    (hi : Integrable (fun o => trExp (H (T o) + Y o)) μ) :
    (∀ᵐ o ∂μ, condExp (MeasurableSpace.comap T inferInstance) μ
      (fun z => trExp (H (T z) + Y z)) o ≤
        trExp (H (T o) + CFC.log (∫ z, NormedSpace.exp (Y z) ∂μ))) := by
  have heq := NumStability.Probability.IndependentConditionalIntegration.condExp_pair_of_indep
    μ hT hY hind hf hi
  have hYm : AEStronglyMeasurable (fun z => NormedSpace.exp (Y z)) μ :=
    NormedSpace.exp_continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable
  obtain ⟨_, hBand⟩ := bounded_exp_data μ hY.aestronglyMeasurable hYs
    (theta := 1) (K := L) (by norm_num) hL hb
  filter_upwards [heq, hH] with o ho hHo
  rw [ho]
  have hj := integral_trace_exp_add_le_of_exp_positiveBand μ
    (Real.exp_pos (-L)) hHo hYs hYm (by simpa using hBand)
  exact hj

end NumStability.HDP.Matrix.ConditionalLieb
