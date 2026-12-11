import ComputationalMathematics.Analysis.MatrixBernstein.LiebJensen
import ComputationalMathematics.Analysis.CStarMatrices.FiniteMatrixAlgebra.FiniteRealEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-!
# Matrix expectations and independent marginal laws

Real matrix complexification is a continuous real-linear map and commutes with
Bochner expectation. Matrix expectation also agrees with coordinate expectation.
For a finite mutually independent family, `independent_joint_map_eq_pi` identifies
the actual joint law with the product of its potentially different marginals;
expectations, integrability and measurable events transport along that equality.

All declarations use the namespace `NumStability.MatrixBernsteinGeneralLaw`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder
namespace NumStability.MatrixBernsteinGeneralLaw
open scoped Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-linear continuous complexification of an actual real matrix. -/
def realMatrixComplexificationCLM : Matrix ι ι ℝ →L[ℝ] CStarMatrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := finiteComplexCStarMatrix
      map_add' := fun A B => finiteComplexCStarMatrix_add A B
      map_smul' := fun r A => by
        change finiteComplexCStarMatrix (fun i j => r * A i j) =
          (r : ℂ) • finiteComplexCStarMatrix A
        exact finiteComplexCStarMatrix_smul r A }

omit [DecidableEq ι] in
/-- Complexification preserves Bochner integrability for any measure. -/
lemma integrable_complexification {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M : Ω → Matrix ι ι ℝ} (hM : Integrable M μ) :
    Integrable (fun ω => finiteComplexCStarMatrix (M ω)) μ :=
  realMatrixComplexificationCLM.integrable_comp hM

omit [DecidableEq ι] in
/-- Entrywise complexification commutes with the genuine Bochner expectation;
no finite-outcome or atomic-law hypothesis is present. -/
lemma integral_complexification {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M : Ω → Matrix ι ι ℝ} (hM : Integrable M μ) :
    (∫ ω, finiteComplexCStarMatrix (M ω) ∂μ) =
      finiteComplexCStarMatrix (∫ ω, M ω ∂μ) :=
  realMatrixComplexificationCLM.integral_comp_comm hM

omit [DecidableEq ι] in
/-- Matrix expectation agrees with expectation in each real coordinate. -/
lemma integral_real_matrix_apply {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M : Ω → Matrix ι ι ℝ} (hM : Integrable M μ) (r s : ι) :
    (∫ ω, M ω ∂μ) r s = ∫ ω, M ω r s ∂μ := by
  let L1 : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) := ContinuousLinearMap.proj r
  let L2 : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj s
  let L : Matrix ι ι ℝ →L[ℝ] ℝ := L2.comp L1
  exact (L.integral_comp_comm hM).symm
end NumStability.MatrixBernsteinGeneralLaw

end

noncomputable section
open MeasureTheory ProbabilityTheory
namespace NumStability.MatrixBernsteinGeneralLaw

variable {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
variable {E : κ → Type*} [∀ i, MeasurableSpace (E i)]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (X : ∀ i, Ω → E i) (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
include hX hind

/-- Independence gives exactly the product of potentially different marginals. -/
lemma independent_joint_map_eq_pi :
    μ.map (fun ω i => X i ω) = Measure.pi (fun i => μ.map (X i)) :=
  (iIndepFun_iff_map_fun_eq_pi_map hX).1 hind

/-- The expectation of any measurable joint functional transports exactly;
there is no product factorization assumption on the functional. -/
@[nolint unusedArguments]
lemma integral_independent_joint_eq_pi
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : (∀ i, E i) → G}
    (hF : AEStronglyMeasurable F (Measure.pi (fun i => μ.map (X i)))) :
    (∫ ω, F (fun i => X i ω) ∂μ) =
      ∫ x, F x ∂Measure.pi (fun i => μ.map (X i)) := by
  have hj : AEMeasurable (fun ω i => X i ω) μ := AEMeasurable.of_eval hX
  have hlaw := independent_joint_map_eq_pi μ X hX hind
  have hm : AEStronglyMeasurable F (μ.map (fun ω i => X i ω)) := by
    rw [hlaw]
    exact hF
  rw [← integral_map hj hm, hlaw]

/-- Bochner integrability transports in both directions under the exact law. -/
lemma integrable_independent_joint_iff_pi
    {G : Type*} [NormedAddCommGroup G]
    {F : (∀ i, E i) → G}
    (hF : AEStronglyMeasurable F (Measure.pi (fun i => μ.map (X i)))) :
    Integrable (fun ω => F (fun i => X i ω)) μ ↔
      Integrable F (Measure.pi (fun i => μ.map (X i))) := by
  have hj : AEMeasurable (fun ω i => X i ω) μ := AEMeasurable.of_eval hX
  have hlaw := independent_joint_map_eq_pi μ X hX hind
  have hm : AEStronglyMeasurable F (μ.map (fun ω i => X i ω)) := by
    rw [hlaw]
    exact hF
  simpa only [hlaw] using! (integrable_map_measure hm hj).symm

/-- Tail events, not just moments, have exactly the same transported law. -/
lemma measure_independent_joint_event_eq_pi {s : Set (∀ i, E i)} (hs : MeasurableSet s) :
    μ {ω | (fun i => X i ω) ∈ s} = (Measure.pi (fun i => μ.map (X i))) s := by
  have hj : AEMeasurable (fun ω i => X i ω) μ := AEMeasurable.of_eval hX
  calc
    μ {ω | (fun i => X i ω) ∈ s} = (μ.map (fun ω i => X i ω)) s :=
      (Measure.map_apply_of_aemeasurable hj hs).symm
    _ = (Measure.pi (fun i => μ.map (X i))) s := by
      rw [independent_joint_map_eq_pi μ X hX hind]

end NumStability.MatrixBernsteinGeneralLaw

end
