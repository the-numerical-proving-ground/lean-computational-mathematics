import ComputationalMathematics.HDP.Vector.CovarianceEstimation

/-!
# Almost-sure sample covariance convergence
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

/-- The entrywise law-of-large-numbers statement in: the sample
covariance matrices converge almost surely to the population second-moment
matrix. The source uses a probability space. The integrability, independence
and identical-distribution hypotheses already suffice for the underlying
strong law under an arbitrary measure, so this statement includes that
broader measure domain. -/
theorem sample_covariance_almost_sure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ}
    (X : ℕ → Ω → Fin n → ℝ)
    (hInt : ∀ a b, Integrable (fun ω ↦ X 0 ω a * X 0 ω b) μ)
    (hIndep : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, ∀ a b,
      Filter.Tendsto
        (fun m ↦
          NumStability.HDP.Vector.Covariance.sequenceSampleCovariance X m ω a b)
        Filter.atTop
        (nhds (NumStability.HDP.Vector.Covariance.secondMomentMatrix μ
          (fun i ω ↦ X 0 ω i) a b)) :=
  NumStability.HDP.Vector.Covariance.sequenceSampleCovariance_tendsto_secondMomentMatrix_ae
    X hInt hIndep hIdent

end NumStability.HDP.Contract
