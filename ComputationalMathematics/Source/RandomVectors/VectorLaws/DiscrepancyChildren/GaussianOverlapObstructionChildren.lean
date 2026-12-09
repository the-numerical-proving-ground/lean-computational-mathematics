import ComputationalMathematics.Source.RandomMatrices.GaussianMixtures.GaussianMixtureOverlapObstruction.CounterexampleScalar
import ComputationalMathematics.Source.RandomMatrices.GaussianMixtures.GaussianMixtureOverlapObstruction.CounterexampleCanonical
import ComputationalMathematics.HDP.Vector.GaussianMixtureCounterexample
import ComputationalMathematics.Source.RandomMatrices.SpectralClustering.GaussianMixtureSpectralClustering.Contract
import ComputationalMathematics.Source.RandomMatrices.GaussianMixtures.GaussianMixtureOverlapObstruction.Contract

/-! Analyst-derived child specifications; not printed author statements.
Each declaration is a proof-free Prop for independent source/target review. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open NumStability.HDP.Contract.GaussianOverlapCounterexampleParameters
open NumStability.HDP.Contract.GaussianMixtureOverlapCounterexample
open NumStability.HDP.Probability

namespace NumStability.HDP.Contract.DiscrepancyChildren

/-- Distinct child of the parent; requires independent audit. -/
def GaussianOverlapObstructionWitnessTarget : Prop :=
  ∀ {A c : ℝ}, 0 < A → 0 < c →
    ∀ᶠ k : ℕ in atTop,
        0 < k ∧ ∃ (hn : 0 < dimension A c k),
          let mean : Fin (dimension A c k) → ℝ :=
            coordinateMean hn (radius A k)
          let μ := NumStability.HDP.Vector.GaussianMixture.latentNoiseSampleMeasure
            k (dimension A c k)
          let points := fun i ω j ↦ (ω i).1 * mean j + (ω i).2 j
          0 < epsilon k ∧
          A * Real.sqrt (Real.log (1 / epsilon k)) ≤ NumStability.vecNorm2 mean ∧
          Real.rpow (((dimension A c k : ℕ) : ℝ) /
            NumStability.vecNorm2 mean) c ≤ (k : ℝ) ∧
          μ Set.univ = 1 ∧
          (∀ (S : Finset (Fin k)) (L : Fin k → Set ℝ)
            (B : Fin k → Set (Fin (dimension A c k) → ℝ)),
            (∀ i ∈ S, MeasurableSet (L i)) →
            (∀ i ∈ S, MeasurableSet (B i)) →
            μ {ω | ∀ i ∈ S, (ω i).1 ∈ L i ∧ (ω i).2 ∈ B i} =
              ∏ i ∈ S,
                NumStability.HDP.Scalar.IndependentSums.Hoeffding.rademacherPMF.toMeasure (L i) *
                  NumStability.standardGaussianVectorMeasure (dimension A c k) (B i)) ∧
          (∀ i, Measurable (points i) ∧
            μ.map (points i) =
              Measure.map (fun z : ℝ × (Fin (dimension A c k) → ℝ) ↦
                fun j ↦ z.1 * mean j + z.2 j)
                (NumStability.HDP.Scalar.IndependentSums.Hoeffding.rademacherPMF.toMeasure.prod
                  (NumStability.standardGaussianVectorMeasure (dimension A c k)))) ∧
          (∀ i, μ {ω | (ω i).1 = -1} = 1 / 2 ∧
            μ {ω | (ω i).1 = 1} = 1 / 2) ∧
          (∃ spectralRule :
              (Fin k → Fin (dimension A c k) → ℝ) → Fin (dimension A c k) → ℝ,
            ∀ X,
              let M : Matrix (Fin (dimension A c k)) (Fin (dimension A c k)) ℝ :=
                fun a b ↦ (k : ℝ)⁻¹ * ∑ i, X i a * X i b
              (∑ j, spectralRule X j ^ 2) = 1 ∧
                ∃ eigenvalue : ℝ,
                  (∀ a, (∑ b, M a b * spectralRule X b) = eigenvalue * spectralRule X a) ∧
                  ∀ w : Fin (dimension A c k) → ℝ, (∑ j, w j ^ 2) = 1 →
                    (∑ a, w a * ∑ b, M a b * w b) ≤ eigenvalue) ∧
          ∀ directionRule :
              (Fin k → Fin (dimension A c k) → ℝ) → Fin (dimension A c k) → ℝ,
            ∀ good : Set (Fin k → ℝ × (Fin (dimension A c k) → ℝ)),
              (∃ measurable : Set (Fin k → ℝ × (Fin (dimension A c k) → ℝ)),
                MeasurableSet measurable ∧ good =ᵐ[μ] measurable) →
              (∀ ω ∈ good,
              NumStability.HDP.Vector.GaussianMixture.MakesAtMostPartitionErrorsUpToSwap
                (fun i ↦ NumStability.HDP.Vector.GaussianMixture.canonicalLabel ω i)
                (directionRule (fun i ↦ points i ω)) (fun i ↦ points i ω)
                (epsilon k * k)) →
              μ.real good < 1 - 4 * Real.exp (-((dimension A c k : ℕ) : ℝ))

/-- Distinct child of the parent; requires independent audit. -/
def GaussianOverlapObstructionCorrectionTarget : Prop :=
  (∀ {n : ℕ} (mean : Fin n → ℝ),
        NumStability.HDP.Vector.Covariance.secondMomentMatrix
            (NumStability.HDP.Vector.GaussianMixture.gaussianMixtureMeasure mean)
            (fun j x ↦ x j) =
              NumStability.HDP.Vector.GaussianMixture.populationSecondMoment mean ∧
          NumStability.HDP.Vector.GaussianMixture.populationSecondMoment mean =
              (fun i j ↦ (if i = j then 1 else 0) + mean i * mean j) ∧
            (NumStability.HDP.Vector.GaussianMixture.populationSecondMoment mean).mulVec
                mean = (1 + NumStability.vecNorm2 mean ^ 2) • mean) ∧
      CovarianceEstimationStage ∧
      DavisKahanStage ∧
      IdealClassificationStage ∧
      EmpiricalTransferStage ∧
      MeasurableCorrectedThresholds

end NumStability.HDP.Contract.DiscrepancyChildren
