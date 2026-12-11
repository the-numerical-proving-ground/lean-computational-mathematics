import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Population and sample second-moment matrices

Let `X` be a random vector in `ℝⁿ` (`n ≥ 1`) with finite second moment. Then `X`, `X Xᵀ` and
`(X - E X)(X - E X)ᵀ` are integrable, the second-moment matrix `Σ = E[X Xᵀ]` has entries
`Σⱼₖ = E[Xⱼ Xₖ]`, and if `E X = 0` then `Σ` equals the covariance matrix
`E[(X - E X)(X - E X)ᵀ]`. For any `m ≥ 1` vectors `x₁, …, xₘ`, the sample second-moment matrix
`m⁻¹ ∑ᵢ xᵢ xᵢᵀ` has entries `m⁻¹ ∑ᵢ xᵢⱼ xᵢₖ`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped BigOperators Matrix.Norms.Elementwise

/-- Entrywise descriptions of the uncentered population and sample second-moment matrices,
and their agreement with the covariance matrix for mean-zero vectors. -/
def generalCovarianceSetupStatement : Prop :=
  ∀ n : ℕ, 0 < n →
    letI : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
    letI : MeasurableSpace (RealMatrix n) := borel _
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → EuclideanSpace ℝ (Fin n)),
      Measurable X → Integrable (fun ω => ‖X ω‖ ^ 2) P →
      let mean : EuclideanSpace ℝ (Fin n) := ∫ ω, X ω ∂P
      let Sigma : RealMatrix n := ∫ ω, Matrix.vecMulVec (X ω) (X ω) ∂P
      Integrable X P ∧
        Integrable (fun ω => Matrix.vecMulVec (X ω) (X ω)) P ∧
        Integrable (fun ω => Matrix.vecMulVec (X ω - mean) (X ω - mean)) P ∧
        (∀ j k, Sigma j k = (∫ ω, X ω j * X ω k ∂P)) ∧
        (mean = 0 → Sigma =
          (∫ ω, Matrix.vecMulVec (X ω - mean) (X ω - mean) ∂P)) ∧
        ∀ m : ℕ, 0 < m →
          ∀ observations : Fin m → EuclideanSpace ℝ (Fin n),
          let Sigma_m : RealMatrix n := (m : ℝ)⁻¹ •
            (∑ i : Fin m, Matrix.vecMulVec (observations i) (observations i))
          ∀ j k, Sigma_m j k = (m : ℝ)⁻¹ *
            (∑ i : Fin m, observations i j * observations i k)

end NumStability.HDP.Contract
