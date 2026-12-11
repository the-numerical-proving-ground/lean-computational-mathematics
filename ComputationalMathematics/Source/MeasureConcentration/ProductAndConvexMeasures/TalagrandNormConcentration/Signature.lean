import ComputationalMathematics.HDP.Metric.Lipschitz.Euclidean
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Probability.Independence.Basic

/-!
# Talagrand's concentration inequality for norms

Let `N` be a norm on `ℝⁿ`, given algebraically as a seminorm that vanishes only at zero
(`EuclideanVectorNorm`). Then `N` is convex, continuous and measurable, and it is Lipschitz
for the Euclidean distance; its optimal Lipschitz constant `L` is the least `L ≥ 0` with
`N(x) ≤ L ‖x‖`, and `L` is also the optimal Lipschitz constant of `N` restricted to the cube
`[-1,1]ⁿ`. No regularity or comparison constant is assumed of `N`. Moreover there is one
absolute constant `C > 0` such that for every `n ≥ 1`, all independent measurable real random
variables `X₁, …, Xₙ` with `|Xᵢ| ≤ 1` almost surely, and `Y = N(X₁, …, Xₙ)`, the variable `Y`
is integrable and `‖Y - E Y‖_{ψ₂} ≤ C L`. The norm is evaluated on the vector of coordinates
itself, so no extension from the cube is needed.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.TalagrandNormConcentration
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- Euclidean space `ℝⁿ`. -/
abbrev Vector (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The cube `[-1,1]ⁿ` as a type, with the restricted Euclidean metric. -/
abbrev Cube (n : ℕ) := {x : Vector n // ∀ i, |x i| ≤ 1}

/-- The vector of `ℝⁿ` with coordinates `X i ω`. -/
def coordinateVector {Ω : Type u} {n : ℕ}
    (X : Fin n → Ω → ℝ) (ω : Ω) : Vector n :=
  WithLp.toLp 2 (fun i => X i ω)

/-- The norm `N` as a real function on `ℝⁿ`. -/
def normFunction {n : ℕ} (N : EuclideanVectorNorm n) (x : Vector n) : ℝ :=
  N.toSeminorm x

/-- The restriction of the norm `N` to the cube. -/
def cubeNorm {n : ℕ} (N : EuclideanVectorNorm n) (x : Cube n) : ℝ :=
  normFunction N x.val

/-- Regularity of the norm `N`: convexity, continuity, measurability, existence of a
Lipschitz constant, and one common optimal constant `L` for domination by the Euclidean norm,
for Lipschitz continuity on `ℝⁿ` and for Lipschitz continuity on the cube. -/
def NormGeometry {n : ℕ} (N : EuclideanVectorNorm n) : Prop :=
  ConvexOn ℝ Set.univ (normFunction N) ∧
    Continuous (normFunction N) ∧
    Measurable (normFunction N) ∧
    (nonnegativeAdmissible (normFunction N)).Nonempty ∧
    ∃ L : ℝ, 0 ≤ L ∧
      IsLeast (nonnegativeDominationBounds N.toSeminorm) L ∧
      IsLeast (nonnegativeAdmissible (normFunction N)) L ∧
      sInf (nonnegativeDominationBounds N.toSeminorm) = L ∧
      sInf (nonnegativeAdmissible (normFunction N)) = L ∧
      sInf (nonnegativeAdmissible (cubeNorm N)) = L

/-- Talagrand's inequality for norms with constant `C`: for every `n ≥ 1` and every norm, the
regularity `NormGeometry` and the `ψ₂` bound for the norm of independent coordinates bounded by
`1`, stated with the optimal constant on the cube and with the optimal constant on `ℝⁿ`. -/
def NormsAt (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ N : EuclideanVectorNorm n,
    NormGeometry N ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) →
      let Y : Ω → ℝ := fun ω => normFunction N (coordinateVector X ω)
      Integrable Y μ ∧
        PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible (cubeNorm N))) ∧
        PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible (normFunction N)))

/-- Talagrand's inequality for norms, with one absolute constant chosen before the dimension,
the norm and the random variables. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ NormsAt.{u} C

end NumStability.HDP.Contract.TalagrandNormConcentration
