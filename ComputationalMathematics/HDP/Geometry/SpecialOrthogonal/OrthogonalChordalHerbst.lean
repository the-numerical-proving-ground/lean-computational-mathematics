import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalLowDimensionalHoeffding
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalChordalPolynomialApproximation
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothHerbst
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalContinuousHeatLaws

/-!
# Actual centered exponential bound for every chordal Lipschitz observable

The literal centered Laplace integral is continuous in the original C(SO) norm.
Actual polynomial smoothing approximates every intrinsic chordal Lipschitz
function with the same Lipschitz constant, so the proved smooth bound passes
to its original arbitrary function. Smoothness and continuity are proved or
approximated, rather than assumed for the final observable. No entropy, MGF,
convergence or probability profile is supplied by the caller.

-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Topology ContDiff Manifold NNReal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalChordalHerbst
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialKernelProbability OrthogonalPolynomialKernelConvolution FrobeniusMultiplication
  OrthogonalPolynomialKernelLipschitz OrthogonalPolynomialKernelSmoothing
  OrthogonalFrameGradientBound OrthogonalChordalPolynomialApproximation
  OrthogonalPolynomialDensity OrthogonalContinuousHeatLaws
/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The smooth atlas of the special orthogonal group, with charts valued in `Skew n`. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The Borel σ-algebra of the Frobenius metric on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n



/-- The actual centered exponential integral is continuous in the original C(SO) norm. -/
theorem continuous_centeredLaplace (n : ℕ) (t : ℝ) :
    Continuous (fun F : C(SpecialOrthogonal n, ℝ) =>
      ∫ A, Real.exp (t * (F A - ∫ B, F B ∂probabilityHaar n)) ∂probabilityHaar n) := by
  let mean := continuousHaarMean n
  let phi : C(ℝ, ℝ) := ⟨fun x => Real.exp (t * x),
    Real.continuous_exp.comp (continuous_const.mul continuous_id)⟩
  have hconst : Continuous (fun F : C(SpecialOrthogonal n, ℝ) =>
      ContinuousMap.const (SpecialOrthogonal n) (mean F)) :=
    ContinuousMap.continuous_of_continuous_uncurry
      (fun F : C(SpecialOrthogonal n, ℝ) => ContinuousMap.const (SpecialOrthogonal n) (mean F))
      (mean.continuous.comp continuous_fst)
  have hcenter : Continuous (fun F : C(SpecialOrthogonal n, ℝ) =>
      F - ContinuousMap.const (SpecialOrthogonal n) (mean F)) := continuous_id.sub hconst
  have h := mean.continuous.comp (phi.continuous_postcomp.comp hcenter)
  refine h.congr fun F => ?_
  simp only [Function.comp_apply, mean, continuousHaarMean_apply, ContinuousMap.comp_apply,
    ContinuousMap.sub_apply, ContinuousMap.const_apply, phi, ContinuousMap.coe_mk]

/-- The true centered exponential bound for every arbitrary intrinsic chordal
Lipschitz function, including zero constants and every real tilt. -/
theorem integral_exp_centered_le {n : ℕ} (hn : 3 ≤ n)
    (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B) (t : ℝ) :
    (∫ A, Real.exp (t * (f A - ∫ B, f B ∂probabilityHaar n)) ∂probabilityHaar n) ≤
      Real.exp ((2 * (L : ℝ) ^ 2 / ((n : ℝ) - 2)) * t ^ 2) := by
  let F := chordalContinuousMap f L hLip
  let g : ℕ → SmoothFunctions n := fun m => smoothing n m F
  have hg : Filter.Tendsto (fun m => smoothToContinuous n (g m)) Filter.atTop (𝓝 F) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr (smoothing_tendstoUniformly n F)
  have hlim := (continuous_centeredLaplace n t).continuousAt.tendsto.comp hg
  apply le_of_tendsto hlim
  exact Filter.Eventually.of_forall fun m =>
    OrthogonalSmoothHerbst.integral_exp_centered_le hn (g m) L
      (fun A B => smoothing_chordal_lipschitz f L hLip m A B) t

/-- One actual universal centered exponential bound in every positive dimension.
The low dimensions use the actual bounded-variable Hoeffding theorem; the
higher dimensions use the actual nonsmooth consequence of the proved LSI. -/
theorem integral_exp_centered_le_all_dimensions {n : ℕ} (hn : 1 ≤ n)
    (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B) (t : ℝ) :
    (∫ A, Real.exp (t * (f A - ∫ B, f B ∂probabilityHaar n)) ∂probabilityHaar n) ≤
      Real.exp ((8 * (L : ℝ) ^ 2 / (n : ℝ)) * t ^ 2) := by
  by_cases hn3 : 3 ≤ n
  · apply (integral_exp_centered_le hn3 f L hLip t).trans
    apply Real.exp_le_exp.mpr
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hden : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hratio : 2 / ((n : ℝ) - 2) ≤ 8 / (n : ℝ) :=
      (div_le_div_iff₀ hden hnpos).mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_right hratio
      (mul_nonneg (sq_nonneg (L : ℝ)) (sq_nonneg t))
    convert hh using 1 <;> ring
  · exact OrthogonalLowDimensionalHoeffding.lowDimensional_haar_centered_mgf_le
      hn (by omega) f L hLip t

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalChordalHerbst
