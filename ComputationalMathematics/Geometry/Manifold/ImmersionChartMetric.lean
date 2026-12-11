import ComputationalMathematics.Analysis.Geometry.ImmersionMetric
import ComputationalMathematics.Geometry.Manifold.ChartGramTransition
import ComputationalMathematics.Geometry.Manifold.MetricChartDensity

/-! Actual inverse-chart coordinate formulas for a metric induced by a smooth
immersion. The full moving tangent trivialization remains in the derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff
namespace NumStability.Geometry.Manifold.ImmersionChartMetric
open NumStability.Analysis.Geometry.ImmersionMetric
open ChartGramTransition MetricChartDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Differentiate the actual ambient-valued inverse-chart immersion. -/
theorem fderiv_immersion_inverse_chart (f : M → V)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ f) (a p : M)
    (hp : p ∈ (chartAt E a).source) :
    fderiv ℝ (f ∘ (chartAt E a).symm) ((chartAt E a) p) =
      (mfderiv (𝓘(ℝ, E)) 𝓘(ℝ, V) f p : E →L[ℝ] V).comp
        (inverseChartDerivative (E := E) a p) := by
  have hInv : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E))
      (chartAt E a).symm ((chartAt E a) p) :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) (chart_mem_atlas E a)
      ((chartAt E a).map_source hp)
  have hF : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ, V) f
      ((chartAt E a).symm ((chartAt E a) p)) :=
    (hf _).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp ((chartAt E a) p) hF hInv
  have hcancel : (chartAt E a).symm ((chartAt E a) p) = p := (chartAt E a).left_inv hp
  have hdf := congrArg (fun q : M => id (α := E →L[ℝ] V) (mfderiv (𝓘(ℝ, E)) 𝓘(ℝ, V) f q)) hcancel
  dsimp only [id_eq] at hdf
  rw [hdf] at hcomp
  simpa only [mfderiv_eq_fderiv, inverseChartDerivative, mfderivWithin_univ] using! hcomp

/-- The actual induced metric in an actual inverse-chart frame is the ambient
Gram pairing of the actual ordinary inverse-chart derivative. -/
theorem inducedMetric_inverse_chart_pairing [FiniteDimensional ℝ E]
    (f : M → V) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ f)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓘(ℝ, E)) 𝓘(ℝ, V) f p))
    (a p : M) (hp : p ∈ (chartAt E a).source) (v w : E) :
    (inducedMetric f hf hinj).inner p
      (inverseChartDerivative (E := E) a p v) (inverseChartDerivative (E := E) a p w) =
      inner ℝ ((fderiv ℝ (f ∘ (chartAt E a).symm) ((chartAt E a) p)) v)
        ((fderiv ℝ (f ∘ (chartAt E a).symm) ((chartAt E a) p)) w) := by
  rw [inducedMetric_inner, fderiv_immersion_inverse_chart f hf a p hp]
  rfl

/-- The actual finite-basis coordinate matrix is exactly that ambient Gram. -/
theorem inducedMetric_chartGram [FiniteDimensional ℝ E]
    {ι : Type*} (e : Module.Basis ι ℝ E)
    (f : M → V) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ f)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓘(ℝ, E)) 𝓘(ℝ, V) f p))
    (a p : M) (hp : p ∈ (chartAt E a).source) (i j : ι) :
    metricChartGram (inducedMetric f hf hinj) e a p i j =
      inner ℝ ((fderiv ℝ (f ∘ (chartAt E a).symm) ((chartAt E a) p)) (e i))
        ((fderiv ℝ (f ∘ (chartAt E a).symm) ((chartAt E a) p)) (e j)) :=
  inducedMetric_inverse_chart_pairing f hf hinj a p hp (e i) (e j)

end NumStability.Geometry.Manifold.ImmersionChartMetric
