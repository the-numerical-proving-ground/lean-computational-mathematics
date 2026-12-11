import ComputationalMathematics.Geometry.Manifold.FiniteModelCovariantHessian
import ComputationalMathematics.Geometry.Manifold.MetricChartDensity
import ComputationalMathematics.Analysis.InnerProductSpace.MetricSelfAdjointTrace

/-!
# Actual Hessian self-adjointness and metric square trace

Genuine smooth point probes transfer the proved
Hessian symmetry to actual tangent values. The actual inverse-chart frame
provides an ordinary finite basis of the original tangent carrier; its Gram
matrix is the existing actual positive metricChartGram. The literal Hessian
endomorphism square trace equals the genuine inverse-Gram metric contraction
and is nonnegative. Thus it has the metric Hilbert-Schmidt-square meaning,
not the square norm of the unchanged model-space operator norm.

No norm is installed on the original model or its tangent aliases, and no
orthonormal frame, positivity, Hessian-square or Bochner profile is supplied.
All finite dimensions including zero are retained. Moving-metric trace
differentiation and the complete Bochner identity remain separate.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelHessianSquare

open NumStability.Analysis.Geometry
open NumStability.Analysis.InnerProductSpace.MetricSelfAdjointTrace
open FiniteModelCovariantHessian MetricChartDensity ChartGramTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
private def actualMetricBilinear (p : M) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp
    (g.inner p : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap

section ActualFrame
variable {ι : Type*}

set_option backward.isDefEq.respectTransparency false in
private def actualChartBasis (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) : Module.Basis ι ℝ E :=
  (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).basisAt e hp

set_option backward.isDefEq.respectTransparency false in
private theorem actualChartBasis_apply (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (i : ι) :
    actualChartBasis e a p hp i = inverseChartDerivative (E := E) a p (e i) := by
  have hp' : p ∈ (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).baseSet := hp
  calc
    _ = (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).localFrame e i p := by
      exact (Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ e hp').symm
    _ = _ := localFrame_eq_inverseChartFrame e a p hp i

set_option backward.isDefEq.respectTransparency false in
private theorem chartGram_eq_actualMetricBilinear (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (i j : ι) :
    metricChartGram g e a p i j =
      actualMetricBilinear g p (actualChartBasis e a p hp i) (actualChartBasis e a p hp j) := by
  rw [actualChartBasis_apply e a p hp i, actualChartBasis_apply e a p hp j]
  rfl

end ActualFrame

variable [FiniteDimensional ℝ E]

/-- The actual metric Hessian square is the square trace of its actual
direction endomorphism. Its metric contraction and positivity are proved below. -/
def hessianSquareTrace (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (p : M) : ℝ :=
  LinearMap.trace ℝ E (hessianEndomorphism g f p * hessianEndomorphism g f p)

section BasisMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual Hessian direction endomorphism in the existing actual
inverse-chart basis. There is no changed metric or coordinate norm. -/
def actualHessianMatrix (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) : Matrix ι ι ℝ :=
  LinearMap.toMatrix (actualChartBasis e a p hp) (actualChartBasis e a p hp)
    (hessianEndomorphism g f p)

end BasisMatrix

variable [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth point probes and proved Hessian symmetry yield genuine
metric self-adjointness of the actual direction endomorphism on every fiber. -/
theorem hessianEndomorphism_selfAdjoint
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (p : M) (u v : E) :
    g.inner p (hessianEndomorphism g f p u) v =
      g.inner p u (hessianEndomorphism g f p v) := by
  obtain ⟨U, hU⟩ := RiemannianConnectionUniqueness.exists_smoothTangentField_value
    (E := E) (M := M) p u
  obtain ⟨V, hV⟩ := RiemannianConnectionUniqueness.exists_smoothTangentField_value
    (E := E) (M := M) p v
  have hh := hessian_symmetric g f U V p
  rw [← hessianLinearMap_on_fields g f U V p,
    ← hessianLinearMap_on_fields g f V U p] at hh
  change g.inner p (hessianEndomorphism g f p (U p)) (V p) =
    g.inner p (hessianEndomorphism g f p (V p)) (U p) at hh
  rw [hU, hV] at hh
  exact hh.trans (g.symm p _ _)

section AnyActualBasis
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- The actual metric Gram and Hessian matrix satisfy the literal
self-adjoint matrix identity in every genuine actual basis/chart. -/
theorem actualHessianMatrix_selfAdjoint (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    (actualHessianMatrix g e a p hp f).transpose * metricChartGram g e a p =
      metricChartGram g e a p * actualHessianMatrix g e a p hp f := by
  exact matrix_selfAdjoint_of_gram (actualChartBasis e a p hp) (actualMetricBilinear g p)
    (metricChartGram g e a p) (chartGram_eq_actualMetricBilinear g e a p hp)
    (hessianEndomorphism g f p) (hessianEndomorphism_selfAdjoint g f p)

set_option backward.isDefEq.respectTransparency false in
/-- Every actual positive metric Gram computes the same actual Hessian
square trace as the inverse-Gram metric Hilbert-Schmidt contraction. -/
theorem hessianSquareTrace_eq_gram_contraction (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    hessianSquareTrace g f p =
      ((metricChartGram g e a p)⁻¹ *
        ((actualHessianMatrix g e a p hp f).transpose * metricChartGram g e a p *
          actualHessianMatrix g e a p hp f)).trace := by
  exact square_trace_eq_metric_contraction (actualChartBasis e a p hp) (actualMetricBilinear g p)
    (metricChartGram g e a p) (metricChartGram_posDef g e a p hp)
    (chartGram_eq_actualMetricBilinear g e a p hp) (hessianEndomorphism g f p)
    (hessianEndomorphism_selfAdjoint g f p)

end AnyActualBasis

set_option backward.isDefEq.respectTransparency false in
/-- Genuine actual Gram positivity and metric self-adjointness prove the
actual Hessian square trace nonnegative, retaining finite dimension zero. -/
theorem hessianSquareTrace_nonneg
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (p : M) :
    0 ≤ hessianSquareTrace g f p := by
  rw [hessianSquareTrace_eq_gram_contraction g (Module.finBasis ℝ E) p p
    (mem_chart_source E p) f]
  exact matrix_metric_contraction_nonneg _ _
    (metricChartGram_posDef g (Module.finBasis ℝ E) p p (mem_chart_source E p))


end NumStability.Geometry.Manifold.FiniteModelHessianSquare
