import ComputationalMathematics.Analysis.InnerProductSpace.GramDensity
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Ring

/-!
# Actual inverse-chart frames and Gram-density transitions

This module uses actual chartAt maps of the given smooth manifold.
Their actual inverse identities and manifold chain rule prove the transition
derivative identity. Coordinates in a finite model basis then give the actual
inverse-chart frame change and its bilinear Gram/density congruence. The
pointwise bilinear form is ordinary tangent metric data: no Jacobian/frame
covariance, volume measure, heat or concentration profile is assumed.
No model/tangent norm or global instance is changed; empty bases are allowed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff BigOperators
namespace NumStability.Geometry.Manifold.ChartGramTransition

private theorem bilinear_frame_change {ι F : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F] (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (v : ι → F) (J : Matrix ι ι ℝ) :
    ((fun i j => B (∑ k, J k i • v k) (∑ k, J k j • v k)) : Matrix ι ι ℝ) =
      J.transpose * Matrix.of (fun i j => B (v i) (v j)) * J := by
  ext i j
  rw [Matrix.mul_assoc]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The actual inverse-chart derivative, read in the actual underlying
tangent model. Source membership is used in the proved identities below. -/
def inverseChartDerivative (a p : M) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a).symm ((chartAt E a) p)

/-- The actual derivative of the actual transition c_a o c_b.symm at c_b(p). -/
def chartTransitionDerivative (a b p : M) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E a) ∘ (chartAt E b).symm) ((chartAt E b) p)

variable [IsManifold (𝓘(ℝ, E)) ∞ M]
local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

private theorem mdiff_chart (a p : M) (hp : p ∈ (chartAt E a).source) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a) p :=
  mdifferentiableAt_atlas (I := 𝓘(ℝ, E)) (chart_mem_atlas E a) hp

private theorem mdiff_chart_symm (a : M) (y : E) (hy : y ∈ (chartAt E a).target) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a).symm y :=
  mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) (chart_mem_atlas E a) hy

/-- The actual inverse-chart identity differentiated on the actual source. -/
theorem inverseChartDerivative_comp_chart (a p : M) (hp : p ∈ (chartAt E a).source) :
    (inverseChartDerivative (E := E) a p).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a) p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  have heq : ((chartAt E a).symm ∘ (chartAt E a)) =ᶠ[𝓝 p] (id : M → M) := by
    filter_upwards [(chartAt E a).open_source.mem_nhds hp] with q hq
    exact (chartAt E a).left_inv hq
  have h := heq.mfderiv_eq (E := E) (E' := E) (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp (E := E) (E' := E) (E'' := E)
    (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) p (mdiff_chart_symm a _ ((chartAt E a).map_source hp))
    (mdiff_chart a p hp), mfderiv_id] at h
  exact h

/-- Genuine manifold chain rule for the actual atlas transition. -/
theorem chartTransitionDerivative_eq_comp (a b p : M)
    (ha : p ∈ (chartAt E a).source) (hb : p ∈ (chartAt E b).source) :
    chartTransitionDerivative (E := E) a b p =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a) p : E →L[ℝ] E).comp (inverseChartDerivative (E := E) b p) := by
  have hca : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a)
      ((chartAt E b).symm ((chartAt E b) p)) := by
    rw [(chartAt E b).left_inv hb]
    exact mdiff_chart a p ha
  have h := mfderiv_comp (E := E) (E' := E) (E'' := E)
    (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) ((chartAt E b) p) hca
    (mdiff_chart_symm b _ ((chartAt E b).map_source hb))
  rw [(chartAt E b).left_inv hb] at h
  exact h

/-- Actual inverse-chart derivatives obey the transition identity as a
CONCLUSION of atlas inverse identities and the actual chain rule. -/
theorem inverseChartDerivative_comp_transition (a b p : M)
    (ha : p ∈ (chartAt E a).source) (hb : p ∈ (chartAt E b).source) :
    (inverseChartDerivative (E := E) a p).comp (chartTransitionDerivative (E := E) a b p) =
      inverseChartDerivative (E := E) b p := by
  rw [chartTransitionDerivative_eq_comp (E := E) a b p ha hb]
  calc
    _ = ((inverseChartDerivative (E := E) a p).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a) p : E →L[ℝ] E)).comp (inverseChartDerivative (E := E) b p) := rfl
    _ = _ := by
      rw [inverseChartDerivative_comp_chart (E := E) a p ha]
      ext v
      rfl

section FiniteCoordinates
variable {ι : Type*} [Fintype ι]

/-- The literal coordinates of the actual transition derivative in the
supplied finite model basis. No global manifold frame is selected. -/
def chartTransitionMatrix (e : Module.Basis ι ℝ E) (a b p : M) : Matrix ι ι ℝ :=
  fun i j => e.repr (chartTransitionDerivative (E := E) a b p (e j)) i

/-- The actual inverse-chart coordinate vectors change by the actual
transition derivative matrix. No such formula is supplied as a hypothesis. -/
theorem inverseChartFrame_transition (e : Module.Basis ι ℝ E) (a b p : M)
    (ha : p ∈ (chartAt E a).source) (hb : p ∈ (chartAt E b).source) (j : ι) :
    inverseChartDerivative (E := E) b p (e j) =
      ∑ i, chartTransitionMatrix e a b p i j • inverseChartDerivative (E := E) a p (e i) := by
  have h := congrArg (fun T : E →L[ℝ] E => T (e j))
    (inverseChartDerivative_comp_transition (E := E) a b p ha hb)
  change inverseChartDerivative (E := E) a p (chartTransitionDerivative (E := E) a b p (e j)) =
    inverseChartDerivative (E := E) b p (e j) at h
  calc
    _ = inverseChartDerivative (E := E) a p (chartTransitionDerivative (E := E) a b p (e j)) := h.symm
    _ = inverseChartDerivative (E := E) a p (∑ i, chartTransitionMatrix e a b p i j • e i) := by
      dsimp only [chartTransitionMatrix]
      rw [e.sum_repr]
    _ = _ := by simp only [map_sum, map_smul]

/-- Evaluate an ordinary actual tangent bilinear form on the actual
inverse-chart frames. The actual transition Gram covariance is proved here,
not assumed as chart/Jacobian data. Using an algebraic form avoids imposing
another tangent norm merely to state this pointwise identity. -/
theorem chartGram_transition (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (e : Module.Basis ι ℝ E) (a b p : M)
    (ha : p ∈ (chartAt E a).source) (hb : p ∈ (chartAt E b).source) :
    ((fun i j => B (inverseChartDerivative (E := E) b p (e i)) (inverseChartDerivative (E := E) b p (e j))) : Matrix ι ι ℝ) =
      (chartTransitionMatrix e a b p).transpose *
        Matrix.of (fun i j => B (inverseChartDerivative (E := E) a p (e i)) (inverseChartDerivative (E := E) a p (e j))) *
          chartTransitionMatrix e a b p := by
  calc
    _ = (fun i j =>
        B (∑ k, chartTransitionMatrix e a b p k i • inverseChartDerivative (E := E) a p (e k))
          (∑ k, chartTransitionMatrix e a b p k j • inverseChartDerivative (E := E) a p (e k))) := by
      ext i j
      rw [inverseChartFrame_transition e a b p ha hb i,
        inverseChartFrame_transition e a b p ha hb j]
    _ = _ := bilinear_frame_change B (fun i => inverseChartDerivative (E := E) a p (e i))
      (chartTransitionMatrix e a b p)

variable [DecidableEq ι]

/-- Actual square-root Gram density transforms by the actual absolute
transition Jacobian determinant, including the empty finite model case. -/
theorem sqrt_det_chartGram_transition (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (e : Module.Basis ι ℝ E) (a b p : M)
    (ha : p ∈ (chartAt E a).source) (hb : p ∈ (chartAt E b).source) :
    Real.sqrt (Matrix.det (fun i j =>
      B (inverseChartDerivative (E := E) b p (e i)) (inverseChartDerivative (E := E) b p (e j)))) =
      |(chartTransitionMatrix e a b p).det| * Real.sqrt (Matrix.det (fun i j =>
        B (inverseChartDerivative (E := E) a p (e i)) (inverseChartDerivative (E := E) a p (e j)))) := by
  rw [chartGram_transition B e a b p ha hb]
  exact NumStability.Analysis.InnerProductSpace.GramDensity.sqrt_det_congruence _ _

end FiniteCoordinates
end NumStability.Geometry.Manifold.ChartGramTransition
