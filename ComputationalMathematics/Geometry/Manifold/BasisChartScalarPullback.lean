import ComputationalMathematics.Geometry.Manifold.BasisChartDifferentialTransport

/-!
# Actual smooth scalar pullbacks through the original finite-basis chart

A genuine smooth coordinate scalar is pulled back through
the actual original chart and fixed finite basis. Smoothness on the actual chart
source and its exact original-tangent differential are proved by existing chain
rules and actual chart inverse identities. No model or norm is changed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace NumStability.Geometry.Manifold.BasisChartScalarPullback

open BasisChartCoordinates BasisChartDifferentialTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ,E)) ∞ M] {ι : Type*} [Fintype ι]

local instance manifoldOne : IsManifold (𝓘(ℝ,E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Literal pullback through the existing original chart and basis coordinates. -/
def scalarPullback (e : Module.Basis ι ℝ E) (a : M) (F : (ι → ℝ) → ℝ) (p : M) : ℝ :=
  F (e.equivFunL ((chartAt E a) p))

/-- The actual scalar pullback is genuinely smooth on the actual chart source. -/
theorem scalarPullback_contMDiffOn (e : Module.Basis ι ℝ E) (a : M)
    (F : (ι → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContMDiffOn (𝓘(ℝ,E)) 𝓘(ℝ) ∞ (scalarPullback e a F) (chartAt E a).source := by
  have hc : ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,ι → ℝ)) ∞
      (fun p => e.equivFunL ((chartAt E a) p)) (chartAt E a).source :=
    e.equivFunL.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (I := 𝓘(ℝ,E)))
  exact hF.contMDiff.comp_contMDiffOn hc

/-- The actual original tangent differential is exactly the original coordinate
derivative applied to the true tangent chart readout. -/
theorem scalarPullback_mfderiv_apply (e : Module.Basis ι ℝ E) (a : M)
    (F : (ι → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) (p : M)
    (hp : p ∈ (chartAt E a).source) (v : E) :
    id (α := ℝ) (mfderiv (𝓘(ℝ,E)) 𝓘(ℝ) (scalarPullback e a F) p v) =
      fderiv ℝ F (e.equivFunL ((chartAt E a) p)) (basisReadout e a p v) := by
  have hf : MDifferentiableAt (𝓘(ℝ,E)) 𝓘(ℝ) (scalarPullback e a F) p :=
    ((scalarPullback_contMDiffOn e a F hF p hp).contMDiffAt
      ((chartAt E a).open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have heq : basisCoordinateFunction e a (scalarPullback e a F) =ᶠ[
      𝓝 (e.equivFunL ((chartAt E a) p))] F := by
    filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with y hy
    change F (e.equivFunL ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm y)))) = F y
    rw [(chartAt E a).right_inv hy, e.equivFunL.apply_symm_apply]
  have ht := basisCoordinateFunction_fderiv_apply e a p hp (scalarPullback e a F) hf v
  rw [heq.fderiv_eq] at ht
  exact ht.symm

end NumStability.Geometry.Manifold.BasisChartScalarPullback
