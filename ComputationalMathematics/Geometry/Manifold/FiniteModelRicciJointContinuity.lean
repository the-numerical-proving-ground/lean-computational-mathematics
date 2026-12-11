import ComputationalMathematics.Geometry.Manifold.FiniteModelRicciRegularity

/-!
# Joint continuity of actual Ricci on the actual tangent bundle

The actual inverse-chart tangent frame reconstructs every tangent vector.
Actual bilinearity therefore expresses Ricci through its proved smooth chart
coefficients. The actual tangent trivialization is continuous on its actual
source; its readout and actual base-chart coordinates make this finite
coefficient expansion jointly continuous. The resulting global theorem concerns
the existing tangent total space, not just smooth sections. No tangent norm,
new global instance, Ricci regularity profile or lower bound is supplied.
Every finite original model dimension, including zero, is retained.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelRicciJointContinuity

open ChartTangentFieldTransport BasisChartCoordinates FiniteModelCurvatureTensor
open FiniteModelRicciContraction FiniteModelRicciRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

section Readout
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual tangent vector is reconstructed in the actual basis chart
frame, with its genuine tangent-trivialization readout coefficients. -/
theorem basisReadout_reconstruct (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (v : TangentSpace (𝓘(ℝ, E)) p) :
    v = ∑ i, basisReadout e a p v i • basisChartLift e a (fun _ => Pi.single i 1) p := by
  apply (basisTangentEquiv e a p hp).injective
  rw [map_sum]
  simp only [map_smul, basisTangentEquiv_apply, basisReadout_basisChartLift e a p hp]
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
    ((Pi.basisFun ℝ ι).sum_repr (basisReadout e a p v)).symm

omit [DecidableEq ι] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual tangent readout is jointly continuous on the actual
trivialization source, using that actual trivialization's continuous map. -/
theorem basisReadout_continuousOn (e : Module.Basis ι ℝ E) (a : M) :
    ContinuousOn
      (fun z : TotalSpace E (fun p : M => TangentSpace (𝓘(ℝ, E)) p) => basisReadout e a z.proj z.2)
      ((π E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) ⁻¹' (chartAt E a).source) := by
  let τ := trivializationAt E (TangentSpace (𝓘(ℝ, E))) a
  have ht : ContinuousOn (fun z : TotalSpace E (fun p : M => TangentSpace (𝓘(ℝ, E)) p) =>
      e.equivFunL (τ z).2) τ.source :=
    e.equivFunL.continuous.comp_continuousOn τ.continuousOn.snd
  have hs : ((π E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) ⁻¹' (chartAt E a).source) ⊆ τ.source := by
    intro z hz
    exact τ.mem_source.mpr hz
  apply (ht.mono hs).congr
  intro z hz
  change e.equivFunL ((τ.continuousLinearMapAt ℝ z.proj) z.2) = e.equivFunL (τ z).2
  apply congrArg e.equivFunL
  change (τ.linearMapAt ℝ z.proj) z.2 = (τ z).2
  exact congrFun (τ.coe_linearMapAt_of_mem hz) z.2

end Readout

variable [FiniteDimensional ℝ E] [T2Space M]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Actual Ricci is its genuine finite coefficient expansion in every actual
basis chart, proved by actual tangent reconstruction and true bilinearity. -/
theorem ricci_eq_basisMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ E) (a p : M) (hp : p ∈ (chartAt E a).source)
    (u v : TangentSpace (𝓘(ℝ, E)) p) :
    ricci g p u v = ∑ i, ∑ j, basisReadout e a p u i * basisReadout e a p v j *
      basisRicciMatrix g e a (e.equivFunL ((chartAt E a) p)) i j := by
  change ricciBilinear g p u v = _
  conv_lhs => rw [basisReadout_reconstruct e a p hp u, basisReadout_reconstruct e a p hp v]
  simp only [map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, ricciBilinear_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [basisRicciMatrix_eq_ricci g e a p hp i j]
  ring

/-- The actual unaveraged Ricci quadratic function on the existing tangent
total space. No auxiliary tangent norm or bundle topology is installed. -/
def tangentRicciQuadratic (z : TotalSpace E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) : ℝ :=
  ricciQuadratic (E := E) (M := M) g z.proj z.2

@[simp] theorem tangentRicciQuadratic_mk (p : M) (v : TangentSpace (𝓘(ℝ, E)) p) :
    tangentRicciQuadratic (E := E) (M := M) g (TotalSpace.mk' E p v) = ricciQuadratic g p v := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Actual Ricci is jointly continuous on the full actual tangent chart
source, through actual continuous coefficients and actual trivialization. -/
theorem tangentRicciQuadratic_continuousOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ E) (a : M) :
    ContinuousOn (tangentRicciQuadratic (E := E) (M := M) g)
      ((π E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) ⁻¹' (chartAt E a).source) := by
  have hπ : Continuous (π E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) :=
    FiberBundle.continuous_proj E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)
  have hc : ContinuousOn
      (fun z : TotalSpace E (fun p : M => TangentSpace (𝓘(ℝ, E)) p) => e.equivFunL ((chartAt E a) z.proj))
      ((π E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) ⁻¹' (chartAt E a).source) :=
    e.equivFunL.continuous.comp_continuousOn
      ((chartAt E a).continuousOn.comp hπ.continuousOn (fun z hz => hz))
  have hm : MapsTo
      (fun z : TotalSpace E (fun p : M => TangentSpace (𝓘(ℝ, E)) p) => e.equivFunL ((chartAt E a) z.proj))
      ((π E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) ⁻¹' (chartAt E a).source) (basisChartTarget e a) := by
    intro z hz
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) z.proj)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hz
  have hH := (basisRicciMatrix_continuousOn g e a).comp hc hm
  have hv := basisReadout_continuousOn e a
  have hi (i : ι) := (continuous_apply i).comp_continuousOn hv
  have hij (i j : ι) := (continuous_apply j).comp_continuousOn
    ((continuous_apply i).comp_continuousOn hH)
  have hsum := continuousOn_finsetSum Finset.univ (fun i _ =>
    continuousOn_finsetSum Finset.univ (fun j _ => ((hi i).mul (hi j)).mul (hij i j)))
  apply hsum.congr
  intro z hz
  exact ricci_eq_basisMatrix g e a z.proj hz z.2 z.2

set_option backward.isDefEq.respectTransparency false in
/-- The actual Ricci quadratic function is globally jointly continuous on the
existing tangent bundle, from genuine local trivialization-source formulas. -/
theorem tangentRicciQuadratic_continuous : Continuous (tangentRicciQuadratic (E := E) (M := M) g) := by
  have hπ : Continuous (π E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) :=
    FiberBundle.continuous_proj E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz : z ∈ ((π E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) ⁻¹'
      (chartAt E z.proj).source) := mem_chart_source E z.proj
  exact ((tangentRicciQuadratic_continuousOn g (Module.finBasis ℝ E) z.proj) z hz).continuousAt
    (((chartAt E z.proj).open_source.preimage hπ).mem_nhds hz)

end NumStability.Geometry.Manifold.FiniteModelRicciJointContinuity
