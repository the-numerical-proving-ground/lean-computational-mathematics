import ComputationalMathematics.Analysis.Geometry.CoordinateCoefficientRegularity
import ComputationalMathematics.Geometry.Manifold.BasisChartCoordinates
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Actual metric-derived coordinate geodesic spray

The acceleration is the negative literal metric-derived
Koszul coefficient. Its joint smoothness is proved by finite bilinear expansion
using checked coefficient regularity, and the pinned Picard theorem produces
actual local integral curves through every actual admissible position/velocity.
The original manifold atlas is specialized through its actual finite-basis Gram
metric, without installing model, metric or tangent-norm instances.

This leaf does NOT identify minimizing metric segments with these integral
curves. Smooth bootstrap, coordinate lifting, normal-neighborhood geometry or
minimizer-to-Euler--Lagrange regularity remain separate proof obligations.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle
open scoped Topology Manifold ContDiff Matrix BigOperators Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.RiemannianGeodesicSpray

open NumStability.Analysis.Geometry.CoordinateKoszul
open NumStability.Analysis.Geometry.CoordinateMetricDerivative
open NumStability.Analysis.Geometry.CoordinateCoefficientRegularity
open BasisChartCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Literal second-order metric equation, written as a first-order field. -/
def geodesicSpray (G : CoordinateVector ι → Matrix ι ι ℝ)
    (z : CoordinateVector ι × CoordinateVector ι) :
    CoordinateVector ι × CoordinateVector ι :=
  (z.2, -coordinateCoefficient G z.1 z.2 z.2)

private theorem reconstruct (u : CoordinateVector ι) :
    (∑ i, u i • (Pi.single i (1 : ℝ) : CoordinateVector ι)) = u := by
  ext j
  simp [Pi.single_apply]

private theorem bilinear_expansion
    (B : CoordinateVector ι →ₗ[ℝ] CoordinateVector ι →ₗ[ℝ] CoordinateVector ι)
    (u v : CoordinateVector ι) :
    B u v = ∑ i, ∑ j, u i • (v j • B (Pi.single i 1) (Pi.single j 1)) := by
  conv_lhs => rw [← reconstruct u, ← reconstruct v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact smul_comm (v j) (u i) _

set_option backward.isDefEq.respectTransparency false in
/-- Actual joint position/velocity smoothness follows from the actual metric,
not from an assumed smooth connection or acceleration field. -/
theorem geodesicSpray_contDiffOn (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ p ∈ S, (G p).PosDef) :
    ContDiffOn ℝ ∞ (geodesicSpray G) (S ×ˢ (univ : Set (CoordinateVector ι))) := by
  have hterm (i j : ι) : ContDiffOn ℝ ∞
      (fun z : CoordinateVector ι × CoordinateVector ι =>
        coordinateCoefficient G z.1 (Pi.single i 1) (Pi.single j 1))
      (S ×ˢ (univ : Set (CoordinateVector ι))) :=
    (coordinateCoefficient_eval_contDiffOn G S hS hG hpos
      (fun _ => Pi.single i 1) (fun _ => Pi.single j 1)
      contDiffOn_const contDiffOn_const).comp contDiffOn_fst (fun _ hz => hz.1)
  have hv (i : ι) : ContDiffOn ℝ ∞
      (fun z : CoordinateVector ι × CoordinateVector ι => z.2 i)
      (S ×ˢ (univ : Set (CoordinateVector ι))) := contDiffOn_pi.mp contDiffOn_snd i
  have hsum := ContDiffOn.sum (s := Finset.univ) (fun i _ =>
    ContDiffOn.sum (s := Finset.univ) (fun j _ => (hv i).smul ((hv j).smul (hterm i j))))
  have hdiag : ContDiffOn ℝ ∞
      (fun z : CoordinateVector ι × CoordinateVector ι =>
        coordinateCoefficient G z.1 z.2 z.2)
      (S ×ˢ (univ : Set (CoordinateVector ι))) := by
    convert hsum using 1
    funext z
    exact bilinear_expansion (coordinateCoefficient G z.1) z.2 z.2
  exact contDiffOn_snd.prodMk hdiag.neg

set_option backward.isDefEq.respectTransparency false in
/-- The pinned genuine local existence theorem is applied to the actual spray.
The returned curve remains in the actual metric domain on a neighborhood of
its initial time; no supplied geodesic/existence callback is a premise. -/
theorem exists_geodesicSpray_integralCurve
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ p ∈ S, (G p).PosDef)
    (p v : CoordinateVector ι) (hp : p ∈ S) (t₀ : ℝ) :
    ∃ α : ℝ → CoordinateVector ι × CoordinateVector ι,
      α t₀ = (p, v) ∧
      (∀ᶠ t in 𝓝 t₀, (α t).1 ∈ S) ∧
      ∃ ε > (0 : ℝ), ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasDerivAt α (geodesicSpray G (α t)) t := by
  have hdom : IsOpen (S ×ˢ (univ : Set (CoordinateVector ι))) := hS.prod isOpen_univ
  have hsmooth : ContDiffAt ℝ 1 (geodesicSpray G) (p, v) :=
    ((geodesicSpray_contDiffOn G S hS hG hpos).contDiffAt
      (hdom.mem_nhds ⟨hp, mem_univ v⟩)).of_le (by simp)
  obtain ⟨α, hα₀, ε, hε, hα⟩ :=
    hsmooth.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hct : ContinuousAt α t₀ :=
    (hα t₀ (by constructor <;> linarith)).continuousAt
  have hnb : ∀ᶠ t in 𝓝 t₀, α t ∈ S ×ˢ (univ : Set (CoordinateVector ι)) :=
    hct.eventually (by rw [hα₀]; exact hdom.mem_nhds ⟨hp, mem_univ v⟩)
  exact ⟨α, hα₀, hnb.mono (fun _ ht => ht.1), ε, hε, hα⟩

/-- The first component of the actual ODE is the actual velocity. -/
theorem position_hasDerivAt (G : CoordinateVector ι → Matrix ι ι ℝ)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (t : ℝ)
    (hα : HasDerivAt α (geodesicSpray G (α t)) t) :
    HasDerivAt (fun s => (α s).1) (α t).2 t := by
  exact (ContinuousLinearMap.fst ℝ (CoordinateVector ι) (CoordinateVector ι)).hasFDerivAt
    |>.comp_hasDerivAt t hα

/-- The second component is the genuine negative metric Koszul acceleration. -/
theorem velocity_hasDerivAt (G : CoordinateVector ι → Matrix ι ι ℝ)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (t : ℝ)
    (hα : HasDerivAt α (geodesicSpray G (α t)) t) :
    HasDerivAt (fun s => (α s).2) (-coordinateCoefficient G (α t).1 (α t).2 (α t).2) t := by
  exact (ContinuousLinearMap.snd ℝ (CoordinateVector ι) (CoordinateVector ι)).hasFDerivAt
    |>.comp_hasDerivAt t hα

section ActualMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- The actual original-manifold metric supplies the actual smooth spray in
EVERY genuine finite-basis chart. The original model and atlas are unchanged. -/
theorem basisGeodesicSpray_contDiffOn (e : Module.Basis ι ℝ E) (a : M) :
    ContDiffOn ℝ ∞ (geodesicSpray (basisCoordinateMetric g e a))
      (basisChartTarget e a ×ˢ (univ : Set (CoordinateVector ι))) :=
  geodesicSpray_contDiffOn _ _ (basisChartTarget_isOpen e a)
    (basisCoordinateMetric_contDiffOn g e a) (basisCoordinateMetric_posDef g e a)

set_option backward.isDefEq.respectTransparency false in
/-- Actual metric, chart, initial position and velocity give an actual local
coordinate geodesic ODE solution, including the empty finite basis. -/
theorem exists_basisGeodesicSpray_integralCurve (e : Module.Basis ι ℝ E) (a : M)
    (p v : CoordinateVector ι) (hp : p ∈ basisChartTarget e a) (t₀ : ℝ) :
    ∃ α : ℝ → CoordinateVector ι × CoordinateVector ι,
      α t₀ = (p, v) ∧
      (∀ᶠ t in 𝓝 t₀, (α t).1 ∈ basisChartTarget e a) ∧
      ∃ ε > (0 : ℝ), ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasDerivAt α (geodesicSpray (basisCoordinateMetric g e a) (α t)) t :=
  exists_geodesicSpray_integralCurve _ _ (basisChartTarget_isOpen e a)
    (basisCoordinateMetric_contDiffOn g e a) (basisCoordinateMetric_posDef g e a) p v hp t₀

end ActualMetric
end NumStability.Geometry.Manifold.RiemannianGeodesicSpray
