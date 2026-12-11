import ComputationalMathematics.Geometry.Manifold.RiemannianGeodesicSmoothCurve
import ComputationalMathematics.Analysis.Geometry.CoordinateMetricCompatibility
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Actual metric energy conservation for the metric-derived spray

Literal coordinate kinetic energy is differentiated by real product rules.
The actual metric-derived Koszul compatibility cancels its three contributions
along the actual spray ODE, so the actual mean-value theorem yields constant
energy. Actual basis/chart lifting identifies it with the supplied metric's
pairing on the actual lifted velocity, using the unchanged original tangent
carrier and atlas. No energy/geodesic/minimization profile is assumed.
All finite dimensions including zero are retained. Local minimizing regularity
and the minimizing metric segment identification remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle
open scoped Topology Manifold ContDiff Matrix BigOperators Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.RiemannianGeodesicEnergy

open NumStability.Analysis.Geometry.CoordinateKoszul
open NumStability.Analysis.Geometry.CoordinateMetricDerivative
open RiemannianGeodesicSpray RiemannianGeodesicSmoothCurve BasisChartCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual squared speed for the actual coordinate metric. -/
def metricEnergy (G : CoordinateVector ι → Matrix ι ι ℝ)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (t : ℝ) : ℝ :=
  (α t).2 ⬝ᵥ (G (α t).1 *ᵥ (α t).2)

set_option backward.isDefEq.respectTransparency false in
/-- Genuine product/chain rules and the actual Koszul identity force zero
energy derivative along the literal actual spray equation. -/
theorem metricEnergy_hasDerivAt_zero
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (t : ℝ)
    (hG : DifferentiableAt ℝ G (α t).1) (hp : (G (α t).1).PosDef)
    (hS : ∀ᶠ q in 𝓝 (α t).1, (G q).IsSymm)
    (hα : HasDerivAt α (geodesicSpray G (α t)) t) :
    HasDerivAt (metricEnergy G α) 0 t := by
  let p := (α t).1
  let v := (α t).2
  let a := -coordinateCoefficient G p v v
  let D := fderiv ℝ G p v
  have hv := velocity_hasDerivAt G α t hα
  have hq := position_hasDerivAt G α t hα
  have hm : HasDerivAt (fun s => G (α s).1) D t :=
    hG.hasFDerivAt.comp_hasDerivAt t hq
  have hvc (i : ι) : HasDerivAt (fun s => (α s).2 i) (a i) t :=
    hasDerivAt_pi.mp hv i
  have hmc (i j : ι) : HasDerivAt (fun s => G (α s).1 i j) (D i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hm i) j
  have ht (i j : ι) := ((hvc i).mul (hmc i j)).mul (hvc j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => ht i j))
  have hΓ := coordinateCoefficient_metric_compatibility G p hp hG hS v v v
  rw [metricDerivative_apply] at hΓ
  have hz : a ⬝ᵥ (G p *ᵥ v) + v ⬝ᵥ (D *ᵥ v) + v ⬝ᵥ (G p *ᵥ a) = 0 := by
    dsimp only [a, D]
    simp only [neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg]
    linarith
  have hformula : (∑ i, ∑ j,
      ((a i * G p i j + v i * D i j) * v j + v i * G p i j * a j)) =
      a ⬝ᵥ (G p *ᵥ v) + v ⬝ᵥ (D *ᵥ v) + v ⬝ᵥ (G p *ᵥ a) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, add_mul,
      Finset.sum_add_distrib, mul_assoc]
  have hzero : (∑ i, ∑ j,
      ((a i * G p i j + v i * D i j) * v j + v i * G p i j * a j)) = 0 :=
    hformula.trans hz
  convert hsum using 1
  · funext s
    simp only [metricEnergy, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.mul_apply, mul_assoc]
  · exact hzero.symm

set_option backward.isDefEq.respectTransparency false in
/-- Actual zero derivative and the genuine convex mean-value theorem give
constant metric energy on every actual solution interval. -/
theorem metricEnergy_eq_on_interval
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ p ∈ S, (G p).PosDef)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (l u : ℝ)
    (hmem : ∀ t ∈ Icc l u, (α t).1 ∈ S)
    (hα : ∀ t ∈ Icc l u, HasDerivAt α (geodesicSpray G (α t)) t)
    (s t : ℝ) (hs : s ∈ Icc l u) (ht : t ∈ Icc l u) :
    metricEnergy G α s = metricEnergy G α t := by
  have hz (q : ℝ) (hq : q ∈ Icc l u) : HasDerivAt (metricEnergy G α) 0 q := by
    have hd : DifferentiableAt ℝ G (α q).1 :=
      ((hG.contDiffAt (hS.mem_nhds (hmem q hq))).differentiableAt (by simp))
    apply metricEnergy_hasDerivAt_zero G α q hd (hpos _ (hmem q hq)) ?_ (hα q hq)
    filter_upwards [hS.mem_nhds (hmem q hq)] with p hp
    apply Matrix.IsSymm.ext
    intro i j
    simpa only [star_trivial] using (hpos p hp).isHermitian.apply i j
  have hn := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := (0 : ℝ)) (f' := fun _ => (0 : ℝ))
    (fun q hq => (hz q hq).hasDerivWithinAt)
    (fun q hq => by simp only [norm_zero, le_refl]) (convex_Icc l u) hs ht
  have he : metricEnergy G α t - metricEnergy G α s = 0 :=
    norm_le_zero_iff.mp (by simpa only [zero_mul] using hn)
  exact (sub_eq_zero.mp he).symm

section ActualMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

/-- Actual velocity lifted into the original actual tangent carrier. -/
def liftedVelocity (e : Module.Basis ι ℝ E) (a : M)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (t : ℝ) :
    TangentSpace (𝓘(ℝ, E)) (liftedCurve e a α t) :=
  basisChartLift e a (fun _ => (α t).2) (liftedCurve e a α t)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
/-- The genuine coordinate energy is the supplied metric's actual pairing
on the actual inverse-chart lifted velocity. No tangent norm is installed. -/
theorem metricEnergy_eq_actualMetric (e : Module.Basis ι ℝ E) (a : M)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (t : ℝ)
    (ht : (α t).1 ∈ basisChartTarget e a) :
    metricEnergy (basisCoordinateMetric g e a) α t =
      g.inner (liftedCurve e a α t) (liftedVelocity e a α t) (liftedVelocity e a α t) := by
  have hsrc : liftedCurve e a α t ∈ (chartAt E a).source :=
    (chartAt E a).map_target ht
  symm
  unfold liftedVelocity
  rw [metric_pairing_basisCoordinates g e a _ hsrc,
    basisReadout_basisChartLift e a _ hsrc,
    liftedCurve_coordinates e a α t ht]
  rfl

end ActualMetric
end NumStability.Geometry.Manifold.RiemannianGeodesicEnergy
