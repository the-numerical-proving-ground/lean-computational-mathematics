import ComputationalMathematics.Geometry.Manifold.RiemannianMetricSegmentSpeed
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual a.e. metric-segment velocity and literal energy integral

The actual local a.e. interior speed and actual supplied-metric squared speed
are globalized using a countable open subcover of the REAL open interval.
Only countably many exceptional null sets are combined. The two endpoint
singletons have zero Lebesgue measure, so the same genuine identities hold
a.e. on the closed unit interval. The literal actual g-pairing of the actual
mfderiv velocity is therefore integrable there and its actual integral is the
square of the actual canonical endpoint distance. There is no assumed energy,
regularity, geodesic or heat profile. All finite dimensions including zero and
coincident endpoints are retained; original model/atlas/norms are unchanged.
The g-induced fiber norm is scoped only to actual path velocity statements.
No global smoothness of the clipped curve or smooth endpoint extension is
asserted. Energy minimality, weak Euler--Lagrange and genuine smooth minimizing
extension remain subsequent obligations.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace NumStability.Geometry.Manifold.RiemannianMetricSegmentEnergy

open CanonicalRiemannianDistance RiemannianMetricSegmentAEDerivative
open RiemannianMetricSegmentSpeed

/-- A countable open subcover of a real set permits only countably many
local null sets to be combined. No measurability of the predicate is needed. -/
private theorem ae_on_of_open_neighborhoods (μ : Measure ℝ) (S : Set ℝ) (P : ℝ → Prop)
    (hlocal : ∀ x : ℝ, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∀ᵐ t ∂μ, t ∈ U ∩ S → P t) :
    ∀ᵐ t ∂μ, t ∈ S → P t := by
  classical
  choose U hU hxU hAE using hlocal
  have hcover : S ⊆ ⋃ x : ℝ, U x := fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨r, hr, hrcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hU hcover
  have hall : ∀ᵐ t ∂μ, ∀ x ∈ r, t ∈ U x ∩ S → P t :=
    (ae_ball_iff hr).mpr (fun x _ => hAE x)
  filter_upwards [hall] with t ht hS
  obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp (hrcover hS)
  exact ht x hx ⟨htx, hS⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Global a.e. INTERIOR actual metric speed and actual squared speed, derived
from the actual local Rademacher/metric-segment identities. -/
theorem segment_velocity_ae_Ioo (x y : M) :
    letI : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
      ⟨g.toRiemannianMetric⟩
    ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 →
      ‖mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ)‖ =
          (canonicalEDist g x y).toReal ∧
      g.inner (segmentCurve g x y t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ)) =
          ((canonicalEDist g x y).toReal) ^ 2 := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  exact ae_on_of_open_neighborhoods volume (Ioo (0 : ℝ) 1) _
    (fun t₀ => segment_velocity_ae_near g (Module.finBasis ℝ E) x y t₀)

set_option backward.isDefEq.respectTransparency false in
/-- Removing only the two null endpoint singletons extends the actual
velocity identities a.e. to the closed interval; no endpoint derivative is
claimed pointwise. -/
theorem segment_velocity_ae_Icc (x y : M) :
    letI : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
      ⟨g.toRiemannianMetric⟩
    ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) 1 →
      ‖mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ)‖ =
          (canonicalEDist g x y).toReal ∧
      g.inner (segmentCurve g x y t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ)) =
          ((canonicalEDist g x y).toReal) ^ 2 := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  have hinterval : Ioo (0 : ℝ) 1 =ᵐ[volume] Icc (0 : ℝ) 1 :=
    Ioo_ae_eq_Icc' (measure_singleton (0 : ℝ)) (measure_singleton (1 : ℝ))
  filter_upwards [segment_velocity_ae_Ioo g x y, hinterval] with t ht hI hcc
  exact ht (hI.mpr hcc)

/-- The literal actual metric squared speed of the actual constructed
segment. This definition uses no norm replacement or a.e. representative. -/
def segmentEnergyDensity (x y : M) (t : ℝ) : ℝ :=
  g.inner (segmentCurve g x y t)
    (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ))
    (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (segmentCurve g x y) t (1 : ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- The actual energy density equals actual endpoint distance squared a.e.
under literal Lebesgue measure restricted to the closed unit interval. -/
theorem segmentEnergyDensity_ae_eq (x y : M) :
    segmentEnergyDensity g x y =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      (fun _ => ((canonicalEDist g x y).toReal) ^ 2) := by
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [segment_velocity_ae_Icc g x y] with t ht hcc
  exact (ht hcc).2

/-- Actual energy-density integrability follows from its proved actual a.e.
constant value and finite interval measure, not from a regularity profile. -/
theorem segmentEnergyDensity_integrable (x y : M) :
    IntegrableOn (segmentEnergyDensity g x y) (Icc (0 : ℝ) 1) volume := by
  have hi : IntegrableOn (fun _ : ℝ => ((canonicalEDist g x y).toReal) ^ 2)
      (Icc (0 : ℝ) 1) volume := continuousOn_const.integrableOn_Icc
  exact hi.congr (segmentEnergyDensity_ae_eq g x y).symm

/-- The actual literal metric energy integral on the unit interval is the
square of the actual canonical endpoint distance, including distance zero. -/
theorem segmentEnergyDensity_integral (x y : M) :
    (∫ t in Icc (0 : ℝ) 1, segmentEnergyDensity g x y t) =
      ((canonicalEDist g x y).toReal) ^ 2 := by
  rw [integral_congr_ae (segmentEnergyDensity_ae_eq g x y), setIntegral_const,
    Real.volume_real_Icc_of_le zero_le_one]
  simp only [sub_zero, one_smul]

end NumStability.Geometry.Manifold.RiemannianMetricSegmentEnergy
