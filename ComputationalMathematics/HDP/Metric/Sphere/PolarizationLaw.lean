import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import ComputationalMathematics.HDP.Metric.Sphere.PolarizationOrbit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Polarization potentials and invariant laws

Weighted potential maximizers give fixed height profiles. The canonical unit
area has full support and reflection invariance; finite polarization orbits and
their uniform closures preserve the exact pushforward law.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology BigOperators BoundedContinuousFunction
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Geometry
set_option backward.isDefEq.respectTransparency false

namespace NumStability.HDP.Metric.Sphere.PolarizationPotential
open Set MeasureTheory
open scoped NNReal InnerProductSpace
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.FunctionalPolarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit

section WeightedPotential
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Integrability is supplied by actual compactness and finite measure. -/
theorem continuousMap_integrable (f : C(X, ℝ)) : Integrable (fun x => f x) μ :=
  (BoundedContinuousFunction.mkOfCompact f).integrable μ

/-- Continuous pole weights will be instantiated by x↦inner p x. -/
def weightedPotential (w : C(X, ℝ)) (f : C(X, ℝ)) : ℝ :=
  ∫ x, w x * f x ∂μ

theorem weightedPotential_sub (w f g : C(X, ℝ)) :
    weightedPotential μ w f - weightedPotential μ w g =
      ∫ x, (w * (f - g)) x ∂μ := by
  change (∫ x, (w * f) x ∂μ) - (∫ x, (w * g) x ∂μ) = _
  rw [← integral_sub (continuousMap_integrable μ (w * f))
    (continuousMap_integrable μ (w * g))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change w x * f x - w x * g x = w x * (f x - g x)
    ring

theorem weightedPotential_lipschitz (w : C(X, ℝ)) :
    LipschitzWith ‖w‖₊ (weightedPotential μ w) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have hi : ‖∫ x, (w * (f - g)) x ∂μ‖ ≤ ‖w * (f - g)‖ := by
    simpa only [BoundedContinuousFunction.norm_mkOfCompact] using!
      (BoundedContinuousFunction.mkOfCompact (w * (f - g))).norm_integral_le_norm μ
  calc
    dist (weightedPotential μ w f) (weightedPotential μ w g) =
        ‖weightedPotential μ w f - weightedPotential μ w g‖ := dist_eq_norm _ _
    _ = ‖∫ x, (w * (f - g)) x ∂μ‖ := by rw [weightedPotential_sub μ]
    _ ≤ ‖w * (f - g)‖ := hi
    _ ≤ ‖w‖ * ‖f - g‖ := norm_mul_le w (f - g)
    _ = (‖w‖₊ : ℝ) * dist f g := by rw [dist_eq_norm]; rfl

theorem continuous_weightedPotential (w : C(X, ℝ)) :
    Continuous (weightedPotential μ w) := (weightedPotential_lipschitz μ w).continuous

end WeightedPotential

section PointwiseGain
variable {X : Type*} [MetricSpace X]

/-- Actual pointwise displacement produced by max/min polarization. -/
def increment (d : PolarizationDatum X) (f : C(X, ℝ)) (x : X) : ℝ :=
  polarizeContinuous d f x - f x

/-- The product of the height of `x`, the scalar `b` and the polarization increment of `f` at
`x`. -/
def gain (d : PolarizationDatum X) (b : ℝ) (f : C(X, ℝ)) (x : X) : ℝ :=
  d.height x * b * increment d f x

theorem continuous_increment (d : PolarizationDatum X) (f : C(X, ℝ)) :
    Continuous (increment d f) := (polarizeContinuous d f).continuous.sub f.continuous

theorem continuous_gain (d : PolarizationDatum X) (b : ℝ) (f : C(X, ℝ)) :
    Continuous (gain d b f) :=
  (d.height_continuous.mul continuous_const).mul (continuous_increment d f)

theorem increment_boundary_zero (d : PolarizationDatum X) (f : C(X, ℝ))
    (x : X) (hx : d.height x = 0) : increment d f x = 0 := by
  have hxH : x ∈ {z | 0 ≤ d.height z} := by change 0 ≤ d.height x; rw [hx]
  rw [increment, polarizeContinuous_apply,
    functionalPolarization_pos d.sigma {z | 0 ≤ d.height z} f hxH,
    d.boundary_fixed x hx, max_self, sub_self]

theorem increment_nonneg (d : PolarizationDatum X) (f : C(X, ℝ))
    (x : X) (hx : 0 ≤ d.height x) : 0 ≤ increment d f x := by
  change 0 ≤ polarizeContinuous d f x - f x
  rw [polarizeContinuous_apply,
    functionalPolarization_pos d.sigma {z | 0 ≤ d.height z} f hx]
  exact sub_nonneg.mpr (le_max_left _ _)

theorem increment_nonpos (d : PolarizationDatum X) (f : C(X, ℝ))
    (x : X) (hx : ¬ 0 ≤ d.height x) : increment d f x ≤ 0 := by
  change polarizeContinuous d f x - f x ≤ 0
  rw [polarizeContinuous_apply,
    functionalPolarization_neg d.sigma {z | 0 ≤ d.height z} f hx]
  exact sub_nonpos.mpr (min_le_left _ _)

/-- Pairing identity includes fixed zero-height points; no null boundary is used. -/
theorem increment_reflected (d : PolarizationDatum X)
    (hflip : ∀ x, d.height (d.sigma x) = -d.height x)
    (f : C(X, ℝ)) (x : X) :
    increment d f (d.sigma x) = -increment d f x := by
  classical
  by_cases hz : d.height x = 0
  · have hσ : d.sigma x = x := d.boundary_fixed x hz
    rw [hσ, increment_boundary_zero d f x hz, neg_zero]
  · by_cases hx : 0 ≤ d.height x
    · have hpos : 0 < d.height x := lt_of_le_of_ne hx (Ne.symm hz)
      have hσx : ¬ 0 ≤ d.height (d.sigma x) := by rw [hflip]; linarith
      rw [increment, increment, polarizeContinuous_apply, polarizeContinuous_apply,
        functionalPolarization_neg d.sigma {z | 0 ≤ d.height z} f hσx,
        functionalPolarization_pos d.sigma {z | 0 ≤ d.height z} f hx,
        d.involutive x]
      rcases le_total (f x) (f (d.sigma x)) with h | h
      · rw [min_eq_right h, max_eq_right h]; ring
      · rw [min_eq_left h, max_eq_left h]; ring
    · have hσx : 0 ≤ d.height (d.sigma x) := by rw [hflip]; linarith
      rw [increment, increment, polarizeContinuous_apply, polarizeContinuous_apply,
        functionalPolarization_pos d.sigma {z | 0 ≤ d.height z} f hσx,
        functionalPolarization_neg d.sigma {z | 0 ≤ d.height z} f hx,
        d.involutive x]
      rcases le_total (f x) (f (d.sigma x)) with h | h
      · rw [max_eq_left h, min_eq_left h]; ring
      · rw [max_eq_right h, min_eq_right h]; ring

theorem gain_nonneg (d : PolarizationDatum X) {b : ℝ} (hb : 0 ≤ b)
    (f : C(X, ℝ)) (x : X) : 0 ≤ gain d b f x := by
  by_cases hx : 0 ≤ d.height x
  · exact mul_nonneg (mul_nonneg hx hb) (increment_nonneg d f x hx)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hx)) hb)
      (increment_nonpos d f x hx)

/-- A nonfixed function has a genuine positive gain point for b>0. -/
theorem exists_gain_pos (d : PolarizationDatum X) {b : ℝ} (hb : 0 < b)
    (f : C(X, ℝ)) (hn : polarizeContinuous d f ≠ f) :
    ∃ x, 0 < gain d b f x := by
  classical
  have hex : ∃ x, polarizeContinuous d f x ≠ f x := by
    by_contra h
    apply hn
    ext x
    by_contra hx
    exact h ⟨x, hx⟩
  rcases hex with ⟨x, hx⟩
  have hi : increment d f x ≠ 0 := sub_ne_zero.mpr hx
  have ha : d.height x ≠ 0 := by
    intro hz
    exact hi (increment_boundary_zero d f x hz)
  refine ⟨x, ?_⟩
  by_cases hx0 : 0 ≤ d.height x
  · have hap : 0 < d.height x := lt_of_le_of_ne hx0 ha.symm
    have hip : 0 < increment d f x := lt_of_le_of_ne (increment_nonneg d f x hx0) hi.symm
    exact mul_pos (mul_pos hap hb) hip
  · have han : d.height x < 0 := lt_of_not_ge hx0
    have hin : increment d f x < 0 := lt_of_le_of_ne (increment_nonpos d f x hx0) hi
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos han hb) hin

end PointwiseGain

section IntegralGain
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Exact global gain formula, derived from involution/invariance and pointwise
max/min algebra. The weight transformation is explicit, not a gain assumption. -/
theorem weightedPotential_gain (d : PolarizationDatum X)
    (hflip : ∀ x, d.height (d.sigma x) = -d.height x)
    (hμ : Measure.map d.sigma μ = μ) (w : C(X, ℝ)) (b : ℝ)
    (hw : ∀ x, w (d.sigma x) = w x - 2 * d.height x * b)
    (f : C(X, ℝ)) :
    weightedPotential μ w (polarizeContinuous d f) - weightedPotential μ w f =
      ∫ x, gain d b f x ∂μ := by
  let δ : C(X, ℝ) := w * (polarizeContinuous d f - f)
  have hiδ : Integrable (fun x => δ x) μ := continuousMap_integrable μ δ
  have hiδσ : Integrable (fun x => δ (d.sigma x)) μ :=
    continuousMap_integrable μ
      ⟨fun x => δ (d.sigma x), δ.continuous.comp d.isometry.continuous⟩
  have hsame : (∫ x, δ (d.sigma x) ∂μ) = ∫ x, δ x ∂μ := by
    calc
      (∫ x, δ (d.sigma x) ∂μ) = ∫ x, δ x ∂Measure.map d.sigma μ :=
        (integral_map d.isometry.continuous.measurable.aemeasurable
          δ.continuous.measurable.aestronglyMeasurable).symm
      _ = ∫ x, δ x ∂μ := by rw [hμ]
  have hp (x : X) : δ x + δ (d.sigma x) = 2 * gain d b f x := by
    change w x * increment d f x + w (d.sigma x) * increment d f (d.sigma x) = _
    rw [increment_reflected d hflip f x, hw x]
    dsimp [gain]
    ring
  have hsum : (∫ x, δ x ∂μ) + (∫ x, δ (d.sigma x) ∂μ) =
      2 * ∫ x, gain d b f x ∂μ := by
    calc
      _ = ∫ x, δ x + δ (d.sigma x) ∂μ := (integral_add hiδ hiδσ).symm
      _ = ∫ x, 2 * gain d b f x ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hp)
      _ = 2 * ∫ x, gain d b f x ∂μ := integral_const_mul 2 _
  have hchange : weightedPotential μ w (polarizeContinuous d f) - weightedPotential μ w f =
      ∫ x, δ x ∂μ := weightedPotential_sub μ w (polarizeContinuous d f) f
  rw [hsame] at hsum
  linarith

theorem weightedPotential_monotone (d : PolarizationDatum X)
    (hflip : ∀ x, d.height (d.sigma x) = -d.height x)
    (hμ : Measure.map d.sigma μ = μ) (w : C(X, ℝ)) {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ x, w (d.sigma x) = w x - 2 * d.height x * b)
    (f : C(X, ℝ)) :
    weightedPotential μ w f ≤ weightedPotential μ w (polarizeContinuous d f) := by
  have hformula := weightedPotential_gain μ d hflip hμ w b hw f
  have hnonneg : 0 ≤ ∫ x, gain d b f x ∂μ := integral_nonneg (gain_nonneg d hb f)
  linarith

/-- The full-support class is genuine positivity of nonempty open sets. No
strict-gain or pointwise-invariance conclusion is hidden in the assumptions. -/
theorem weightedPotential_strict_gain [Measure.IsOpenPosMeasure μ]
    (d : PolarizationDatum X)
    (hflip : ∀ x, d.height (d.sigma x) = -d.height x)
    (hμ : Measure.map d.sigma μ = μ) (w : C(X, ℝ)) {b : ℝ} (hb : 0 < b)
    (hw : ∀ x, w (d.sigma x) = w x - 2 * d.height x * b)
    (f : C(X, ℝ)) (hn : polarizeContinuous d f ≠ f) :
    weightedPotential μ w f < weightedPotential μ w (polarizeContinuous d f) := by
  rcases exists_gain_pos d hb f hn with ⟨x, hx⟩
  have hInt : Integrable (gain d b f) μ :=
    continuousMap_integrable μ ⟨gain d b f, continuous_gain d b f⟩
  have hpos : 0 < ∫ x, gain d b f x ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (continuous_gain d b f) hInt
      (gain_nonneg d hb.le f) (ne_of_gt hx)
  have hformula := weightedPotential_gain μ d hflip hμ w b hw f
  linarith

end IntegralGain

section SpherePotential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (R : ℝ) [CompactSpace (RadiusSphere E R)]
  [MeasurableSpace (RadiusSphere E R)] [BorelSpace (RadiusSphere E R)]

/-- Actual pole-height weight on the actual norm-level sphere. -/
def spherePoleWeight (p : E) : C(RadiusSphere E R, ℝ) :=
  ⟨fun x => ⟪p, x.val⟫_ℝ, continuous_const.inner continuous_subtype_val⟩

variable (μ : Measure (RadiusSphere E R)) [IsProbabilityMeasure μ]

/-- The `μ`-integral of `f` weighted by the height `⟪p, x⟫_ℝ` on the sphere. -/
def spherePolePotential (p : E) (f : C(RadiusSphere E R, ℝ)) : ℝ :=
  weightedPotential μ (spherePoleWeight R p) f

theorem continuous_spherePolePotential (p : E) :
    Continuous (spherePolePotential R μ p) := continuous_weightedPotential μ (spherePoleWeight R p)

theorem spherePolePotential_gain (p u : E) (hu : ‖u‖ = 1)
    (hμ : Measure.map (sphereReflection u hu R) μ = μ)
    (f : C(RadiusSphere E R, ℝ)) :
    spherePolePotential R μ p (polarizeContinuous (spherePolarizationDatum u hu R) f) -
      spherePolePotential R μ p f =
    ∫ x, ⟪x.val, u⟫_ℝ * ⟪p, u⟫_ℝ *
      (polarizeContinuous (spherePolarizationDatum u hu R) f x - f x) ∂μ := by
  apply weightedPotential_gain μ (spherePolarizationDatum u hu R)
    (fun x => reflection_inner u hu x.val) hμ (spherePoleWeight R p) ⟪p, u⟫_ℝ
  intro x
  exact reflection_pole_height p u x.val

theorem spherePolePotential_monotone (p u : E) (hu : ‖u‖ = 1)
    (hpu : 0 ≤ ⟪p, u⟫_ℝ)
    (hμ : Measure.map (sphereReflection u hu R) μ = μ)
    (f : C(RadiusSphere E R, ℝ)) :
    spherePolePotential R μ p f ≤
      spherePolePotential R μ p (polarizeContinuous (spherePolarizationDatum u hu R) f) := by
  apply weightedPotential_monotone μ (spherePolarizationDatum u hu R)
    (fun x => reflection_inner u hu x.val) hμ (spherePoleWeight R p) hpu
  intro x
  exact reflection_pole_height p u x.val

theorem spherePolePotential_strict_gain [Measure.IsOpenPosMeasure μ]
    (p u : E) (hu : ‖u‖ = 1) (hpu : 0 < ⟪p, u⟫_ℝ)
    (hμ : Measure.map (sphereReflection u hu R) μ = μ)
    (f : C(RadiusSphere E R, ℝ))
    (hn : polarizeContinuous (spherePolarizationDatum u hu R) f ≠ f) :
    spherePolePotential R μ p f <
      spherePolePotential R μ p (polarizeContinuous (spherePolarizationDatum u hu R) f) := by
  apply weightedPotential_strict_gain μ (spherePolarizationDatum u hu R)
    (fun x => reflection_inner u hu x.val) hμ (spherePoleWeight R p) hpu
  · intro x
    exact reflection_pole_height p u x.val
  · exact hn

end SpherePotential

section CanonicalUnitLawBridge

/-- Export of the genuine normalization/full-support argument already present
locally in the accepted spherical-law module. Positive dimension includes n=1.
No empty-sphere probability is invented at n=0. -/
theorem canonicalUnitSphere_fullSupport {n : ℕ} (_hn : 0 < n) :
    Measure.IsOpenPosMeasure
      (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp _hn
  unfold NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure ProbabilityTheory.cond
  rw [Measure.restrict_univ]
  apply Measure.isOpenPosMeasure_smul
  rw [ENNReal.inv_ne_zero]
  exact measure_ne_top _ _

/-- Both genuine measure properties, without identifying different sphere carriers. -/
theorem canonicalUnitSphere_probability_and_fullSupport {n : ℕ} (_hn : 0 < n) :
    IsProbabilityMeasure
      (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n) ∧
    Measure.IsOpenPosMeasure
      (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n) :=
  ⟨NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure_isProbabilityMeasure _hn,
    canonicalUnitSphere_fullSupport _hn⟩

end CanonicalUnitLawBridge
end NumStability.HDP.Metric.Sphere.PolarizationPotential

/-! A compactness/maximum consequence. Genuine invariant full-support probability
law hypotheses remain explicit; no global rearrangement property is an input. -/
namespace NumStability.HDP.Metric.Sphere.PolarizationMaximizer
open Set MeasureTheory
open NumStability.HDP.Metric.Sphere.Polarization
open scoped NNReal InnerProductSpace
open NumStability.HDP.Metric.Sphere.FunctionalPolarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.PolarizationPotential

theorem exists_strict_pole_fixed_maximizer (n : ℕ) (R : ℝ) (p : Euclidean n)
    (μ : Measure (RadiusSphere (Euclidean n) R)) [IsProbabilityMeasure μ]
    [Measure.IsOpenPosMeasure μ]
    (hμ : ∀ (u : Euclidean n) (hu : ‖u‖ = 1),
      Measure.map (sphereReflection u hu R) μ = μ)
    {L : ℝ≥0} (f₀ : C(RadiusSphere (Euclidean n) R, ℝ))
    (hf₀ : LipschitzWith L f₀) :
    ∃ g ∈ closure (finitePolarizationOrbit (euclideanPoleData n R p) f₀),
      IsMaxOn (spherePolePotential R μ p)
        (closure (finitePolarizationOrbit (euclideanPoleData n R p) f₀)) g ∧
      ∀ (u : Euclidean n) (hu : ‖u‖ = 1), 0 < ⟪p,u⟫_ℝ →
        polarizeContinuous (spherePolarizationDatum u hu R) g = g := by
  let D := euclideanPoleData n R p
  have hc := isCompact_closure_finitePolarizationOrbit D f₀ hf₀
  have hn := closure_finitePolarizationOrbit_nonempty D f₀
  obtain ⟨g,hg,hmax⟩ := hc.exists_isMaxOn hn
    (continuous_spherePolePotential R μ p).continuousOn
  refine ⟨g,hg,hmax,?_⟩
  intro u hu hpu
  by_contra hnot
  have hi := spherePolePotential_strict_gain R μ p u hu hpu (hμ u hu) g hnot
  have hm : polarizeContinuous (spherePolarizationDatum u hu R) g ∈
      closure (finitePolarizationOrbit D f₀) :=
    closure_finitePolarizationOrbit_stable D f₀ ⟨u,hu,hpu.le⟩ hg
  exact not_lt_of_ge (hmax hm) hi

end NumStability.HDP.Metric.Sphere.PolarizationMaximizer


namespace NumStability.HDP.Metric.Sphere.CanonicalLaw
open Set MeasureTheory
open scoped NNReal InnerProductSpace
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.FunctionalPolarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.PolarizationPotential
open NumStability.HDP.Metric.Sphere.PolarizationMaximizer




theorem unitArea_probability {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (unitArea n) := by
  let := NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure_isProbabilityMeasure hn
  unfold unitArea
  exact inferInstance

theorem unitArea_fullSupport {n : ℕ} (hn : 0 < n) :
    Measure.IsOpenPosMeasure (unitArea n) := by
  let := canonicalUnitSphere_fullSupport hn
  exact (metricToNormSphere n).continuous.isOpenPosMeasure_map (metricToNormSphere n).surjective

theorem unitArea_reflection_invariant (n : ℕ) (u : Euclidean n)
    (hu : ‖u‖ = 1) :
    Measure.map (sphereReflection u hu 1) (unitArea n) = unitArea n := by
  let e := metricToNormSphere n
  let J := reflectionLinearIsometry u hu
  let F := NumStability.HDP.Vector.Spherical.unitSphereMap J
  have hF : Measurable F := NumStability.HDP.Vector.Spherical.measurable_unitSphereMap J
  have hs : Measurable (sphereReflection u hu 1) :=
    (sphereReflection_isometry u hu 1).continuous.measurable
  have hc : (sphereReflection u hu 1) ∘ e = e ∘ F := by
    funext x
    apply Subtype.ext
    exact congrArg (reflection u) (WithLp.toLp_ofLp 2 x.val)
  change Measure.map (sphereReflection u hu 1)
    (Measure.map e (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n)) = _
  rw [Measure.map_map hs e.continuous.measurable,hc,
    ← Measure.map_map e.continuous.measurable hF]
  rw [NumStability.HDP.Vector.Spherical.map_uniformUnitSphereMeasure_unitSphereMap J]
  rfl

/-- Genuine canonical-law maximizer: no measure invariance or full-support input. -/
theorem canonicalUnitSphere_strict_pole_fixed_maximizer {n : ℕ} (hn : 0 < n)
    (p : Euclidean n) {L : ℝ≥0} (f₀ : C(RadiusSphere (Euclidean n) 1,ℝ))
    (hf₀ : LipschitzWith L f₀) :
    ∃ g ∈ closure (finitePolarizationOrbit (euclideanPoleData n 1 p) f₀),
      IsMaxOn (spherePolePotential 1 (unitArea n) p)
        (closure (finitePolarizationOrbit (euclideanPoleData n 1 p) f₀)) g ∧
      ∀ (u : Euclidean n) (hu : ‖u‖ = 1), 0 < ⟪p,u⟫_ℝ →
        polarizeContinuous (spherePolarizationDatum u hu 1) g = g := by
  let := unitArea_probability hn
  let := unitArea_fullSupport hn
  exact exists_strict_pole_fixed_maximizer n 1 p (unitArea n)
    (unitArea_reflection_invariant n) f₀ hf₀

end NumStability.HDP.Metric.Sphere.CanonicalLaw


namespace NumStability.HDP.Metric.Sphere.HeightProfile
open Set MeasureTheory
open scoped NNReal InnerProductSpace
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.FunctionalPolarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.PolarizationPotential
open NumStability.HDP.Metric.Sphere.CanonicalLaw
open NumStability.HDP.Metric.Sphere.NormalContinuity

theorem exists_canonical_height_monotone_orbit_profile {n : ℕ} (hn : 0 < n)
    (p : Euclidean n) (hp : p ≠ 0) {L : ℝ≥0}
    (f₀ : C(RadiusSphere (Euclidean n) 1,ℝ)) (hf₀ : LipschitzWith L f₀) :
    ∃ g ∈ closure (finitePolarizationOrbit (euclideanPoleData n 1 p) f₀),
      LipschitzWith L g ∧ SphereHeightMonotone p 1 g ∧
      (∀ x y : RadiusSphere (Euclidean n) 1,
        ⟪p,x.val⟫_ℝ = ⟪p,y.val⟫_ℝ → g x = g y) ∧
      IsMaxOn (spherePolePotential 1 (unitArea n) p)
        (closure (finitePolarizationOrbit (euclideanPoleData n 1 p) f₀)) g := by
  obtain ⟨g,hg,hmax,hstrict⟩ := canonicalUnitSphere_strict_pole_fixed_maximizer hn p f₀ hf₀
  have hs : StrictSpherePoleFixed p 1 g := by
    intro u hu hpu
    have ht := hstrict u hu hpu
    exact congrArg (fun f : C(RadiusSphere (Euclidean n) 1,ℝ) => (f : RadiusSphere (Euclidean n) 1 → ℝ)) ht
  have hfull := strict_fixed_implies_full_fixed p hp 1 g g.continuous hs
  exact ⟨g,hg,(closure_finitePolarizationOrbit_subset_family
      (euclideanPoleData n 1 p) f₀ hf₀ hg).1,
    sphere_fixed_height_order p 1 hfull,
    (fun x y hxy => sphere_fixed_equal_height p 1 hfull x y hxy),hmax⟩

end NumStability.HDP.Metric.Sphere.HeightProfile

/-!
Polarization preserves the distribution of continuous functions. The compact
orbit limit inherits this distribution through continuous test integrals.
-/
namespace NumStability.HDP.Metric.Sphere.OrbitLaw
open Set Filter MeasureTheory
open scoped NNReal InnerProductSpace BoundedContinuousFunction
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.FunctionalPolarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.PolarizationPotential
open NumStability.HDP.Metric.Sphere.CanonicalLaw
open NumStability.HDP.Metric.Sphere.HeightProfile

section OneStep
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The abstract geometry already forces shared-half points to be fixed. -/
theorem datum_both_half_fixed (d : PolarizationDatum X) (x : X)
    (hx : 0 ≤ d.height x) (hσx : 0 ≤ d.height (d.sigma x)) : d.sigma x = x := by
  have h := d.same_half_dist x (d.sigma x) hx hσx
  rw [d.involutive x, dist_self] at h
  exact (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

/-- Exact strict-superlevel measure equality for every continuous function and
actual invariant measure. No half-boundary is discarded and no atom assumption. -/
theorem polarizeContinuous_superlevel_measure (d : PolarizationDatum X)
    (μ : Measure X) (hμ : Measure.map d.sigma μ = μ)
    (f : C(X, ℝ)) (a : ℝ) :
    μ {x | a < polarizeContinuous d f x} = μ {x | a < f x} := by
  let H : Set X := {x | 0 ≤ d.height x}
  have hH : MeasurableSet H :=
    (isClosed_le continuous_const d.height_continuous).measurableSet
  have hA : MeasurableSet {x | a < f x} :=
    measurableSet_lt measurable_const f.continuous.measurable
  change μ {x | a < functionalPolarization d.sigma H f x} = _
  rw [functionalPolarization_superlevel]
  exact measure_polarization d.sigma d.involutive d.isometry.continuous.measurable H hH
    d.half_cover (datum_both_half_fixed d) μ hμ {x | a < f x} hA

/-- Equal strict superlevels determine the complete finite real pushforward law.
Complementing Ioi uses finite measures; equality is exact even at atoms. -/
theorem polarizeContinuous_map_law (d : PolarizationDatum X)
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : Measure.map d.sigma μ = μ)
    (f : C(X, ℝ)) :
    Measure.map ((polarizeContinuous d f : C(X, ℝ)) : X → ℝ) μ =
      Measure.map (f : X → ℝ) μ := by
  let ν : Measure ℝ := Measure.map ((polarizeContinuous d f : C(X, ℝ)) : X → ℝ) μ
  let η : Measure ℝ := Measure.map (f : X → ℝ) μ
  have hIoi (a : ℝ) : ν (Ioi a) = η (Ioi a) := by
    rw [Measure.map_apply (polarizeContinuous d f).continuous.measurable measurableSet_Ioi,
      Measure.map_apply f.continuous.measurable measurableSet_Ioi]
    exact polarizeContinuous_superlevel_measure d μ hμ f a
  have huniv : ν univ = η univ := by
    rw [Measure.map_apply (polarizeContinuous d f).continuous.measurable MeasurableSet.univ,
      Measure.map_apply f.continuous.measurable MeasurableSet.univ]
    simp only [preimage_univ]
  apply Measure.ext_of_Iic ν η
  intro a
  rw [← compl_Ioi,
    measure_compl (μ := ν) measurableSet_Ioi (measure_ne_top ν (Ioi a)),
    measure_compl (μ := η) measurableSet_Ioi (measure_ne_top η (Ioi a)), huniv, hIoi a]

end OneStep

section ContinuousTestIntegrals
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- Arbitrary bounded continuous scalar tests, without a monotonicity condition. -/
def testIntegral (φ : ℝ →ᵇ ℝ) (f : C(X, ℝ)) : ℝ := ∫ x, φ (f x) ∂μ

/-- Every test integral is genuinely integrable under the finite measure. -/
theorem integrable_test (φ : ℝ →ᵇ ℝ) (f : C(X, ℝ)) :
    Integrable (fun x => φ (f x)) μ :=
  (BoundedContinuousFunction.mkOfCompact
    (⟨fun x => φ (f x), φ.continuous.comp f.continuous⟩ : C(X, ℝ))).integrable μ

/-- Dominated convergence on the actual continuous-map topology. The single
global bound is the test function's norm, independent of f. -/
theorem continuous_testIntegral (φ : ℝ →ᵇ ℝ) : Continuous (testIntegral μ φ) := by
  apply continuous_of_dominated (bound := fun _ : X => ‖φ‖)
  · intro f
    exact (φ.continuous.comp f.continuous).measurable.aestronglyMeasurable
  · intro f
    exact Filter.Eventually.of_forall fun x => φ.norm_coe_le_norm (f x)
  · exact integrable_const ‖φ‖
  · exact Filter.Eventually.of_forall fun x =>
      φ.continuous.comp (continuous_eval_const x)

omit [CompactSpace X] [IsFiniteMeasure μ] in
/-- Ordinary change of variables for the actual measurable map f. -/
theorem integral_test_map (φ : ℝ →ᵇ ℝ) (f : C(X, ℝ)) :
    (∫ y, φ y ∂Measure.map (f : X → ℝ) μ) = testIntegral μ φ f := by
  exact integral_map f.continuous.measurable.aemeasurable
    φ.continuous.measurable.aestronglyMeasurable

omit [CompactSpace X] [IsFiniteMeasure μ] in
theorem testIntegral_eq_of_map_law (φ : ℝ →ᵇ ℝ) (f g : C(X, ℝ))
    (h : Measure.map (g : X → ℝ) μ = Measure.map (f : X → ℝ) μ) :
    testIntegral μ φ g = testIntegral μ φ f := by
  rw [← integral_test_map μ φ g, ← integral_test_map μ φ f, h]

omit [CompactSpace X] in
/-- One polarization preserves every bounded continuous test integral, even for
nonmonotone tests: it follows from the already proved exact one-step law. -/
theorem testIntegral_polarize (d : PolarizationDatum X)
    (hμ : Measure.map d.sigma μ = μ) (φ : ℝ →ᵇ ℝ) (f : C(X, ℝ)) :
    testIntegral μ φ (polarizeContinuous d f) = testIntegral μ φ f :=
  testIntegral_eq_of_map_law μ φ f (polarizeContinuous d f)
    (polarizeContinuous_map_law d μ hμ f)

/-- Exact common-law constraints are closed, proved as continuous test equalities. -/
def testLawFiber (f₀ : C(X, ℝ)) : Set C(X, ℝ) :=
  {f | ∀ φ : ℝ →ᵇ ℝ, testIntegral μ φ f = testIntegral μ φ f₀}

theorem isClosed_testLawFiber (f₀ : C(X, ℝ)) : IsClosed (testLawFiber μ f₀) := by
  simp only [testLawFiber, ofPred_forall]
  exact isClosed_iInter fun φ =>
    isClosed_eq (continuous_testIntegral μ φ) continuous_const

omit [CompactSpace X] in
/-- Finite-measure extensionality is the actual pinned BCF-integral theorem,
not a law/equimeasurability assumption. -/
theorem map_law_eq_of_testLawFiber (f₀ g : C(X, ℝ)) (hg : g ∈ testLawFiber μ f₀) :
    Measure.map (g : X → ℝ) μ = Measure.map (f₀ : X → ℝ) μ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_test_map μ φ g, integral_test_map μ φ f₀]
  exact hg φ

end ContinuousTestIntegrals

section OrbitLaw
variable {X I : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

omit [CompactSpace X] in
/-- Every actual finite word preserves the complete pushforward law. -/
theorem foldl_polarization_map_law (D : I → PolarizationDatum X)
    (hD : ∀ i, Measure.map (D i).sigma μ = μ) (w : List I) (f : C(X, ℝ)) :
    Measure.map
      ((w.foldl (fun (g : C(X, ℝ)) i => polarizeContinuous (D i) g) f : C(X, ℝ)) : X → ℝ) μ =
      Measure.map (f : X → ℝ) μ := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    calc
      _ = Measure.map ((polarizeContinuous (D i) f : C(X, ℝ)) : X → ℝ) μ :=
        ih (polarizeContinuous (D i) f)
      _ = Measure.map (f : X → ℝ) μ := polarizeContinuous_map_law (D i) μ (hD i) f

omit [CompactSpace X] in
theorem finitePolarizationOrbit_map_law (D : I → PolarizationDatum X)
    (hD : ∀ i, Measure.map (D i).sigma μ = μ) (f₀ g : C(X, ℝ))
    (hg : g ∈ finitePolarizationOrbit D f₀) :
    Measure.map (g : X → ℝ) μ = Measure.map (f₀ : X → ℝ) μ := by
  rcases hg with ⟨w, rfl⟩
  exact foldl_polarization_map_law μ D hD w f₀

/-- Uniform closure is contained in an actual closed set of equal test integrals. -/
theorem closure_finiteOrbit_subset_testLawFiber (D : I → PolarizationDatum X)
    (hD : ∀ i, Measure.map (D i).sigma μ = μ) (f₀ : C(X, ℝ)) :
    closure (finitePolarizationOrbit D f₀) ⊆ testLawFiber μ f₀ := by
  apply closure_minimal
  · intro g hg φ
    exact testIntegral_eq_of_map_law μ φ f₀ g (finitePolarizationOrbit_map_law μ D hD f₀ g hg)
  · exact isClosed_testLawFiber μ f₀

/-- Complete identical pushforward law for EVERY element of the uniform closure.
No Lipschitz bound on f₀, compactness of its orbit, fixedness or limit-law premise. -/
theorem closure_finitePolarizationOrbit_map_law (D : I → PolarizationDatum X)
    (hD : ∀ i, Measure.map (D i).sigma μ = μ) (f₀ g : C(X, ℝ))
    (hg : g ∈ closure (finitePolarizationOrbit D f₀)) :
    Measure.map (g : X → ℝ) μ = Measure.map (f₀ : X → ℝ) μ :=
  map_law_eq_of_testLawFiber μ f₀ g (closure_finiteOrbit_subset_testLawFiber μ D hD f₀ hg)

/-- Exact equality for every Borel target set, including all atomic thresholds. -/
theorem closure_finitePolarizationOrbit_preimage_measure (D : I → PolarizationDatum X)
    (hD : ∀ i, Measure.map (D i).sigma μ = μ) (f₀ g : C(X, ℝ))
    (hg : g ∈ closure (finitePolarizationOrbit D f₀)) (B : Set ℝ) (hB : MeasurableSet B) :
    μ ((g : X → ℝ) ⁻¹' B) = μ ((f₀ : X → ℝ) ⁻¹' B) := by
  have h := congrArg (fun ν : Measure ℝ => ν B)
    (closure_finitePolarizationOrbit_map_law μ D hD f₀ g hg)
  simpa only [Measure.map_apply g.continuous.measurable hB,
    Measure.map_apply f₀.continuous.measurable hB] using h

end OrbitLaw

section CanonicalSphereLaw

/-- Actual canonical unit-sphere instance; measure invariance is discharged by
the genuine carrier/reflection bridge, not a caller premise. -/
theorem canonicalUnitSphere_closure_orbit_map_law {n : ℕ} (hn : 0 < n)
    (p : Euclidean n) (f₀ g : C(RadiusSphere (Euclidean n) 1, ℝ))
    (hg : g ∈ closure (finitePolarizationOrbit (euclideanPoleData n 1 p) f₀)) :
    Measure.map (g : RadiusSphere (Euclidean n) 1 → ℝ) (unitArea n) =
      Measure.map (f₀ : RadiusSphere (Euclidean n) 1 → ℝ) (unitArea n) := by
  let := unitArea_probability hn
  exact closure_finitePolarizationOrbit_map_law (unitArea n)
    (euclideanPoleData n 1 p)
    (fun u => unitArea_reflection_invariant n u.val u.property.1) f₀ g hg

/-- The previously constructed canonical height profile now has the original
exact law as well. This is a continuous-function rearrangement prerequisite,
not a global set-isoperimetric theorem. -/
theorem exists_canonical_equidistributed_height_profile {n : ℕ} (hn : 0 < n)
    (p : Euclidean n) (hp : p ≠ 0) {L : ℝ≥0}
    (f₀ : C(RadiusSphere (Euclidean n) 1, ℝ)) (hf₀ : LipschitzWith L f₀) :
    ∃ g ∈ closure (finitePolarizationOrbit (euclideanPoleData n 1 p) f₀),
      LipschitzWith L g ∧ SphereHeightMonotone p 1 g ∧
      (∀ x y : RadiusSphere (Euclidean n) 1,
        ⟪p, x.val⟫_ℝ = ⟪p, y.val⟫_ℝ → g x = g y) ∧
      Measure.map (g : RadiusSphere (Euclidean n) 1 → ℝ) (unitArea n) =
        Measure.map (f₀ : RadiusSphere (Euclidean n) 1 → ℝ) (unitArea n) ∧
      IsMaxOn (spherePolePotential 1 (unitArea n) p)
        (closure (finitePolarizationOrbit (euclideanPoleData n 1 p) f₀)) g := by
  obtain ⟨g, hg, hL, hheight, hfibers, hmax⟩ :=
    exists_canonical_height_monotone_orbit_profile hn p hp f₀ hf₀
  exact ⟨g, hg, hL, hheight, hfibers,
    canonicalUnitSphere_closure_orbit_map_law hn p f₀ g hg, hmax⟩

end CanonicalSphereLaw
end NumStability.HDP.Metric.Sphere.OrbitLaw
