import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.Chord
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Bounded stereographic weighted mass

The explicit nonnegative Gram weight is at most one and is bounded below uniformly on bounded sets. Scalar squeezing gives convergence to actual coordinate Haar mass; no isoperimetric comparison is assumed.
-/

noncomputable section

namespace NumStability.Geometry.Sphere.Stereographic
open MeasureTheory Set Filter
open scoped Topology ENNReal
open NumStability.Geometry.Sphere.Stereographic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (p : E)
/-- The Borel σ-algebra on the orthogonal complement `(ℝ ∙ p)ᗮ`. -/
local instance weightedMassPerpMeasurableSpace : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
local instance weightedMassPerpBorelSpace : BorelSpace (ℝ ∙ p)ᗮ := ⟨rfl⟩

/-- The lower bound `4 R ^ 2 / (M ^ 2 + 4 R ^ 2)` for the scaled conformal factor on the ball
of radius `M`. -/
def boundFactor (R M : ℝ) : ℝ := 4 * R ^ 2 / (M ^ 2 + 4 * R ^ 2)

/-- The mass of `A` under `ν` weighted by the `k`-th power of the scaled conformal factor
`scaledFactor p R`. -/
def weightedMass (ν : Measure (ℝ ∙ p)ᗮ) (k : ℕ) (R : ℝ)
    (A : Set (ℝ ∙ p)ᗮ) : ℝ≥0∞ :=
  ∫⁻ w in A, ENNReal.ofReal (scaledFactor p R w ^ k) ∂ν

theorem scaledFactor_bounds (R : ℝ) (hR : 0 < R)
    (M : ℝ) (hM : 0 ≤ M) (w : (ℝ ∙ p)ᗮ) (hw : ‖w‖ ≤ M) :
    0 ≤ boundFactor R M ∧ boundFactor R M ≤ scaledFactor p R w ∧
      scaledFactor p R w ≤ 1 := by
  refine ⟨by unfold boundFactor; positivity, ?_, ?_⟩
  · unfold boundFactor scaledFactor
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [norm_nonneg w]
  · unfold scaledFactor
    apply (div_le_one (by positivity)).2
    nlinarith [sq_nonneg ‖w‖]

/-- The upper estimate is global and needs no boundedness of A. -/
theorem weightedMass_le_measure (ν : Measure (ℝ ∙ p)ᗮ) (k : ℕ)
    (R : ℝ) (hR : 0 < R) (A : Set (ℝ ∙ p)ᗮ) :
    weightedMass p ν k R A ≤ ν A := by
  rw [weightedMass, ← setLIntegral_one A]
  apply lintegral_mono
  intro w
  have hq : 0 ≤ scaledFactor p R w := by unfold scaledFactor; positivity
  have hq1 : scaledFactor p R w ≤ 1 := by
    unfold scaledFactor
    apply (div_le_one (by positivity)).2
    nlinarith [sq_nonneg ‖w‖]
  exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq hq1 k)).trans (by simp)

/-- Bounded-set lower squeeze uses the genuine scalar factor only. -/
theorem weightedMass_squeeze (ν : Measure (ℝ ∙ p)ᗮ) (k : ℕ)
    (R : ℝ) (hR : 0 < R) (M : ℝ) (hM : 0 ≤ M)
    (A : Set (ℝ ∙ p)ᗮ) (hA : MeasurableSet A)
    (hbound : ∀ w ∈ A, ‖w‖ ≤ M) :
    ENNReal.ofReal (boundFactor R M ^ k) * ν A ≤ weightedMass p ν k R A ∧
      weightedMass p ν k R A ≤ ν A := by
  refine ⟨?_, weightedMass_le_measure p ν k R hR A⟩
  rw [← setLIntegral_const A, weightedMass]
  apply setLIntegral_mono' hA
  intro w hw
  have hq := scaledFactor_bounds p R hR M hM w (hbound w hw)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq.1 hq.2.1 k)

/-- The elementary coefficient tends to one as the actual real radius grows. -/
theorem tendsto_boundFactor (M : ℝ) :
    Tendsto (fun R : ℝ => boundFactor R M) atTop (𝓝 1) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hden : Tendsto (fun R : ℝ => M ^ 2 * (R⁻¹) ^ 2 + 4) atTop (𝓝 4) := by
    simpa using ((tendsto_const_nhds.mul (hi.pow 2)).add tendsto_const_nhds)
  have h := (tendsto_const_nhds (x := (4 : ℝ))).div hden (by norm_num : (4 : ℝ) ≠ 0)
  have ht : Tendsto (fun R : ℝ => 4 / (M ^ 2 * (R⁻¹) ^ 2 + 4)) atTop (𝓝 1) := by
    simpa using! h
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold boundFactor
  field_simp [hR.ne']

/-- No DCT is used: bounded-set masses converge by the explicit lower factor
and the global upper estimate. Compact Haar sets give finite ν A automatically. -/
theorem tendsto_weightedMass_of_bounded (ν : Measure (ℝ ∙ p)ᗮ) (k : ℕ)
    (M : ℝ) (hM : 0 ≤ M) (A : Set (ℝ ∙ p)ᗮ) (hA : MeasurableSet A)
    (hbound : ∀ w ∈ A, ‖w‖ ≤ M) :
    Tendsto (fun R : ℝ => weightedMass p ν k R A) atTop (𝓝 (ν A)) := by
  have hc : Tendsto (fun R : ℝ => ENNReal.ofReal (boundFactor R M ^ k)) atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_boundFactor M).pow k)
  have hl : Tendsto (fun R : ℝ => ENNReal.ofReal (boundFactor R M ^ k) * ν A)
      atTop (𝓝 (ν A)) := by
    simpa using ENNReal.Tendsto.mul_const hc (Or.inl (by norm_num : (1 : ℝ≥0∞) ≠ 0))
  refine hl.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (weightedMass_squeeze p ν k R hR M hM A hA hbound).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact weightedMass_le_measure p ν k R hR A

/-- Compact sets supply their own boundedness witness. No bounded-support
or finite-mass oracle is added to a later compact comparison. -/
theorem tendsto_weightedMass_isCompact (ν : Measure (ℝ ∙ p)ᗮ) (k : ℕ)
    (A : Set (ℝ ∙ p)ᗮ) (hA : IsCompact A) :
    Tendsto (fun R : ℝ => weightedMass p ν k R A) atTop (𝓝 (ν A)) := by
  obtain ⟨M, hM, hbound⟩ := hA.isBounded.exists_pos_norm_le
  exact tendsto_weightedMass_of_bounded p ν k M hM.le A hA.measurableSet hbound

end NumStability.Geometry.Sphere.Stereographic
