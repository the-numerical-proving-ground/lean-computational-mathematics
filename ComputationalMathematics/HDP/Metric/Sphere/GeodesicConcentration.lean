import ComputationalMathematics.HDP.Metric.Sphere.Geodesic
import ComputationalMathematics.HDP.Metric.Sphere.LipschitzConcentration

/-!
# Concentration at the angular Lipschitz seminorm

The universal arc-to-chord distortion transfers intrinsic Euclidean concentration
to the angular metric, with the literal infimum over admissible real constants.
On connected round spheres the angular metric is the shortest-arc metric. The
separate two-point angular extension is retained without asserting an arc on S0.
-/
noncomputable section
namespace NumStability.HDP.Metric.Sphere.Concentration
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Geodesic
open NumStability.HDP.Metric.Concentration
open NumStability.HDP.Scalar.SubGaussian
open scoped NNReal ENNReal

/-- Uniform concentration at the angular real-infimum seminorm. This theorem
also covers the two-point angular extension; identifying it with shortest-arc
geodesic distance applies on connected spheres, i.e. dimension at least two. -/
theorem canonical_sphere_angular_mean_psiTwo_sInf :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
      (f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ),
      (angularLipschitzConstants f).Nonempty →
        Integrable f (sqrtDimensionArea n hn) ∧
        PsiTwoNorm (sqrtDimensionArea n hn)
          (fun x => f x - ∫ y, f y ∂(sqrtDimensionArea n hn)) ≤
          ENNReal.ofReal (C * sInf (angularLipschitzConstants f)) := by
  obtain ⟨C,hC,hbound⟩ := Concentration.canonical_sphere_mean_psiTwo
  have hp : 0 < Real.pi / 2 := by positivity
  refine ⟨C*(Real.pi/2),mul_pos hC hp,?_⟩
  intro n hn f hf
  have hR := RadialScaling.sqrt_dimension_pos hn
  let := Concentration.radiusSphere_nontrivial n hn (Real.sqrt n) hR
  have hnonneg : ∀ L ∈ angularLipschitzConstants f, 0 ≤ L :=
    fun L hL => angularLipschitzConstants_nonneg hR hL
  have hscales (L : ℝ) (hL : L ∈ angularLipschitzConstants f) :
      Integrable f (sqrtDimensionArea n hn) ∧
      PsiTwoNorm (sqrtDimensionArea n hn)
        (fun x => f x - ∫ y, f y ∂(sqrtDimensionArea n hn)) ≤
        ENNReal.ofReal ((C*(Real.pi/2))*L) := by
    let K : ℝ≥0 := NNReal.mk ((Real.pi/2)*L) (mul_nonneg hp.le (hnonneg L hL))
    have hLip : LipschitzWith K f := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      calc
        dist (f x) (f y) ≤ L * angularDistance (Real.sqrt n) x y := hL x y
        _ ≤ L * ((Real.pi/2)*dist x y) :=
          mul_le_mul_of_nonneg_left (angularDistance_le_pi_half_dist hR x y) (hnonneg L hL)
        _ = (K : ℝ) * dist x y := by dsimp [K]; ring
    obtain ⟨hi,hg⟩ := hbound n hn f K hLip
    refine ⟨hi,?_⟩
    (convert hg using 1; dsimp [K]; ring_nf)
  obtain ⟨L,hL⟩ := hf
  refine ⟨(hscales L hL).1,?_⟩
  exact ennreal_bound_at_real_sInf ⟨L,hL⟩ hnonneg (mul_pos hC hp)
    (fun L hL => (hscales L hL).2)
/-- Every measurable uniform realization inherits angular concentration. -/
theorem sphere_angular_mean_psiTwo_sInf_all_realizations :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
      (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
      Measurable X → HasLaw X (sqrtDimensionArea n hn) P →
      ∀ f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ,
      (angularLipschitzConstants f).Nonempty →
        Integrable (fun ω => f (X ω)) P ∧
        PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
          ENNReal.ofReal (C * sInf (angularLipschitzConstants f)) := by
  obtain ⟨C,hC,hbound⟩ := canonical_sphere_angular_mean_psiTwo_sInf
  refine ⟨C,hC,?_⟩
  intro n hn Ω _ P _ X hX hLaw f hf
  have hR := RadialScaling.sqrt_dimension_pos hn
  let := Concentration.radiusSphere_nontrivial n hn (Real.sqrt n) hR
  obtain ⟨L,hL⟩ := hf
  have hL0 := angularLipschitzConstants_nonneg hR hL
  let K : ℝ≥0 := NNReal.mk ((Real.pi/2)*L) (mul_nonneg (by positivity) hL0)
  have hLip : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (f x) (f y) ≤ L * angularDistance (Real.sqrt n) x y := hL x y
      _ ≤ L * ((Real.pi/2)*dist x y) :=
        mul_le_mul_of_nonneg_left (angularDistance_le_pi_half_dist hR x y) hL0
      _ = (K : ℝ) * dist x y := by dsimp [K]; ring
  have hfmeas := hLip.continuous.measurable
  have hpres : MeasurePreserving X P (sqrtDimensionArea n hn) := ⟨hX,hLaw.map_eq⟩
  obtain ⟨hInt,hgauge⟩ := hbound n hn f ⟨L,hL⟩
  have hmean : (∫ z, f (X z) ∂P) = ∫ y, f y ∂(sqrtDimensionArea n hn) :=
    hLaw.integral_comp hfmeas.aestronglyMeasurable
  refine ⟨hpres.integrable_comp_of_integrable hInt,?_⟩
  rw [hmean,psiTwoNorm_comp_hasLaw (f := fun y => f y - ∫ y, f y ∂(sqrtDimensionArea n hn))
    hX hLaw (hfmeas.sub measurable_const)]
  exact hgauge

end NumStability.HDP.Metric.Sphere.Concentration
