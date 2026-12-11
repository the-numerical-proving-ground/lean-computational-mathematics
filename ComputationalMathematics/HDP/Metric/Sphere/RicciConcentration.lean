import ComputationalMathematics.Geometry.Manifold.Sphere.RoundRicci
import ComputationalMathematics.Geometry.Manifold.Sphere.RoundDistance
import ComputationalMathematics.Geometry.Manifold.RiemannianIntrinsicPsiTwoLaw
import ComputationalMathematics.HDP.Metric.Sphere.RiemannianVolume
import ComputationalMathematics.HDP.Metric.BoundedConcentration
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Concentration from the actual round-sphere Ricci tensor

The actual metric, actual canonical path distance, actual normalized volume
and actual Ricci infimum discharge all geometric inputs. Positive curvature
gives the result in tangent dimension d≥2. The circle d=1 is retained through
its actual diameter, with the same final universal dimensional scale.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Bundle MeasureTheory ProbabilityTheory InnerProductGeometry
open scoped Topology Manifold ContDiff InnerProductSpace NNReal ENNReal
namespace NumStability.HDP.Metric.Sphere.RicciConcentration
open NumStability.Geometry.Sphere.RoundMetric
open NumStability.Geometry.Sphere.RoundRicci
open NumStability.Geometry.Sphere.RoundDistance
open NumStability.Geometry.Manifold.CanonicalRiemannianDistance
open NumStability.Geometry.Manifold.FiniteModelRicciLowerInfimum
open NumStability.Geometry.Manifold.FiniteModelUnitTangentCompactness
open NumStability.Geometry.Manifold.RiemannianVolumeGluing
open NumStability.Geometry.Manifold.RiemannianIntrinsicPsiTwo
open NumStability.Geometry.Manifold.RiemannianIntrinsicPsiTwoLaw
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- The unit sphere in `(d + 1)`-dimensional Euclidean space. -/
abbrev Carrier (d : ℕ) := Metric.sphere (0 : Euclidean (d + 1)) 1

local instance dimensionFact (d : ℕ) : Fact (Module.finrank ℝ (Euclidean (d + 1)) = d + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The round Riemannian metric on the unit sphere in `(d + 1)`-dimensional Euclidean space. -/
abbrev actualRoundMetric (d : ℕ) := roundMetric (V := Euclidean (d + 1)) (d := d)

theorem sphere_preconnected (d : ℕ) (hd : 0 < d) : PreconnectedSpace (Carrier d) := by
  have hr : 1 < Module.rank ℝ (Euclidean (d + 1)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < d + 1 by omega)
  exact Subtype.preconnectedSpace (isPreconnected_sphere hr (0 : Euclidean (d + 1)) 1)

/-- The intrinsic metric on the unit sphere: the Riemannian distance of the round metric
`actualRoundMetric d`. -/
@[instance_reducible]
def intrinsicMetric (d : ℕ) (hd : 0 < d) : MetricSpace (Carrier d) :=
  letI : PreconnectedSpace (Carrier d) := sphere_preconnected d hd
  canonicalMetricSpace (actualRoundMetric d)

theorem intrinsicMetric_dist (d : ℕ) (hd : 0 < d) (x y : Carrier d) :
    @dist (Carrier d) (intrinsicMetric d hd).toDist x y = angle x.val y.val := by
  change (canonicalEDist (actualRoundMetric d) x y).toReal = _
  exact canonicalEDist_toReal_eq_angle x y hd

/-- The genuine nonnegative optimal Lipschitz constants for central angle. -/
def angularAdmissible {d : ℕ} (f : Carrier d → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ x y, dist (f x) (f y) ≤ L * angle x.val y.val}

theorem admissible_eq_angular (d : ℕ) (hd : 0 < d) (f : Carrier d → ℝ) :
    (letI : MetricSpace (Carrier d) := intrinsicMetric d hd; nonnegativeAdmissible f) =
      angularAdmissible f := by
  ext L
  change (0 ≤ L ∧ ∀ x y, dist (f x) (f y) ≤
    L * @dist (Carrier d) (intrinsicMetric d hd).toDist x y) ↔ _
  simp_rw [intrinsicMetric_dist]
  rfl

/-- Actual positive Ricci, actual volume law and true optimal angular norm
give the exact curvature-form bound for every full-law realization. -/
theorem positive_curvature_full_law (d : ℕ) (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Carrier d) (hX : Measurable X)
    (hLaw : HasLaw X (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure (d + 1)) P)
    (f : Carrier d → ℝ) (hne : (angularAdmissible f).Nonempty) :
    Integrable (fun o => f (X o)) P ∧
      IsSubGaussian P (fun o => f (X o) - ∫ z, f (X z) ∂P) ∧
      PsiTwoNorm P (fun o => f (X o) - ∫ z, f (X z) ∂P) ≤
        ENNReal.ofReal (intrinsicPsiTwoConstant * sInf (angularAdmissible f) /
          Real.sqrt ((d : ℝ) - 1)) := by
  have hd0 : 0 < d := by omega
  let : PreconnectedSpace (Carrier d) := sphere_preconnected d hd0
  let : Nonempty (Carrier d) := nonempty_unitSphere (V := Euclidean (d + 1)) (by
    rw [finrank_euclideanSpace_fin]; omega)
  let : MetricSpace (Carrier d) := intrinsicMetric d hd0
  let e := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).toBasis
  have hsets : nonnegativeAdmissible f = angularAdmissible f := admissible_eq_angular d hd0 f
  have hne' : (nonnegativeAdmissible f).Nonempty := hsets.symm ▸ hne
  have hRicci : completedRicciLowerConstant (actualRoundMetric d) = (d : ℝ) - 1 :=
    completedRicciLowerConstant_eq hd0
  have hc : 0 < completedRicciLowerConstant (actualRoundMetric d) := by
    rw [hRicci]
    have hcast : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hLaw' : Measure.map X P = normalizedChartVolume (actualRoundMetric d) e := by
    change Measure.map X P = RiemannianVolume.riemannianUnitProbability d
    exact hLaw.map_eq.trans (RiemannianVolume.riemannianUnitProbability_eq_uniform d (by omega)).symm
  have h := intrinsic_psiTwo_full_law (actualRoundMetric d) e P X hX hLaw' f hne' hc
  simpa only [hsets, hRicci] using h

/-- One closed positive constant precedes every geometric and probabilistic input. -/
def spherePsiTwoConstant : ℝ := 2 * intrinsicPsiTwoConstant + 4 * Real.pi

theorem spherePsiTwoConstant_pos : 0 < spherePsiTwoConstant := by
  unfold spherePsiTwoConstant
  exact add_pos (mul_pos (by norm_num) intrinsicPsiTwoConstant_pos)
    (mul_pos (by norm_num) Real.pi_pos)

/-- Full corrected sphere concentration, including the circle, every intrinsic
Lipschitz function, true optimal norm and arbitrary full-law realization. -/
theorem sphere_mean_psiTwo_full_law (d : ℕ) (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Carrier d) (hX : Measurable X)
    (hLaw : HasLaw X (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure (d + 1)) P)
    (f : Carrier d → ℝ) (hne : (angularAdmissible f).Nonempty) :
    Integrable (fun o => f (X o)) P ∧
      IsSubGaussian P (fun o => f (X o) - ∫ z, f (X z) ∂P) ∧
      PsiTwoNorm P (fun o => f (X o) - ∫ z, f (X z) ∂P) ≤
        ENNReal.ofReal (spherePsiTwoConstant * sInf (angularAdmissible f) /
          Real.sqrt ((d + 1 : ℕ) : ℝ)) := by
  let : PreconnectedSpace (Carrier d) := sphere_preconnected d hd
  let : Nonempty (Carrier d) := nonempty_unitSphere (V := Euclidean (d + 1)) (by
    rw [finrank_euclideanSpace_fin]; omega)
  let : MetricSpace (Carrier d) := intrinsicMetric d hd
  have hsets : nonnegativeAdmissible f = angularAdmissible f := admissible_eq_angular d hd f
  have hne' : (nonnegativeAdmissible f).Nonempty := hsets.symm ▸ hne
  have hopt := sInf_mem_nonnegativeAdmissible f hne'
  have hL : 0 ≤ sInf (angularAdmissible f) := by simpa only [hsets] using hopt.1
  have hroot : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  by_cases hd2 : 2 ≤ d
  · have h := positive_curvature_full_law d hd2 P X hX hLaw f hne
    have hm : 0 < (d : ℝ) - 1 := by
      have hc : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    have hrootm : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.mpr hm
    have hroots : Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hm.le]
      have hc : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      push_cast
      nlinarith
    have hscale : intrinsicPsiTwoConstant * sInf (angularAdmissible f) /
        Real.sqrt ((d : ℝ) - 1) ≤ spherePsiTwoConstant * sInf (angularAdmissible f) /
          Real.sqrt ((d + 1 : ℕ) : ℝ) := by
      apply (div_le_div_iff₀ hrootm hroot).mpr
      have hr := mul_le_mul_of_nonneg_left hroots
        (mul_nonneg intrinsicPsiTwoConstant_pos.le hL)
      have hs := mul_nonneg (mul_nonneg (show 0 ≤ 4 * Real.pi by positivity) hL) hrootm.le
      unfold spherePsiTwoConstant
      nlinarith
    exact ⟨h.1, h.2.1, h.2.2.trans (ENNReal.ofReal_mono hscale)⟩
  · have hd1 : d = 1 := by omega
    let : PseudoMetricSpace (Carrier d) := (intrinsicMetric d hd).toPseudoMetricSpace
    let : PseudoEMetricSpace (Carrier d) := (intrinsicMetric d hd).toEMetricSpace.toPseudoEMetricSpace
    let : Dist (Carrier d) := (intrinsicMetric d hd).toDist
    have hLip : LipschitzWith (⟨sInf (angularAdmissible f), hL⟩ : ℝ≥0) f := by
      apply LipschitzWith.of_dist_le_mul
      simpa only [hsets] using! hopt.2
    have hdiam : ∀ x y : Carrier d, dist x y ≤ Real.pi := by
      intro x y
      rw [intrinsicMetric_dist]
      exact angle_le_pi _ _
    have h := BoundedConcentration.centered_psiTwo_of_diameter Real.pi Real.pi_pos hdiam
      (⟨sInf (angularAdmissible f), hL⟩ : ℝ≥0) f hLip P X hX
    have hrootle : Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [hd1]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hscale : 2 * Real.pi * sInf (angularAdmissible f) ≤
        spherePsiTwoConstant * sInf (angularAdmissible f) / Real.sqrt ((d + 1 : ℕ) : ℝ) := by
      apply (le_div_iff₀ hroot).mpr
      have hr := mul_le_mul_of_nonneg_left hrootle (by positivity : 0 ≤ 2 * Real.pi * sInf (angularAdmissible f))
      have hs := mul_nonneg intrinsicPsiTwoConstant_pos.le hL
      unfold spherePsiTwoConstant
      nlinarith
    exact ⟨h.1, h.2.1, h.2.2.trans (ENNReal.ofReal_mono hscale)⟩


/-- Actual angular path length dominates the original ambient chord. -/
theorem chord_dist_le_angle (d : ℕ) (hd : 0 < d) (x y : Carrier d) :
    dist x y ≤ angle x.val y.val := by
  have h := NumStability.Geometry.Sphere.RoundPathLength.chord_edist_le_canonicalEDist
    (d := d) x y
  rw [canonicalEDist_eq_angle x y hd] at h
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [dist_edist, ENNReal.toReal_ofReal (angle_nonneg x.val y.val)] using! hr

private theorem chord_admissible_subset (d : ℕ) (hd : 0 < d) (f : Carrier d → ℝ) :
    nonnegativeAdmissible f ⊆ angularAdmissible f := by
  intro L hL
  refine ⟨hL.1, fun x y => ?_⟩
  exact (hL.2 x y).trans (mul_le_mul_of_nonneg_left (chord_dist_le_angle d hd x y) hL.1)

theorem angular_sInf_le_chord (d : ℕ) (hd : 0 < d) (f : Carrier d → ℝ)
    (hne : (nonnegativeAdmissible f).Nonempty) :
    sInf (angularAdmissible f) ≤ sInf (nonnegativeAdmissible f) := by
  have hopt := sInf_mem_nonnegativeAdmissible f hne
  exact csInf_le ⟨0, fun _ hr => hr.1⟩ (chord_admissible_subset d hd f hopt)

/-- The same actual geometry and same universal constant give the full
chordal-Lipschitz corollary, with its own true optimal chordal norm. -/
theorem chord_mean_psiTwo_full_law (d : ℕ) (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Carrier d) (hX : Measurable X)
    (hLaw : HasLaw X (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure (d + 1)) P)
    (f : Carrier d → ℝ) (hne : (nonnegativeAdmissible f).Nonempty) :
    Integrable (fun o => f (X o)) P ∧
      IsSubGaussian P (fun o => f (X o) - ∫ z, f (X z) ∂P) ∧
      PsiTwoNorm P (fun o => f (X o) - ∫ z, f (X z) ∂P) ≤
        ENNReal.ofReal (spherePsiTwoConstant * sInf (nonnegativeAdmissible f) /
          Real.sqrt ((d + 1 : ℕ) : ℝ)) := by
  have hang : (angularAdmissible f).Nonempty := hne.mono (chord_admissible_subset d hd f)
  have h := sphere_mean_psiTwo_full_law d hd P X hX hLaw f hang
  have hs := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (angular_sInf_le_chord d hd f hne) spherePsiTwoConstant_pos.le)
    (Real.sqrt_nonneg (((d + 1 : ℕ) : ℝ)))
  exact ⟨h.1, h.2.1, h.2.2.trans (ENNReal.ofReal_mono hs)⟩

end NumStability.HDP.Metric.Sphere.RicciConcentration
