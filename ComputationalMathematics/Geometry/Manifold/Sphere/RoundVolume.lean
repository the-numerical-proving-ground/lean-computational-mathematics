import ComputationalMathematics.Geometry.Manifold.Sphere.RoundVolumeDensity
import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.Area
import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeGluing

/-!
# Actual round-sphere volume and spherical area

Actual weighted measures are transported by the actual orthonormal frame.
The chart-area theorem then identifies every actual local chart measure,
and finite-cover uniqueness identifies the constructed global volume.
No volume or law characterization is assumed as an input.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace ENNReal
namespace NumStability.Geometry.Sphere.RoundVolume
open NumStability.Geometry.Manifold.RiemannianVolumeGluing
open NumStability.Geometry.Sphere.RoundMetric RoundVolumeDensity Stereographic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The actual frame transports the actual weighted perpendicular measure. -/
theorem frame_weighted_map {d : ℕ} (p : V)
    (b : OrthonormalBasis (Fin d) ℝ (ℝ ∙ p)ᗮ) :
    letI : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
    Measure.map b.repr ((perpendicularVolume p).withDensity
      (fun w => ENNReal.ofReal (chartDensity d w))) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun y => ENNReal.ofReal (chartDensity d y)) := by
  let : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
  let : BorelSpace (ℝ ∙ p)ᗮ := ⟨rfl⟩
  have hb := actual_frame_measurePreserving p b
  ext S hS
  rw [Measure.map_apply hb.measurable hS,
    withDensity_apply _ (hS.preimage hb.measurable), withDensity_apply _ hS]
  have hd : ∀ w : (ℝ ∙ p)ᗮ, chartDensity d w = chartDensity d (b.repr w) := by
    intro w
    simp only [chartDensity, chartFactor, b.repr.norm_map]
  simp_rw [hd]
  exact hb.setLIntegral_comp_preimage hS (chartDensity_continuous d).measurable.ennreal_ofReal

variable {d : ℕ} [Fact (Module.finrank ℝ V = d + 1)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal inverse-chart pushforward equals actual stereographic area. -/
theorem localChartMeasure_eq_chartArea
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (a : Metric.sphere (0 : V) 1) :
    localChartMeasure (roundMetric (V := V) (d := d)) e.toBasis a =
      chartArea (↑(-a) : V) d (norm_eq_of_mem_sphere (-a)) := by
  let p : V := ↑(-a)
  let hp : ‖p‖ = 1 := norm_eq_of_mem_sphere (-a)
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
    (ne_zero_of_mem_unit_sphere (-a))
  let : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
  let : BorelSpace (ℝ ∙ p)ᗮ := ⟨rfl⟩
  have hi : Continuous (chartAt (EuclideanSpace ℝ (Fin d)) a).symm := by
    apply continuousOn_univ.mp
    simpa only [show (chartAt (EuclideanSpace ℝ (Fin d)) a).target = Set.univ from
      stereographic'_target (-a)] using
      (chartAt (EuclideanSpace ℝ (Fin d)) a).continuousOn_symm
  have hcomp : (chartAt (EuclideanSpace ℝ (Fin d)) a).symm ∘ b.repr =
      stereoInvFun hp := by
    funext w
    change (stereographic hp).symm (b.repr.symm (b.repr w)) = stereoInvFun hp w
    rw [b.repr.symm_apply_apply]
    rfl
  unfold localChartMeasure
  simp_rw [coordinateDensity_eq_chartDensity e a]
  rw [e.addHaar_eq_volume,
    show (chartAt (EuclideanSpace ℝ (Fin d)) a).target = Set.univ from
      stereographic'_target (-a), Measure.restrict_univ,
    ← frame_weighted_map p b, Measure.map_map hi.measurable b.repr.continuous.measurable,
    hcomp]
  rfl

/-- No ambient-frame existence hypothesis remains in the final area identity. -/
theorem localChartMeasure_eq_toSphere
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (a : Metric.sphere (0 : V) 1) (hd : 1 ≤ d) :
    localChartMeasure (roundMetric (V := V) (d := d)) e.toBasis a =
      (volume : Measure V).toSphere := by
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
    (ne_zero_of_mem_unit_sphere (-a))
  let q : Fin (Module.finrank ℝ V) ≃ Unit ⊕ Fin d := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_unique]
    rw [show Module.finrank ℝ V = d + 1 from Fact.out, Nat.add_comm d 1])
  let c := (stdOrthonormalBasis ℝ V).reindex q
  exact (localChartMeasure_eq_chartArea e a).trans
    (chartArea_eq_toSphere (↑(-a) : V) (norm_eq_of_mem_sphere (-a)) b c hd)

/-- Every actual finite-cover volume is the actual Haar-to-sphere measure. -/
theorem chartVolume_eq_toSphere
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (C : FiniteChartCover (E := EuclideanSpace ℝ (Fin d))
      (M := Metric.sphere (0 : V) 1)) (hd : 1 ≤ d) :
    chartVolume (roundMetric (V := V) (d := d)) e.toBasis C =
      (volume : Measure V).toSphere := by
  apply measure_eq_of_cover_restrict
    (fun i => (chartAt (EuclideanSpace ℝ (Fin d)) (C.center i)).source) C.covers
  intro i
  rw [chartVolume_restrict_chart, localChartMeasure_eq_toSphere e (C.center i) hd]

/-- Literal normalization of actual Riemannian volume is normalized area. -/
theorem normalizedChartVolume_eq
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d))) (hd : 1 ≤ d) :
    normalizedChartVolume (roundMetric (V := V) (d := d)) e.toBasis =
      ((volume : Measure V).toSphere Set.univ)⁻¹ • (volume : Measure V).toSphere := by
  unfold normalizedChartVolume selectedChartVolume
  rw [chartVolume_eq_toSphere e _ hd]

end NumStability.Geometry.Sphere.RoundVolume
