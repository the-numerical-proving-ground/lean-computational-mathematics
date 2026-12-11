import ComputationalMathematics.HDP.Geometry.RiemannianPlainAgreement
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothMinimizingPath
import ComputationalMathematics.Geometry.Manifold.RiemannianMetricSegmentSpeed
import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeMass
import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeBasis
import ComputationalMathematics.Geometry.Manifold.ZeroDimensionalRiemannianVolume
import ComputationalMathematics.Geometry.Manifold.FiniteModelRicciLowerCharacterization
import ComputationalMathematics.Geometry.Manifold.FiniteModelCurvatureSymmetries

/-! # Compact connected manifolds in the plain Riemannian vocabulary

For a smooth Riemannian metric on a compact connected manifold, stated in the plain
vocabulary of `ComputationalMathematics.HDP.Geometry.RiemannianPlain`:

* the distance is finite and equals the piecewise-smooth distance;
* it is the extended distance of a metric space inducing the manifold topology;
* any two points are joined by a minimizing geodesic;
* the selected chart volume is the unique Riemannian volume; it is positive and finite,
  normalizes to a probability measure, and has mass one in dimension zero;
* the bundled connection is the unique Levi-Civita connection; its unit Ricci values are the
  canonical ones, and in positive dimension its Ricci constant is their attained minimum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v

open Set MeasureTheory Bundle
open scoped ContDiff Manifold ENNReal

namespace NumStability.HDP.Geometry.RiemannianPlain

open NumStability.Geometry.Manifold NumStability.Geometry.Manifold.CanonicalRiemannianDistance
open NumStability.Analysis.Geometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type v} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [ConnectedSpace M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] (g : Metric E M)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The plain distance is finite and equals the piecewise-smooth distance. -/
theorem distance_lt_top_and_eq_piecewiseDistance (x y : M) :
    distance g x y < ⊤ ∧ distance g x y = piecewiseDistance g x y := by
  rw [distance_eq_canonical]
  refine ⟨canonicalEDist_lt_top g x y, ?_⟩
  obtain ⟨Λ, δ₀, δ₁, -, -, -, -, hx, hy, hlen, hmin⟩ :=
    RiemannianSmoothMinimizingPath.exists_smooth_minimizing_path g (Module.finBasis ℝ E) x y
  apply le_antisymm
  · unfold piecewiseDistance
    refine le_iInf fun n => le_iInf fun τ => le_iInf fun γ => le_iInf fun hτ => le_iInf fun hγ =>
      le_iInf fun h0 => le_iInf fun h1 => ?_
    rw [← hlen]
    refine (hmin γ τ n hτ hγ h0 h1).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [length_eq_canonical]
  · rw [← distance_eq_canonical]
    unfold distance piecewiseDistance
    refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun h0 => le_iInf fun h1 => ?_
    refine iInf_le_of_le 1 (iInf_le_of_le (fun i => (i : ℝ)) (iInf_le_of_le γ ?_))
    refine iInf_le_of_le (fun i hi => ?_) (iInf_le_of_le (fun i hi => ?_)
      (iInf_le_of_le (by simpa using h0) (iInf_le_of_le (by simpa using h1) ?_)))
    · simp
    · have : i = 0 := by omega
      subst this
      simpa using hγ
    · simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The plain distance is the extended distance of a metric space inducing the topology. -/
theorem exists_metricSpace_edist_eq_distance :
    ∃ m : MetricSpace M,
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) ∧
      ∀ x y : M, @edist M m.toEDist x y = distance g x y := by
  refine ⟨canonicalMetricSpace g, canonicalMetricSpace_topology g, fun x y => ?_⟩
  rw [distance_eq_canonical]
  exact canonicalMetricSpace_edist g x y

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- Any two points are joined by a minimizing geodesic. -/
theorem exists_isMinimizingGeodesic (x y : M) : ∃ γ : ℝ → M, IsMinimizingGeodesic g γ x y := by
  obtain ⟨Λ, δ₀, δ₁, hδ₀, hδ₁, hΛ, heq, hx, hy, hlen, -⟩ :=
    RiemannianSmoothMinimizingPath.exists_smooth_minimizing_path g (Module.finBasis ℝ E) x y
  have hfin : canonicalEDist g x y ≠ ⊤ := (canonicalEDist_lt_top g x y).ne
  refine ⟨Λ, hΛ.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, hx, hy, ?_, ?_⟩
  · intro s hs t ht
    rw [distance_eq_canonical, distance_eq_canonical, heq hs, heq ht,
      RiemannianMetricSegmentSpeed.segmentCurve_canonicalEDist g x y s t hs ht,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, mul_comm]
  · rw [length_eq_canonical, distance_eq_canonical]
    exact hlen

omit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [Nonempty M] in
/-- The selected chart volume satisfies the plain Riemannian volume characterization. -/
theorem isRiemannianVolume_selectedChartVolume :
    IsRiemannianVolume g (RiemannianVolumeGluing.selectedChartVolume g (Module.finBasis ℝ E)) := by
  apply isRiemannianVolume_of_chart_formula
  intro b a
  have hμ : RiemannianVolumeGluing.selectedChartVolume g (Module.finBasis ℝ E) =
      RiemannianVolumeGluing.chartVolume g b
        (RiemannianVolumeGluing.selectedChartCover (E := E) (M := M)) :=
    (RiemannianVolumeBasis.selectedChartVolume_basis_independent_general g _ b).trans
      (RiemannianVolumeGluing.chartVolume_eq_of_covers g b _ _)
  rw [hμ]
  exact RiemannianVolumeGluing.chartVolume_restrict_chart g b _ a

omit [T2Space M] [SecondCountableTopology M] in
/-- The Riemannian volume exists and is unique; it is positive, finite, normalizes to a
probability measure, and has mass one in dimension zero. -/
theorem exists_unique_riemannianVolume :
    ∃ vol : Measure M, IsRiemannianVolume g vol ∧
      (∀ μ : Measure M, IsRiemannianVolume g μ → μ = vol) ∧
      0 < vol univ ∧ vol univ < ⊤ ∧ IsProbabilityMeasure ((vol univ)⁻¹ • vol) ∧
      (Module.finrank ℝ E = 0 → vol univ = 1) := by
  set e := Module.finBasis ℝ E
  set vol := RiemannianVolumeGluing.selectedChartVolume g e with hvol
  have hvolume : IsRiemannianVolume g vol := isRiemannianVolume_selectedChartVolume g
  refine ⟨vol, hvolume, fun μ hμ => isRiemannianVolume_unique g μ vol hμ hvolume,
    RiemannianVolumeMass.chartVolume_pos g e _, RiemannianVolumeMass.chartVolume_finite g e _,
    RiemannianVolumeMass.normalizedChartVolume_probability g e, fun h => ?_⟩
  exact ZeroDimensionalRiemannianVolume.selectedChartVolume_univ_one_of_finrank_zero g e h
    (Classical.choice inferInstance)

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The bundled connection is a Levi-Civita connection in the plain sense. -/
theorem isLeviCivita_riemannianConnection :
    IsLeviCivita g (FiniteModelRiemannianConnection.riemannianConnection g).covDeriv :=
  isLeviCivita_of_smoothConnection g _
    (FiniteModelRiemannianConnection.riemannianConnection_metric_compatible g)
    (FiniteModelRiemannianConnection.riemannianConnection_torsion g)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The unit Ricci values of the bundled connection are the canonical unit Ricci values. -/
theorem unitRicciValues_riemannianConnection :
    unitRicciValues g (FiniteModelRiemannianConnection.riemannianConnection g).covDeriv =
      FiniteModelRicciLowerInfimum.unitRicciValues g :=
  unitRicciValues_eq g _
    (fun U W Z p => (FiniteModelRicciContraction.riemannianCurvature_eq_curvatureEndomorphism
      g U W Z p).symm)
    (fun _ _ _ => rfl)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The unit Ricci values of any Levi-Civita connection are the canonical ones. -/
theorem unitRicciValues_eq_of_isLeviCivita (D : Field E M → Field E M → Field E M)
    (hD : IsLeviCivita g D) :
    unitRicciValues g D = FiniteModelRicciLowerInfimum.unitRicciValues g := by
  rw [isLeviCivita_unique g D _ hD (isLeviCivita_riemannianConnection g)]
  exact unitRicciValues_riemannianConnection g

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The Ricci constant of any Levi-Civita connection is the completed Ricci lower constant. -/
theorem ricciConstant_eq_completedRicciLowerConstant (D : Field E M → Field E M → Field E M)
    (hD : IsLeviCivita g D) :
    ricciConstant g D = FiniteModelUnitTangentCompactness.completedRicciLowerConstant g := by
  rw [isLeviCivita_unique g D _ hD (isLeviCivita_riemannianConnection g), ricciConstant,
    unitRicciValues_riemannianConnection g]
  rfl


omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- The Levi-Civita connection exists and is unique; in dimension zero the manifold is a point
with Ricci constant zero, and in positive dimension the Ricci constant is the least unit Ricci
value. -/
theorem exists_unique_leviCivita :
    ∃ D : Field E M → Field E M → Field E M, IsLeviCivita g D ∧
      (∀ D' : Field E M → Field E M → Field E M, IsLeviCivita g D' → D' = D) ∧
      (Module.finrank ℝ E = 0 → Subsingleton M ∧ ricciConstant g D = 0) ∧
      (0 < Module.finrank ℝ E → IsLeast (unitRicciValues g D) (ricciConstant g D)) := by
  let C := FiniteModelRiemannianConnection.riemannianConnection g
  have hLC : IsLeviCivita g C.covDeriv := isLeviCivita_riemannianConnection g
  have hset := unitRicciValues_riemannianConnection g
  refine ⟨C.covDeriv, hLC, fun D' hD' => isLeviCivita_unique g D' C.covDeriv hD' hLC, ?_, ?_⟩
  · intro h0
    refine ⟨ZeroDimensionalRiemannianVolume.subsingleton_of_finrank_zero h0, ?_⟩
    simp [ricciConstant, h0]
  · intro hd
    have hr : ricciConstant g C.covDeriv =
        FiniteModelUnitTangentCompactness.completedRicciLowerConstant g := by
      rw [ricciConstant, ite_eq_right hd.ne', hset,
        FiniteModelUnitTangentCompactness.completedRicciLowerConstant_of_finrank_pos g hd]
      rfl
    obtain ⟨p, w, hw, hpw⟩ := FiniteModelUnitTangentCompactness.exists_unit_completed_minimizer g hd
    rw [hr, hset]
    refine ⟨⟨TotalSpace.mk' E p w, hw, hpw⟩, ?_⟩
    rintro r ⟨z, hz, rfl⟩
    have := FiniteModelRicciLowerCharacterization.completedRicciLowerConstant_mul_inner_le g z.proj z.2
    rw [show g.inner z.proj z.2 z.2 = 1 from hz, mul_one] at this
    exact this

end NumStability.HDP.Geometry.RiemannianPlain
