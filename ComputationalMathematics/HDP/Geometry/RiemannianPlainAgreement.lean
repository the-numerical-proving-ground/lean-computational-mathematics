import ComputationalMathematics.HDP.Geometry.RiemannianPlain
import ComputationalMathematics.Geometry.Manifold.CanonicalRiemannianDistance
import ComputationalMathematics.Geometry.Manifold.RiemannianConnectionUniqueness
import ComputationalMathematics.Analysis.FiniteDimensional.BilinearOrthonormalTrace
import ComputationalMathematics.Geometry.Manifold.ChartDensityChangeOfVariables
import ComputationalMathematics.Geometry.Manifold.FiniteModelRicciLowerInfimum
import ComputationalMathematics.Geometry.Manifold.FiniteModelRicciJointContinuity
import ComputationalMathematics.Analysis.Geometry.SmoothConnectionCurvature

/-! # Agreement of the plain Riemannian vocabulary with the canonical constructions

The plain length, distance, Levi-Civita characterization, frame-trace unit Ricci values and
chart-density volume agree with the canonical path length, distance, bundled Riemannian
connection, Ricci contraction and glued chart volume.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Set MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace NumStability.HDP.Geometry.RiemannianPlain

open NumStability.Geometry.Manifold NumStability.Geometry.Manifold.CanonicalRiemannianDistance
open NumStability.Analysis.FiniteDimensional (trace_eq_sum_of_orthonormal exists_orthonormal)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : Metric E M)

omit [FiniteDimensional ℝ E] in
theorem length_eq_canonical (γ : ℝ → M) (a b : ℝ) :
    length g γ a b = canonicalPathELength g γ a b := by
  let : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, E) p) := ⟨g.toRiemannianMetric⟩
  show _ = Manifold.pathELength 𝓘(ℝ, E) γ a b
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  unfold length
  congr 1
  funext t
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

omit [FiniteDimensional ℝ E] in
theorem distance_eq_canonical (x y : M) : distance g x y = canonicalEDist g x y := by
  let : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, E) p) := ⟨g.toRiemannianMetric⟩
  apply le_antisymm
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨γ, h0, h1, hγ, hlt⟩ := Manifold.exists_lt_of_riemannianEDist_lt (I := 𝓘(ℝ, E)) hr
    calc distance g x y ≤ length g γ 0 1 := by
          unfold distance
          exact iInf₂_le_of_le γ hγ (iInf₂_le_of_le h0 h1 le_rfl)
      _ = Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := length_eq_canonical g γ 0 1
      _ < r := hlt
  · unfold distance
    refine le_iInf₂ fun γ hγ => le_iInf₂ fun h0 h1 => ?_
    rw [length_eq_canonical]
    exact Manifold.riemannianEDist_le_pathELength hγ h0 h1 zero_le_one



section Connection

open NumStability.Analysis.Geometry

omit [FiniteDimensional ℝ E] in
/-- A bundled smooth connection that is metric compatible and torsion free is a
Levi-Civita connection in the plain sense. -/
theorem isLeviCivita_of_smoothConnection (C : SmoothConnection 𝓘(ℝ, E) M)
    (hmetric : ∀ (U W Z : SmoothTangentField 𝓘(ℝ, E) M) (p : M),
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun q => g.inner q (W q) (Z q)) p : E →L[ℝ] ℝ) (U p) =
        g.inner p (C.covDeriv U W p) (Z p) + g.inner p (W p) (C.covDeriv U Z p))
    (htorsion : ∀ (U W : SmoothTangentField 𝓘(ℝ, E) M) (p : M),
      C.covDeriv U W p - C.covDeriv W U p = VectorField.mlieBracket 𝓘(ℝ, E) U W p) :
    IsLeviCivita g C.covDeriv := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U U' W p
    simp only [fieldAt, fieldAdd, C.add_left]
    rfl
  · intro U W W' p
    simp only [fieldAt, fieldAdd, C.add_right]
    rfl
  · intro f hf U U' W hU p
    have hU' : U' = smulFunction 𝓘(ℝ, E) M ⟨f, hf⟩ U := by
      apply ContMDiffSection.ext
      intro q
      exact hU q
    simp only [fieldAt, hU', C.smul_left, smulFunction_apply]
    rfl
  · intro f hf U W W' hW p
    have hW' : W' = smulFunction 𝓘(ℝ, E) M ⟨f, hf⟩ W := by
      apply ContMDiffSection.ext
      intro q
      exact hW q
    simp only [fieldAt, hW', C.leibniz]
    rw [add_comm]
    rfl
  · intro U W Z p
    exact hmetric U W Z p
  · intro U W p
    exact htorsion U W p

/-- Any two plain Levi-Civita connections agree. -/
theorem isLeviCivita_unique [T2Space M] (D D' : Field E M → Field E M → Field E M)
    (hD : IsLeviCivita g D) (hD' : IsLeviCivita g D') : D = D' := by
  obtain ⟨-, -, -, -, hDm, hDt⟩ := hD
  obtain ⟨-, -, -, -, hD'm, hD't⟩ := hD'
  funext U W
  apply ContMDiffSection.ext
  intro p
  let S := Field E M
  let Cp : S → S → E := fun Z T => D Z T p
  let Dp : S → S → E := fun Z T => D' Z T p
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (g.inner p : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap
  have hCD : Cp = Dp := by
    apply NumStability.Analysis.Geometry.IntrinsicKoszul.eq_of_metric_compatible_torsion B
      (fun v w => g.symm p v w) (fun v hv => g.pos p v hv) (fun Z : S => Z p)
      Cp Dp
      (fun Z T : S => VectorField.mlieBracket 𝓘(ℝ, E) Z T p)
      (fun Z T R : S =>
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun q => g.inner q (T q) (R q)) p : E →L[ℝ] ℝ) (Z p))
    · intro Z T R
      exact hDm Z T R p
    · intro Z T R
      exact hD'm Z T R p
    · intro Z T
      exact hDt Z T p
    · intro Z T
      exact hD't Z T p
    · intro Z T
      obtain ⟨R, hR⟩ :=
        NumStability.Geometry.Manifold.RiemannianConnectionUniqueness.exists_smoothTangentField_value
          p (Cp Z T - Dp Z T)
      exact ⟨R, hR⟩
  exact congrArg (fun Q : S → S → E => Q U W) hCD

end Connection

section Ricci

open NumStability.Analysis.Geometry NumStability.Geometry.Manifold
open FiniteModelRicciContraction

variable [T2Space M]

private def pointForm (p : M) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp (g.inner p : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap

/-- The plain frame-trace Ricci values are the project's unit Ricci values. -/
theorem unitRicciValues_eq (C : SmoothConnection 𝓘(ℝ, E) M)
    (hcurv : ∀ (U W Z : SmoothTangentField 𝓘(ℝ, E) M) (p : M),
      curvatureEndomorphism g p (W p) (Z p) (U p) =
        C.covDeriv U (C.covDeriv W Z) p - C.covDeriv W (C.covDeriv U Z) p -
          C.covDeriv (SmoothConnectionCurvature.bracket 𝓘(ℝ, E) M U W) Z p)
    (htrace : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ, E) p),
      ricci g p v w = LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E) p) (curvatureEndomorphism g p v w)) :
    unitRicciValues g C.covDeriv = FiniteModelRicciLowerInfimum.unitRicciValues g := by
  have hsum : ∀ (p : M) (V : Field E M) (F : Fin (Module.finrank ℝ E) → Field E M),
      (∀ i j, metricAt g p (fieldAt (F i) p) (fieldAt (F j) p) = if i = j then 1 else 0) →
      ricci g p (V p) (V p) = ∑ i, metricAt g p
        (fieldAt (C.covDeriv (F i) (C.covDeriv V V)) p - fieldAt (C.covDeriv V (C.covDeriv (F i) V)) p -
          fieldAt (C.covDeriv (SmoothConnectionCurvature.bracket 𝓘(ℝ, E) M (F i) V) V) p)
        (fieldAt (F i) p) := by
    intro p V F hF
    rw [htrace]
    have ht := trace_eq_sum_of_orthonormal (V := E) (pointForm g p) (fun i => F i p)
      (fun i j => hF i j) (curvatureEndomorphism g p (V p) (V p))
    refine ht.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun w : E => g.inner p w ((F i) p)) (hcurv (F i) V V p)
  ext r
  constructor
  · rintro ⟨p, V, F, B, hV, hF, hB, rfl⟩
    have hBeq : ∀ i, B i = SmoothConnectionCurvature.bracket 𝓘(ℝ, E) M (F i) V := by
      intro i
      apply ContMDiffSection.ext
      intro q
      exact hB i q
    refine ⟨TotalSpace.mk' E p (V p), hV, ?_⟩
    change ricci g p (V p) (V p) = _
    rw [hsum p V F hF]
    simp only [hBeq]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨V, hV⟩ :=
      NumStability.Geometry.Manifold.RiemannianConnectionUniqueness.exists_smoothTangentField_value
        (E := E) z.proj (show E from z.2)
    obtain ⟨e, he⟩ := exists_orthonormal (V := E) (pointForm g z.proj)
      (fun v w => g.symm z.proj v w) (fun v hv => g.pos z.proj v hv)
    have hF : ∀ i, ∃ W : SmoothTangentField 𝓘(ℝ, E) M, W z.proj = e i := fun i =>
      NumStability.Geometry.Manifold.RiemannianConnectionUniqueness.exists_smoothTangentField_value
        z.proj (e i)
    choose F hFe using hF
    refine ⟨z.proj, V, F, fun i => SmoothConnectionCurvature.bracket 𝓘(ℝ, E) M (F i) V, ?_, ?_,
      fun i q => rfl, ?_⟩
    · simp only [fieldAt, hV]
      exact hz
    · intro i j
      simp only [fieldAt, hFe]
      exact he i j
    · have horth : ∀ i j, metricAt g z.proj (fieldAt (F i) z.proj) (fieldAt (F j) z.proj) =
          if i = j then 1 else 0 := by
        intro i j
        simp only [fieldAt, hFe]
        exact he i j
      have h := hsum z.proj V F horth
      rw [hV] at h
      exact h

end Ricci

section Volume

open NumStability.Geometry.Manifold ChartDensityChangeOfVariables MetricChartDensity
open ChartGramTransition

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
theorem coordinateDensity_eq (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (a : M) (y : E)
    (hy : y ∈ (chartAt E a).target) :
    coordinateDensity g b a y = Real.sqrt (chartGram g b a y).det := by
  unfold coordinateDensity metricChartDensity
  congr 2
  ext i j
  have hr : (chartAt E a) ((chartAt E a).symm y) = y := (chartAt E a).right_inv hy
  simp only [metricChartGram, Matrix.of_apply, chartGram, metricAt, chartPoint, chartVector,
    inverseChartDerivative]
  rw [hr]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The project's chart formula for a measure gives the plain chart-density law. -/
theorem isRiemannianVolume_of_chart_formula (μ : Measure M)
    (h : ∀ (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (a : M),
      μ.restrict (chartAt E a).source =
        (Measure.map (chartAt E a).symm
          ((b.addHaar.restrict (chartAt E a).target).withDensity
            (fun z => ENNReal.ofReal (coordinateDensity g b a z)))).restrict
          (chartAt E a).source) :
    IsRiemannianVolume g μ := by
  intro b a S hS hsub
  have htgt : MeasurableSet (chartAt E a).target := (chartAt E a).open_target.measurableSet
  have hmeas : AEMeasurable (chartAt E a).symm
      ((b.addHaar.restrict (chartAt E a).target).withDensity
        (fun z => ENNReal.ofReal (coordinateDensity g b a z))) :=
    ((chartAt E a).continuousOn_symm.aemeasurable htgt).mono_ac
      (withDensity_absolutelyContinuous _ _)
  calc μ S = μ.restrict (chartAt E a).source S := by
        rw [Measure.restrict_apply hS, Set.inter_eq_left.mpr hsub]
    _ = _ := by rw [h b a]
    _ = ∫⁻ y in (chartAt E a).symm ⁻¹' S ∩ (chartAt E a).target,
          ENNReal.ofReal (coordinateDensity g b a y) ∂b.addHaar := by
        rw [Measure.restrict_apply hS, Set.inter_eq_left.mpr hsub,
          Measure.map_apply_of_aemeasurable hmeas hS, withDensity_apply',
          Measure.restrict_restrict' htgt]
    _ = _ := by
        rw [Set.inter_comm]
        apply lintegral_congr_ae
        have hsmall : b.addHaar.restrict ((chartAt E a).target ∩ chartPoint a ⁻¹' S) ≤
            b.addHaar.restrict (chartAt E a).target :=
          Measure.restrict_mono Set.inter_subset_left le_rfl
        refine Filter.Eventually.filter_mono (ae_mono hsmall) ?_
        refine (ae_restrict_iff' htgt).mpr (Filter.Eventually.of_forall fun y hy => ?_)
        simp only [coordinateDensity_eq g b a y hy]

/-- Two plain Riemannian volume measures of the same metric agree. -/
theorem isRiemannianVolume_unique [CompactSpace M] (μ ν : Measure M)
    (hμ : IsRiemannianVolume g μ) (hν : IsRiemannianVolume g ν) : μ = ν := by
  let b := Module.finBasis ℝ E
  have hloc : ∀ a : M, μ.restrict (chartAt E a).source = ν.restrict (chartAt E a).source := by
    intro a
    ext S hS
    have hS' := hS.inter (chartAt E a).open_source.measurableSet
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
      hμ b a _ hS' Set.inter_subset_right, hν b a _ hS' Set.inter_subset_right]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a : M => (chartAt E a).source)
    (fun a => (chartAt E a).open_source)
    (fun x _ => Set.mem_iUnion.2 ⟨x, mem_chart_source E x⟩)
  have hcover : ⋃ i : t, (chartAt E (i : M)).source = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Set.mem_iUnion.2 ⟨⟨a, ha⟩, hxa⟩
  exact (Measure.ext_iff_of_iUnion_eq_univ hcover).mpr fun i => hloc i

end Volume

end NumStability.HDP.Geometry.RiemannianPlain
