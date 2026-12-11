import ComputationalMathematics.Geometry.Manifold.RiemannianCutoffLaplacianLimit
import ComputationalMathematics.Geometry.Manifold.RiemannianBoundedGraphMollification

/-!
# Actual partition Laplacian cancellation

The original geometry, energy completion and all
original norms are retained. Global cancellation and graph convergence are
proved below only when an actual theorem states them, never as premises.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Geometry.Manifold.RiemannianPartitionLaplacianCancellation

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianEnergyCoordinateWeakGradient RiemannianEnergyHilbert
open RiemannianLaplacianL2 RiemannianSmoothL2Core RiemannianLaplacianSmoothLinear
open RiemannianChartL2Localization RiemannianChartWeakEquation
open BasisChartCoordinates BasisChartDifferentialTransport FiniteEllipticChartPartition
open FiniteModelRiemannianGradient FiniteModelRiemannianLaplacian FiniteModelLaplacianCalculus
open FiniteModelDivergencePartition RiemannianCutoffLaplacianLimit
open NumStability.Analysis.Geometry.CoordinateLaplacianGreen
open NumStability.Analysis.Geometry.CoordinateMetricProductCalculus
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The actual coordinate scalar is smooth on the genuine chart target. -/
theorem smooth_scalar_coordinate_contDiffOn
    (a : M) (f : scalarAlgebra (E := E) (M := M)) :
    ContDiffOn ℝ ∞ (basisCoordinateFunction e a (f : M → ℝ)) (basisChartTarget e a) := by
  have he : ContMDiffOn (𝓘(ℝ, Fin n → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
  have hi := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := a)).comp he
    (fun _ hz => hz)
  exact (f.property.comp_contMDiffOn hi).contDiffOn

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The actual compact coordinate raw cutoff of a smooth scalar is globally
smooth, using zero germs instead of a globally smooth inverse chart premise. -/
theorem smooth_scalar_raw_contDiff
    (a : M) (η : (Fin n → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η)
    (hsη : tsupport η ⊆ basisChartTarget e a)
    (f : scalarAlgebra (E := E) (M := M)) : ContDiff ℝ ∞ (raw e a η f) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q ∈ basisChartTarget e a
  · exact ((hη.contDiffOn.mul (smooth_scalar_coordinate_contDiffOn e a f)).contDiffAt
      ((basisChartTarget_isOpen e a).mem_nhds hq))
  · have hn : q ∉ tsupport η := fun h => hq (hsη h)
    have he : raw e a η f =ᶠ[𝓝 q] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      simp only [raw, hy, zero_mul, Pi.zero_apply]
    exact contDiffAt_const.congr_of_eventuallyEq he

omit [T2Space M] in
/-- Genuine smooth scalar support controls its actual global Laplacian
support, through the actual gradient and connection-divergence support laws. -/
theorem globalLaplacian_tsupport_subset
    (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    tsupport (globalLaplacian g f) ⊆ tsupport f := by
  have hz (p : M) (hp : p ∉ tsupport f) : globalGradient g f p = 0 := by
    have he : f =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hp
    have hd : (mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) = 0 := by
      rw [he.mfderiv_eq]
      exact mfderiv_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (M := M) (c := (0 : ℝ)) (x := p)
    have h := globalGradient_pairing g f p ((hf p).mdifferentiableAt (by simp))
      (globalGradient g f p)
    rw [hd] at h
    change g.inner p (globalGradient g f p) (globalGradient g f p) = 0 at h
    by_contra hn
    exact (ne_of_gt (g.pos p (globalGradient g f p) hn)) h
  have hgrad : tsupport (fun p => (globalGradient g f p : E)) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro p hp
    by_contra hn
    exact hp (hz p hn)
  exact (globalDivergence_tsupport_subset g (globalGradient g f)
    (globalGradient_contMDiff g f hf)).trans hgrad

/-- Globalizing an actual smooth compact coordinate test globalizes its
actual coordinate Laplacian with the literal supported chart pullback. -/
theorem globalChartTest_laplacian
    (a : M) (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ basisChartTarget e a) (p : M) :
    globalLaplacian g (globalChartTest e a ψ) p =
      supportedPullback e a (metricLaplacian (basisCoordinateMetric g e a) ψ) p := by
  classical
  have hf := (globalChartTest_contMDiff_compact e a ψ hψ hcψ hsψ).1
  by_cases hp : p ∈ (chartAt E a).source
  · have hq : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
      change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
      simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
    have hcoord : chartCoordinates e a p = e.equivFunL ((chartAt E a) p) := by
      simp only [chartCoordinates, piecewise_eq_of_mem _ _ _ hp]
    rw [supportedPullback, indicator_of_mem hp, Function.comp_apply, hcoord,
      globalLaplacian_eq_basisChart g e a p hp _ hf]
    apply metricLaplacian_congr_germ
    filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hq] with q hq
    exact basisCoordinateFunction_globalChartTest e a ψ q hq
  · have hn : p ∉ tsupport (globalLaplacian g (globalChartTest e a ψ)) := by
      intro h
      exact hp (globalChartTest_tsupport_subset e a ψ hcψ hsψ
        (globalLaplacian_tsupport_subset g _ hf h))
    rw [image_eq_zero_of_notMem_tsupport hn]
    simp only [supportedPullback, indicator_of_notMem hp]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold (𝓘(ℝ, E)) ∞ M] in
/-- The literal inner cutoff times the outer-localized smooth scalar
is exactly the global inner cutoff times the original scalar. -/
theorem globalChartTest_raw_product
    (a : M) (σ η : (Fin n → ℝ) → ℝ)
    (hone : ∀ q ∈ tsupport σ, η =ᶠ[𝓝 q] 1)
    (f : scalarAlgebra (E := E) (M := M)) :
    globalChartTest e a (σ * raw e a η f) =
      (globalChartTest e a σ) * (f : M → ℝ) := by
  classical
  funext p
  by_cases hp : p ∈ (chartAt E a).source
  · let q := e.equivFunL ((chartAt E a) p)
    have hinv : basisInverseChart e a q = p := by
      simp only [q, basisInverseChart, Function.comp_apply, e.equivFunL.symm_apply_apply,
        (chartAt E a).left_inv hp]
    change (chartAt E a).source.indicator (fun p =>
      (σ * raw e a η f) (e.equivFunL ((chartAt E a) p))) p =
      (chartAt E a).source.indicator (fun p => σ (e.equivFunL ((chartAt E a) p))) p * (f : M → ℝ) p
    rw [indicator_of_mem hp, indicator_of_mem hp]
    change σ q * (η q * (f : M → ℝ) (basisInverseChart e a q)) = σ q * (f : M → ℝ) p
    rw [hinv]
    by_cases hz : σ q = 0
    · simp only [hz, zero_mul]
    · rw [(hone q (subset_tsupport σ hz)).eq_of_nhds]
      simp only [Pi.one_apply, one_mul]
  · simp only [globalChartTest, indicator_of_notMem hp, Pi.mul_apply, zero_mul]

omit [T2Space M] in
/-- A true outer-one germ identifies the actual principal local Laplacian
with the inner-cutoff multiple of the original global smooth Laplacian. -/
theorem principal_raw_laplacian_pullback
    (a : M) (σ η : (Fin n → ℝ) → ℝ)
    (hone : ∀ q ∈ tsupport σ, η =ᶠ[𝓝 q] 1)
    (f : scalarAlgebra (E := E) (M := M)) :
    supportedPullback e a (fun q => σ q *
      metricLaplacian (basisCoordinateMetric g e a) (raw e a η f) q) =
      fun p => globalChartTest e a σ p * globalLaplacian g (f : M → ℝ) p := by
  classical
  funext p
  by_cases hp : p ∈ (chartAt E a).source
  · have hcoord : chartCoordinates e a p = e.equivFunL ((chartAt E a) p) := by
      simp only [chartCoordinates, piecewise_eq_of_mem _ _ _ hp]
    rw [supportedPullback, indicator_of_mem hp, Function.comp_apply, hcoord]
    change σ (e.equivFunL ((chartAt E a) p)) * _ =
      (chartAt E a).source.indicator (fun p => σ (e.equivFunL ((chartAt E a) p))) p * _
    rw [indicator_of_mem hp]
    let q := e.equivFunL ((chartAt E a) p)
    by_cases hz : σ q = 0
    · change σ q * _ = σ q * _
      rw [hz, zero_mul, zero_mul]
    · have he : raw e a η f =ᶠ[𝓝 q] basisCoordinateFunction e a (f : M → ℝ) := by
        filter_upwards [hone q (subset_tsupport σ hz)] with y hy
        simp only [raw, hy, Pi.one_apply, one_mul]
      have hl := globalLaplacian_eq_basisChart g e a p hp (f : M → ℝ) f.property
      change σ q * metricLaplacian (basisCoordinateMetric g e a) (raw e a η f) q =
        σ q * globalLaplacian g (f : M → ℝ) p
      rw [metricLaplacian_congr_germ _ _ _ q he, ← hl]
  · simp only [supportedPullback, globalChartTest, indicator_of_notMem hp, zero_mul]

variable [CompactSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Density follows from the actual existing completion construction and
surjectivity of the actual smooth energy vectors, without a density callback. -/
theorem smooth_energy_embedding_denseRange : DenseRange (smoothEmbedding g e) := by
  have hsurj : Function.Surjective (smoothEnergyVector g e) := by
    intro u
    obtain ⟨f, hf⟩ := u.value.property
    refine ⟨f, ?_⟩
    apply EnergyVector.ext
    apply Subtype.ext
    exact hf
  exact UniformSpace.Completion.denseRange_coe.comp hsurj.denseRange
    (UniformSpace.Completion.toComplL : EnergyVector (actualOperator g e) →L[ℝ]
      energyHilbert g e).continuous

/-- The same actual completed energy element has an actual smooth energy
approximating sequence, derived from the preceding proved density theorem. -/
theorem exists_smooth_energy_approximation (U : energyHilbert g e) :
    ∃ f : ℕ → scalarAlgebra (E := E) (M := M),
      Tendsto (fun k => smoothEmbedding g e (f k)) atTop (𝓝 U) := by
  obtain ⟨v, hvr, hv⟩ := mem_closure_iff_seq_limit.mp ((smooth_energy_embedding_denseRange g e) U)
  choose f hf using hvr
  refine ⟨f, ?_⟩
  have heq : (fun k => smoothEmbedding g e (f k)) = v := funext hf
  rw [heq]
  exact hv

/-- Each actual completed readout of a smooth energy vector is the literal
coordinate value/derivative jet, with the original Haar AE meaning. -/
theorem readout_smooth_embedding_ae
    (a : M) (η : (Fin n → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ basisChartTarget e a)
    (j : Option (Fin n)) (f : scalarAlgebra (E := E) (M := M)) :
    (readout g e a η hη hcη hsη j (smoothEmbedding g e f) : (Fin n → ℝ) → ℝ)
      =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar] jet e a η j f := by
  rw [readout_on_smooth]
  have hr := smooth_scalar_raw_contDiff e a η hη hsη f
  have hc : HasCompactSupport (raw e a η f) := hcη.mul_right
  have hm : MemLp (jet e a η j f) 2 (Pi.basisFun ℝ (Fin n)).addHaar := by
    cases j with
    | none => exact hr.continuous.memLp_of_hasCompactSupport hc
    | some i => exact ((hr.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (Pi.single i 1))
  exact hm.coeFn_toLp

/-- Actual chart localization of a smooth energy readout has the literal
weighted jet representative under the actual normalized manifold volume. -/
theorem localized_readout_smooth_embedding_ae
    (a : M) (η : (Fin n → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ basisChartTarget e a)
    (τ : (Fin n → ℝ) → ℝ) (hτ : Continuous τ)
    (hcτ : HasCompactSupport τ) (hsτ : tsupport τ ⊆ basisChartTarget e a)
    (j : Option (Fin n)) (f : scalarAlgebra (E := E) (M := M)) :
    (cutoffL2CLM g e a τ hτ hcτ hsτ
      (readout g e a η hη hcη hsη j (smoothEmbedding g e f)) : M → ℝ)
      =ᵐ[normalizedChartVolume g e] supportedPullback e a (fun q => τ q * jet e a η j f q) := by
  let G := basisCoordinateMetric g e a
  have hAC : NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts.metricCoordinateMeasure
      G (basisChartTarget e a) ≪ (Pi.basisFun ℝ (Fin n)).addHaar :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have he : (fun q => τ q * readout g e a η hη hcη hsη j (smoothEmbedding g e f) q)
      =ᵐ[NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts.metricCoordinateMeasure
        G (basisChartTarget e a)] (fun q => τ q * jet e a η j f q) := by
    filter_upwards [hAC.ae_le (readout_smooth_embedding_ae g e a η hη hcη hsη j f)] with q hq
    exact congrArg (fun t : ℝ => τ q * t) hq
  exact (cutoffL2_ae g e a τ hτ hcτ hsτ
    (readout g e a η hη hcη hsη j (smoothEmbedding g e f))).trans
    (supportedPullback_congr_of_coordinate_ae g e a he)

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
private theorem coe_sum {J : Type*} [DecidableEq J]
    (t : Finset J) (v : J → Lp ℝ 2 (normalizedChartVolume g e)) :
    (↑(∑ i ∈ t, v i) : M → ℝ) =ᵐ[normalizedChartVolume g e]
      fun p => ∑ i ∈ t, v i p := by
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using!
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := normalizedChartVolume g e))
  | @insert i t hi ih =>
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ t, v j), ih] with p hp ht
    simpa only [Finset.sum_insert hi, Pi.add_apply, ht] using hp

/-- The actual lower-order completed-energy map on a smooth vector is the
literal Laplacian product residual, in the actual normalized manifold L2 law. -/
theorem cutoffLowerOrder_smooth_residual_ae
    (a : M) (σ η : (Fin n → ℝ) → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hcσ : HasCompactSupport σ)
    (hsσ : tsupport σ ⊆ basisChartTarget e a)
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ basisChartTarget e a)
    (f : scalarAlgebra (E := E) (M := M)) :
    (cutoffLowerOrderCLM g e a σ η hσ hcσ hsσ hη hcη hsη (smoothEmbedding g e f) : M → ℝ)
      =ᵐ[normalizedChartVolume g e] supportedPullback e a
        (fun q => metricLaplacian (basisCoordinateMetric g e a) (σ * raw e a η f) q -
          σ q * metricLaplacian (basisCoordinateMetric g e a) (raw e a η f) q) := by
  classical
  let G := basisCoordinateMetric g e a
  let U := smoothEmbedding g e f
  let C := crossCoefficientLocalization g e a σ hσ hcσ hsσ
  let L := laplacianCoefficientLocalization g e a σ hσ hcσ hsσ
  let V := fun j => readout g e a η hη hcη hsη (some j) U
  let W := readout g e a η hη hcη hsη none U
  have hCr (j : Fin n) := metric_cross_coefficient_regular G (basisChartTarget e a)
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (basisCoordinateMetric_posDef g e a) σ hσ hcσ hsσ j
  have hLr := metric_laplacian_cutoff_regular G (basisChartTarget e a)
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (basisCoordinateMetric_posDef g e a) σ hσ hcσ hsσ
  have hCs (j : Fin n) : (C j (V j) : M → ℝ) =ᵐ[normalizedChartVolume g e]
      supportedPullback e a (fun q => metricCrossCoefficient G σ j q *
        fderiv ℝ (raw e a η f) q (Pi.single j 1)) :=
    localized_readout_smooth_embedding_ae g e a η hη hcη hsη
      (metricCrossCoefficient G σ j) (hCr j).1.continuous (hCr j).2.1
      ((hCr j).2.2.trans hsσ) (some j) f
  have hLs : (L W : M → ℝ) =ᵐ[normalizedChartVolume g e]
      supportedPullback e a (fun q => metricLaplacian G σ q * raw e a η f q) :=
    localized_readout_smooth_embedding_ae g e a η hη hcη hsη
      (metricLaplacian G σ) hLr.1.continuous hLr.2.1 (hLr.2.2.trans hsσ) none f
  have he : cutoffLowerOrderCLM g e a σ η hσ hcσ hsσ hη hcη hsη U =
      (∑ j, C j (V j)) + L W := by
    simp only [cutoffLowerOrderCLM, add_apply,
      sum_apply, ContinuousLinearMap.comp_apply]
    rfl
  rw [he]
  filter_upwards [Lp.coeFn_add (∑ j, C j (V j)) (L W),
    coe_sum g e Finset.univ (fun j => C j (V j)), ae_all_iff.mpr hCs, hLs]
      with p hp hs hc hl
  simp only [Pi.add_apply] at hp
  rw [hp, hs, hl]
  by_cases hpchart : p ∈ (chartAt E a).source
  · simp only [supportedPullback, indicator_of_mem hpchart, Function.comp_apply] at hc ⊢
    simp_rw [hc]
    have hq : chartCoordinates e a p ∈ basisChartTarget e a := by
      change e.equivFunL.symm (chartCoordinates e a p) ∈ (chartAt E a).target
      simpa only [chartCoordinates, piecewise_eq_of_mem _ _ _ hpchart,
        e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hpchart
    have hm := metricLaplacian_mul G (basisChartTarget e a) (basisChartTarget_isOpen e a)
      (basisCoordinateMetric_contDiffOn g e a) (basisCoordinateMetric_posDef g e a)
      σ (raw e a η f) hσ (smooth_scalar_raw_contDiff e a η hη hsη f) (chartCoordinates e a p) hq
    rw [← differential_metricGradient_cross, hm]
    ring
  · have hc0 (j : Fin n) : C j (V j) p = 0 := by
      simpa only [supportedPullback, indicator_of_notMem hpchart] using hc j
    simp only [supportedPullback, indicator_of_notMem hpchart, hc0,
      Finset.sum_const_zero, zero_add]

/-- On a smooth energy vector the actual lower-order cutoff map is the
actual GLOBAL Laplacian product residual, with a true outer-one germ. -/
theorem cutoffLowerOrder_smooth_global_residual_ae
    (a : M) (σ η : (Fin n → ℝ) → ℝ)
    (hσ : ContDiff ℝ ∞ σ) (hcσ : HasCompactSupport σ)
    (hsσ : tsupport σ ⊆ basisChartTarget e a)
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ basisChartTarget e a)
    (hone : ∀ q ∈ tsupport σ, η =ᶠ[𝓝 q] 1)
    (f : scalarAlgebra (E := E) (M := M)) :
    (cutoffLowerOrderCLM g e a σ η hσ hcσ hsσ hη hcη hsη (smoothEmbedding g e f) : M → ℝ)
      =ᵐ[normalizedChartVolume g e] (fun p =>
        globalLaplacian g ((globalChartTest e a σ) * (f : M → ℝ)) p -
          globalChartTest e a σ p * globalLaplacian g (f : M → ℝ) p) := by
  apply (cutoffLowerOrder_smooth_residual_ae g e a σ η hσ hcσ hsσ hη hcη hsη f).trans
  apply Eventually.of_forall
  intro p
  have hraw := smooth_scalar_raw_contDiff e a η hη hsη f
  have hprod : HasCompactSupport (σ * raw e a η f) := hcσ.mul_right
  have hsprod : tsupport (σ * raw e a η f) ⊆ basisChartTarget e a :=
    tsupport_mul_subset_left.trans hsσ
  have hl := globalChartTest_laplacian g e a (σ * raw e a η f) (hσ.mul hraw) hprod hsprod p
  rw [globalChartTest_raw_product e a σ η hone f] at hl
  have hmain := congrFun (principal_raw_laplacian_pullback g e a σ η hone f) p
  by_cases hp : p ∈ (chartAt E a).source
  · simp only [supportedPullback, indicator_of_mem hp, Function.comp_apply] at hl hmain ⊢
    rw [← hl, hmain]
  · simp only [supportedPullback, indicator_of_notMem hp] at hl hmain ⊢
    rw [hl, ← hmain]
    ring

/-- The genuine finite chart partition viewed in the actual smooth scalar
algebra, with its existing smoothness proof. -/
def partitionScalar (C : EllipticChartCover (M := M) e) (i : Fin C.count) :
    scalarAlgebra (E := E) (M := M) :=
  ⟨⟨fun p => partition e C i p, (partition e C i).contMDiff.continuous⟩,
    (partition e C i).contMDiff⟩

omit [Nonempty M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The actual finite smooth scalars sum to the actual constant one. -/
theorem partitionScalar_sum (C : EllipticChartCover (M := M) e) :
    (∑ i : Fin C.count, partitionScalar e C i) = 1 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro p
  simpa [partitionScalar] using partition_sum_eq_one e C p

omit [Nonempty M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The literal compact coordinate cutoff globalizes to the SAME original
partition function, including the zero extension off the actual chart. -/
theorem globalChartTest_coordinateCutoff (C : EllipticChartCover (M := M) e)
    (i : Fin C.count) : globalChartTest e (C.center i) (coordinateCutoff e C i) = partition e C i := by
  classical
  funext p
  by_cases hp : p ∈ (chartAt E (C.center i)).source
  · have hq : e.equivFunL ((chartAt E (C.center i)) p) ∈ basisChartTarget e (C.center i) := by
      change e.equivFunL.symm (e.equivFunL ((chartAt E (C.center i)) p)) ∈
        (chartAt E (C.center i)).target
      simpa only [e.equivFunL.symm_apply_apply] using (chartAt E (C.center i)).map_source hp
    simp only [globalChartTest, indicator_of_mem hp, coordinateCutoff, indicator_of_mem hq,
      basisInverseChart, Function.comp_apply, e.equivFunL.symm_apply_apply,
      (chartAt E (C.center i)).left_inv hp]
  · have hz : partition e C i p = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hp (partition_subordinate e C i h).1)
    simp only [globalChartTest, indicator_of_notMem hp, hz]

omit [Nonempty M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Linearity of the actual smooth Laplacian and the actual partition of one
prove exact finite cancellation before any completion or limiting argument. -/
theorem partition_product_laplacian_sum (C : EllipticChartCover (M := M) e)
    (f : scalarAlgebra (E := E) (M := M)) (p : M) :
    (∑ i : Fin C.count, globalLaplacian g
      ((fun q => partition e C i q) * (f : M → ℝ)) p) = globalLaplacian g (f : M → ℝ) p := by
  have he : (∑ i : Fin C.count, partitionScalar e C i * f) = f := by
    rw [← Finset.sum_mul, partitionScalar_sum, one_mul]
  have hl : (∑ i : Fin C.count, smoothLaplacian g (partitionScalar e C i * f)) =
      smoothLaplacian g f := by
    rw [← map_sum, he]
  have hv := congrArg (fun h : scalarAlgebra (E := E) (M := M) => (h : M → ℝ) p) hl
  simpa [partitionScalar, smoothLaplacian_apply] using hv

/-- The actual finite sum of the actual bounded lower-order energy maps,
using the SAME fixed outer cutoffs as the interval-controlled mollifications. -/
def partitionLowerOrderCLM (C : EllipticChartCover (M := M) e) :
    energyHilbert g e →L[ℝ] Lp ℝ 2 (normalizedChartVolume g e) :=
  ∑ i : Fin C.count, cutoffLowerOrderCLM g e (C.center i)
    (coordinateCutoff e C i) (RiemannianBoundedGraphMollification.outerCutoff e C i)
    (coordinateCutoff_contDiff_compact e C i).1 (coordinateCutoff_contDiff_compact e C i).2
    (coordinateCutoff_support e C i).2
    (RiemannianBoundedGraphMollification.outerCutoff_data e C i).1
    (RiemannianBoundedGraphMollification.outerCutoff_data e C i).2.1
    (RiemannianBoundedGraphMollification.outerCutoff_data e C i).2.2.1

/-- The actual finite lower-order operator vanishes on each actual smooth
energy embedding by the exact global Laplacian partition residual sum. -/
theorem partitionLowerOrder_on_smooth_zero (C : EllipticChartCover (M := M) e)
    (f : scalarAlgebra (E := E) (M := M)) :
    partitionLowerOrderCLM g e C (smoothEmbedding g e f) = 0 := by
  let U := smoothEmbedding g e f
  let L := fun i : Fin C.count => cutoffLowerOrderCLM g e (C.center i)
    (coordinateCutoff e C i) (RiemannianBoundedGraphMollification.outerCutoff e C i)
    (coordinateCutoff_contDiff_compact e C i).1 (coordinateCutoff_contDiff_compact e C i).2
    (coordinateCutoff_support e C i).2
    (RiemannianBoundedGraphMollification.outerCutoff_data e C i).1
    (RiemannianBoundedGraphMollification.outerCutoff_data e C i).2.1
    (RiemannianBoundedGraphMollification.outerCutoff_data e C i).2.2.1
  have hr (i : Fin C.count) : (L i U : M → ℝ) =ᵐ[normalizedChartVolume g e]
      (fun p => globalLaplacian g ((fun q => partition e C i q) * (f : M → ℝ)) p -
        partition e C i p * globalLaplacian g (f : M → ℝ) p) := by
    have h := cutoffLowerOrder_smooth_global_residual_ae g e (C.center i)
      (coordinateCutoff e C i) (RiemannianBoundedGraphMollification.outerCutoff e C i)
      (coordinateCutoff_contDiff_compact e C i).1 (coordinateCutoff_contDiff_compact e C i).2
      (coordinateCutoff_support e C i).2
      (RiemannianBoundedGraphMollification.outerCutoff_data e C i).1
      (RiemannianBoundedGraphMollification.outerCutoff_data e C i).2.1
      (RiemannianBoundedGraphMollification.outerCutoff_data e C i).2.2.1
      (RiemannianBoundedGraphMollification.outerCutoff_data e C i).2.2.2.2 f
    simpa only [globalChartTest_coordinateCutoff] using h
  have he : partitionLowerOrderCLM g e C U = ∑ i, L i U := by
    simp only [partitionLowerOrderCLM, sum_apply]
    rfl
  rw [he]
  apply Lp.ext
  filter_upwards [coe_sum g e Finset.univ (fun i => L i U), ae_all_iff.mpr hr,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := normalizedChartVolume g e)] with p hs hr hz
  rw [hs, hz]
  simp_rw [hr]
  rw [Finset.sum_sub_distrib, partition_product_laplacian_sum,
    ← Finset.sum_mul, partition_sum_eq_one, one_mul, sub_self]
  rfl

/-- Actual smooth energy density extends the proved finite cancellation
to every element of the EXISTING completed energy space. -/
theorem partitionLowerOrder_zero (C : EllipticChartCover (M := M) e) (U : energyHilbert g e) :
    partitionLowerOrderCLM g e C U = 0 := by
  refine (smooth_energy_embedding_denseRange g e).induction_on U
    (isClosed_eq (partitionLowerOrderCLM g e C).continuous continuous_const) ?_
  intro f
  exact partitionLowerOrder_on_smooth_zero g e C f

end NumStability.Geometry.Manifold.RiemannianPartitionLaplacianCancellation
