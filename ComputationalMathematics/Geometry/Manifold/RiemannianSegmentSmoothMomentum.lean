import ComputationalMathematics.Geometry.Manifold.RiemannianGeodesicMomentumField
import ComputationalMathematics.Geometry.Manifold.RiemannianGeodesicSmoothCurve

/-!
# Actual strong coupled ODE and smoothness of the interior metric segment

The actual momentum producer supplies its genuine coordinate extension,
chart target and AC momentum. Actual inverse recovery and the original
Lipschitz FTC give a pointwise continuous coordinate velocity. The actual
kinetic force is therefore continuous on the interior interval. Genuine
FTC differentiates the original force-integral momentum representative at
every interior time, deriving the actual coupled position--momentum ODE.
The actual metric-derived smooth coupled field and pinned ODE bootstrap
then give smoothness on a smaller closed interior interval. Genuine chart
target containment identifies its smooth inverse-chart lift with the
actual constructed metric segment. No solution/minimizer/regularity
callback or continuity of the original Q' is a premise. All finite original
models including zero are included. Smooth extensions through times 0/1
remain a separate obligation; the clipped curve is not globally smooth.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory Function
open scoped Topology Manifold ContDiff ENNReal NNReal Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianSegmentSmoothMomentum

open BasisChartCoordinates BasisChartDifferentialTransport
open RiemannianMetricSegmentAEDerivative RiemannianSegmentCoordinateMomentum
open RiemannianSegmentC1Coordinates RiemannianGeodesicMomentumField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/- Private proof reused verbatim from the checked C1-coordinate module;
not a new mathematical assertion. -/
omit [IsManifold (𝓘(ℝ, E)) ∞ M] [DecidableEq ι] in
private theorem hasDerivAt_of_lipschitz_ae_eq_continuous (Q V : ℝ → (ι → ℝ))
    (K : ℝ≥0) (hQ : LipschitzWith K Q) (l r : ℝ) (hlr : l < r)
    (hV : ContinuousOn V (Icc l r))
    (hAE : ∀ᵐ s, s ∈ Ioo l r → deriv Q s = V s) :
    ∀ t ∈ Ioo l r, HasDerivAt Q (V t) t := by
  have hneL : ∀ᵐ s : ℝ, s ≠ l := by simp [ae_iff, measure_singleton]
  have hneR : ∀ᵐ s : ℝ, s ≠ r := by simp [ae_iff, measure_singleton]
  have hderiv (i : ι) : ∀ᵐ s, deriv (fun u => Q u i) s = V s i ∨ s ∉ Ioo l r := by
    filter_upwards [hQ.ae_differentiableAt, hAE] with s hs hvs
    by_cases hmem : s ∈ Ioo l r
    · left
      have hcoord := (hasDerivAt_pi.mp hs.hasDerivAt) i
      exact hcoord.deriv.trans (congrFun (hvs hmem) i)
    · exact Or.inr hmem
  have hFTC (i : ι) (t : ℝ) (ht : t ∈ Icc l r) :
      Q t i = Q l i + ∫ s in l..t, V s i := by
    let A : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hac : AbsolutelyContinuousOnInterval (fun s => Q s i) l r := by
      change AbsolutelyContinuousOnInterval (A ∘ Q) l r
      exact (A.lipschitzWith.comp hQ).lipschitzOnWith.absolutelyContinuousOnInterval
    have hsub : uIcc l t ⊆ uIcc l r := by
      rw [uIcc_of_le ht.1, uIcc_of_le hlr.le]
      intro s hs
      exact ⟨hs.1, hs.2.trans ht.2⟩
    have hftc := (hac.mono hsub).integral_deriv_eq_sub
    have he : (∫ s in l..t, deriv (fun u => Q u i) s) = ∫ s in l..t, V s i := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hderiv i, hneL, hneR] with s hs hsl hsr hmem
      have hscc : s ∈ Icc l r := by
        have := hsub (uIoc_subset_uIcc hmem)
        simpa only [uIcc_of_le hlr.le] using this
      have hsopen : s ∈ Ioo l r :=
        ⟨lt_of_le_of_ne hscc.1 (Ne.symm hsl), lt_of_le_of_ne hscc.2 hsr⟩
      exact hs.elim id (fun h => (h hsopen).elim)
    rw [he] at hftc
    linarith
  intro t ht
  apply hasDerivAt_pi.mpr
  intro i
  have hVi : ContinuousOn (fun s => V s i) (Icc l r) := continuousOn_pi.mp hV i
  have hVit : ContinuousAt (fun s => V s i) t := hVi.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hi : IntervalIntegrable (fun s => V s i) volume l t :=
    ((hVi.intervalIntegrable_of_Icc hlr.le).mono_set (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hlr.le]
      intro s hs
      exact ⟨hs.1, hs.2.trans ht.2.le⟩))
  have hmeas : StronglyMeasurableAtFilter (fun s => V s i) (𝓝 t) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hVi.mono (fun s hs => ⟨hs.1.le, hs.2.le⟩)) t ht
  have hd := (intervalIntegral.integral_hasDerivAt_right hi hmeas hVit).const_add (Q l i)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact hFTC i s hs


variable [FiniteDimensional ℝ E] [T3Space M] [PreconnectedSpace M] [CompactSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- The actual metric segment, not an assumed ODE solution, gives a genuine
smooth coupled position--momentum orbit near every interior time, and its
actual inverse-chart lift is the actual segment. -/
theorem exists_smooth_local_momentum_orbit (e : Module.Basis ι ℝ E)
    (x y : M) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ (Q p : ℝ → (ι → ℝ)) (σ : ℝ), 0 < σ ∧
      Icc (t₀ - σ) (t₀ + σ) ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ t ∈ Icc (t₀ - σ) (t₀ + σ), Q t ∈ basisChartTarget e (segmentCurve g x y t₀)) ∧
      (∀ t ∈ Icc (t₀ - σ) (t₀ + σ),
        basisInverseChart e (segmentCurve g x y t₀) (Q t) = segmentCurve g x y t) ∧
      (∀ t ∈ Icc (t₀ - σ) (t₀ + σ),
        HasDerivAt (fun s => (Q s, p s))
          (momentumField g e (segmentCurve g x y t₀) (Q t, p t)) t) ∧
      ContDiffOn ℝ ∞ (fun t => (Q t, p t)) (Icc (t₀ - σ) (t₀ + σ)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ (segmentCurve g x y)
        (Icc (t₀ - σ) (t₀ + σ)) := by
  classical
  obtain ⟨U, Q, K, δ, hU, htU, hU01, hQ, hδ, hBT, hrecover, hMom⟩ :=
    exists_local_absolutelyContinuous_momentum g e x y t₀ ht₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds htU)
  let l := t₀ - ε / 2
  let r := t₀ + ε / 2
  have ht : t₀ ∈ Ioo l r := by dsimp [l, r]; constructor <;> linarith
  have hlr : l < r := ht.1.trans ht.2
  have hsub : Icc l r ⊆ U := by
    intro s hs
    apply hball
    have hb : |s - t₀| < ε := by
      apply abs_lt.mpr
      dsimp [l, r] at hs
      constructor <;> linarith [hs.1, hs.2]
    simpa only [Metric.mem_ball, Real.dist_eq] using hb
  let a := segmentCurve g x y t₀
  let F : ℝ → (ι → ℝ) := fun t i => coordinateForce g e a Q t i
  have hc : ∀ i : ι, ∃ c : ℝ,
      (∀ᵐ t, t ∈ Ioo l r → coordinateMomentum g e a Q t i = c + ∫ s in l..t, F s i) ∧
      AbsolutelyContinuousOnInterval (fun t => c + ∫ s in l..t, F s i) l r := by
    intro i
    obtain ⟨c, he, hAC, _⟩ := (hMom l r hlr.le hsub i).2.2.2
    exact ⟨c, he, hAC⟩
  choose c hce hcc using hc
  let p : ℝ → (ι → ℝ) := fun t i => c i + ∫ s in l..t, F s i
  let α : ℝ → (ι → ℝ) × (ι → ℝ) := fun t => (Q t, p t)
  have hp : ContinuousOn p (Icc l r) := continuousOn_pi.mpr fun i => by
    simpa only [uIcc_of_le hlr.le] using (hcc i).continuousOn
  have hpAE : ∀ᵐ t, ∀ i : ι, t ∈ Ioo l r → coordinateMomentum g e a Q t i = p t i :=
    ae_all_iff.mpr hce
  have hmap : MapsTo Q (Icc l r) (basisChartTarget e a) :=
    fun s hs => hBT (hrecover s (hsub hs)).1
  let V := recoveredVelocity g e a Q p
  have hV : ContinuousOn V (Icc l r) :=
    recoveredVelocity_continuousOn g e a Q p (Icc l r) hQ.continuous.continuousOn hp hmap
  have hAE : ∀ᵐ s, s ∈ Ioo l r → deriv Q s = V s := by
    filter_upwards [hpAE] with s hs hmem
    exact (recoveredVelocity_eq_deriv g e a Q p s (hmap ⟨hmem.1.le, hmem.2.le⟩)
      (fun i => hs i hmem)).symm
  have hdQ := hasDerivAt_of_lipschitz_ae_eq_continuous Q V K hQ l r hlr hV hAE
  have hα : ContinuousOn α (Ioo l r) :=
    (hQ.continuous.continuousOn.prodMk hp).mono (fun t ht => ⟨ht.1.le, ht.2.le⟩)
  have hαmap : MapsTo α (Ioo l r) (basisChartTarget e a ×ˢ (univ : Set (ι → ℝ))) :=
    fun t ht => ⟨hmap ⟨ht.1.le, ht.2.le⟩, mem_univ _⟩
  have hfieldCurve : ContinuousOn (fun t => momentumField g e a (α t)) (Ioo l r) :=
    (momentumField_contDiffOn g e a).continuousOn.comp hα hαmap
  have hforce (t : ℝ) (ht : t ∈ Ioo l r) : F t = (momentumField g e a (α t)).2 := by
    ext i
    change coordinateForce g e a Q t i = kineticForce g e a (Q t) (V t) i
    unfold coordinateForce
    rw [(hdQ t ht).deriv]
    rfl
  have hF : ContinuousOn F (Ioo l r) :=
    (continuous_snd.comp_continuousOn hfieldCurve).congr hforce
  have hdp (t : ℝ) (ht : t ∈ Ioo l r) :
      HasDerivAt p ((momentumField g e a (α t)).2) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have hFi : IntervalIntegrable (fun s => F s i) volume l r :=
      (hMom l r hlr.le hsub i).2.1
    have hFiLT : IntervalIntegrable (fun s => F s i) volume l t := hFi.mono_set (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hlr.le]
      intro s hs
      exact ⟨hs.1, hs.2.trans ht.2.le⟩)
    have hFic : ContinuousOn (fun s => F s i) (Ioo l r) := continuousOn_pi.mp hF i
    have hFc : ContinuousAt (fun s => F s i) t := hFic.continuousAt (isOpen_Ioo.mem_nhds ht)
    have hFm : StronglyMeasurableAtFilter (fun s => F s i) (𝓝 t) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hFic t ht
    have hd := (intervalIntegral.integral_hasDerivAt_right hFiLT hFm hFc).const_add (c i)
    simpa only [p, hforce t ht] using hd
  have hODE (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt α (momentumField g e a (α t)) t :=
    (hdQ t ht).prodMk (hdp t ht)
  let σ : ℝ := ε / 4
  have hσ : 0 < σ := by dsimp [σ]; linarith
  let J := Icc (t₀ - σ) (t₀ + σ)
  have hJW : J ⊆ Ioo l r := by
    intro t ht
    dsimp [J, l, r, σ] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  have hm : ∀ t ∈ J, (α t).1 ∈ basisChartTarget e a :=
    fun t ht => hmap ⟨(hJW ht).1.le, (hJW ht).2.le⟩
  have htimeField : ContDiffOn ℝ ∞
      (Function.uncurry (fun (_ : ℝ) z => momentumField g e a z))
      (J ×ˢ (basisChartTarget e a ×ˢ (univ : Set (ι → ℝ)))) :=
    (momentumField_contDiffOn g e a).comp contDiffOn_snd (fun _ hz => hz.2)
  have hSmooth : ContDiffOn ℝ ∞ α J :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := (⊤ : ℕ∞)) htimeField
      (fun t ht => (hODE t (hJW ht)).hasDerivWithinAt)
      (fun t ht => ⟨hm t ht, mem_univ _⟩)
  have hLift := RiemannianGeodesicSmoothCurve.liftedCurve_contMDiffOn e a α J hSmooth hm
  have hRecover (t : ℝ) (ht : t ∈ J) : basisInverseChart e a (Q t) = segmentCurve g x y t :=
    (hrecover t (hsub ⟨(hJW ht).1.le, (hJW ht).2.le⟩)).2
  have hActual : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ (segmentCurve g x y) J := by
    apply hLift.congr
    intro t ht
    exact (hRecover t ht).symm
  refine ⟨Q, p, σ, hσ, ?_, hm, hRecover, ?_, hSmooth, hActual⟩
  · exact fun t ht => hU01 (hsub ⟨(hJW ht).1.le, (hJW ht).2.le⟩)
  · exact fun t ht => hODE t (hJW ht)

end NumStability.Geometry.Manifold.RiemannianSegmentSmoothMomentum
