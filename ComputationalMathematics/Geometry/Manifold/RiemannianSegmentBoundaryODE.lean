import ComputationalMathematics.Geometry.Manifold.RiemannianSegmentBoundaryMomentum
import ComputationalMathematics.Analysis.Calculus.LipschitzCurvePrimitiveExtension
import ComputationalMathematics.Geometry.Manifold.RiemannianGeodesicMomentumField
import ComputationalMathematics.Geometry.Manifold.RiemannianGeodesicSmoothCurve

/-!
# Actual coupled ODE on closed one-sided endpoint intervals

Actual boundary momentum constructs endpoint values, not an assumed limit.
Actual continuous inverse velocity and the genuine primitive extension give
a global C1 auxiliary position equal to the segment coordinates on the
closed interval. The actual continuous coupled force is extended by projIcc;
its true primitive gives a global C1 auxiliary momentum equal to the actual
AC representative on that interval. Force equality is only needed a.e.
inside; no ordinary derivative of the original clipped curve at an endpoint
is asserted. The auxiliary pair satisfies the actual coupled ODE at EVERY
closed-interval point. Actual smooth-field bootstrap and inverse-chart
recovery then give smoothness on the closed one-sided interval. A genuine
open smooth extension via local Picard uniqueness is the subsequent step.
Original finite Pi/model/tangent norms, empty indices and coincident points
are retained. No momentum-limit, ODE, extension or regularity callback.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory Function
open scoped Topology Manifold ContDiff ENNReal NNReal Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianSegmentBoundaryODE

open BasisChartCoordinates BasisChartDifferentialTransport
open RiemannianMetricSegmentAEDerivative RiemannianSegmentCoordinateMomentum
open RiemannianSegmentC1Coordinates RiemannianGeodesicMomentumField
open RiemannianSegmentBoundaryMomentum
open NumStability.Analysis.Calculus.LipschitzCurvePrimitiveExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Actual endpoint data and actual closed-interval coupled ODE, with genuine
global C1 auxiliary curves. Ordinary clipped endpoint derivatives are not
premises or conclusions. -/
theorem exists_endpoint_coupled_orbit (e : Module.Basis ι ℝ E)
    (x y : M) (t₀ : ℝ) (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    ∃ (l r : ℝ) (Qext pext : ℝ → (ι → ℝ)),
      0 ≤ l ∧ r ≤ 1 ∧ l < r ∧ (l = t₀ ∨ r = t₀) ∧
      ContDiff ℝ 1 (fun t => (Qext t, pext t)) ∧
      (∀ t ∈ Icc l r, Qext t ∈ basisChartTarget e (segmentCurve g x y t₀)) ∧
      (∀ t ∈ Icc l r, basisInverseChart e (segmentCurve g x y t₀) (Qext t) = segmentCurve g x y t) ∧
      (∀ t ∈ Icc l r, HasDerivAt (fun s => (Qext s, pext s))
        (momentumField g e (segmentCurve g x y t₀) (Qext t, pext t)) t) ∧
      ContDiffOn ℝ ∞ (fun t => (Qext t, pext t)) (Icc l r) ∧
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ (segmentCurve g x y) (Icc l r) := by
  classical
  obtain ⟨U, Q, K, δ, hU, htU, hQ, hδ, hBT, hrecover, hMom⟩ :=
    exists_boundary_absolutelyContinuous_momentum g e x y t₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds htU)
  let τ : ℝ := min ε 1 / 2
  have hτ : 0 < τ := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have hτε : τ < ε := by
    have := min_le_left ε 1
    dsimp [τ]
    linarith [lt_min hε zero_lt_one]
  have hτ1 : τ < 1 := by
    have := min_le_right ε 1
    dsimp [τ]
    linarith [lt_min hε zero_lt_one]
  have hinterval : ∃ l r : ℝ, 0 ≤ l ∧ r ≤ 1 ∧ l < r ∧
      (l = t₀ ∨ r = t₀) ∧ Icc l r ⊆ U := by
    rcases ht₀ with rfl | rfl
    · refine ⟨0, τ, le_rfl, hτ1.le, hτ, Or.inl rfl, ?_⟩
      intro t ht
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      apply abs_lt.mpr
      constructor <;> linarith [ht.1, ht.2]
    · refine ⟨1 - τ, 1, ?_, le_rfl, ?_, Or.inr rfl, ?_⟩
      · linarith
      · linarith
      · intro t ht
        apply hball
        rw [Metric.mem_ball, Real.dist_eq]
        apply abs_lt.mpr
        constructor <;> linarith [ht.1, ht.2]
  obtain ⟨l, r, hl0, hr1, hlr, hend, hsub⟩ := hinterval
  have hfull : Icc l r ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨hl0.trans ht.1, ht.2.trans hr1⟩
  let a := segmentCurve g x y t₀
  let F : ℝ → (ι → ℝ) := fun t i => coordinateForce g e a Q t i
  have hc : ∀ i : ι, ∃ c : ℝ,
      (∀ᵐ t, t ∈ Ioo l r → coordinateMomentum g e a Q t i = c + ∫ s in l..t, F s i) ∧
      AbsolutelyContinuousOnInterval (fun t => c + ∫ s in l..t, F s i) l r := by
    intro i
    obtain ⟨c, he, hAC, _⟩ := (hMom l r hlr.le hsub hfull i).2.2.2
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
  obtain ⟨Qext, hQextC1, hQeq, hdQext⟩ :=
    exists_C1_primitive_extension Q V K hQ l r hlr.le hV hAE
  let W : ℝ → (ι → ℝ) := fun t => (momentumField g e a (α t)).2
  have hαc : ContinuousOn α (Icc l r) := hQ.continuous.continuousOn.prodMk hp
  have hαmap : MapsTo α (Icc l r) (basisChartTarget e a ×ˢ (univ : Set (ι → ℝ))) :=
    fun t ht => ⟨hmap ht, mem_univ _⟩
  have hW : ContinuousOn W (Icc l r) :=
    continuous_snd.comp_continuousOn ((momentumField_contDiffOn g e a).continuousOn.comp hαc hαmap)
  let H : ℝ → (ι → ℝ) := fun t => W (projIcc l r hlr.le t)
  have hH : Continuous H := by
    change Continuous ((Icc l r).domRestrict W ∘ projIcc l r hlr.le)
    exact hW.domRestrict.comp continuous_projIcc
  let pext : ℝ → (ι → ℝ) := fun t i => c i + ∫ s in l..t, H s i
  have hdp (t : ℝ) : HasDerivAt pext (H t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi : Continuous (fun s => H s i) := (continuous_apply i).comp hH
    have hd := intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable l t)
      (hi.stronglyMeasurableAtFilter volume (𝓝 t)) hi.continuousAt
    exact hd.const_add (c i)
  have hpC1 : ContDiff ℝ 1 pext := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hdp t).differentiableAt, ?_⟩
    have he : deriv pext = H := funext fun t => (hdp t).deriv
    rw [he]
    exact hH
  have hforceAE : ∀ᵐ s, s ∈ Ioo l r → F s = W s := by
    filter_upwards [hAE] with s hs hmem
    ext i
    change coordinateForce g e a Q s i = kineticForce g e a (Q s) (V s) i
    unfold coordinateForce
    rw [hs hmem]
    rfl
  have hneL : ∀ᵐ s : ℝ, s ≠ l := by simp [ae_iff, measure_singleton]
  have hneR : ∀ᵐ s : ℝ, s ≠ r := by simp [ae_iff, measure_singleton]
  have hpeq : EqOn pext p (Icc l r) := by
    intro t ht
    ext i
    have he : (∫ s in l..t, H s i) = ∫ s in l..t, F s i := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hforceAE, hneL, hneR] with s hs hsl hsr hmem
      have hscc : s ∈ Icc l r := by
        have hst : s ∈ Icc l t := by
          simpa only [uIcc_of_le ht.1] using (uIoc_subset_uIcc hmem)
        exact ⟨hst.1, hst.2.trans ht.2⟩
      have hsopen : s ∈ Ioo l r :=
        ⟨lt_of_le_of_ne hscc.1 (Ne.symm hsl), lt_of_le_of_ne hscc.2 hsr⟩
      have hval : H s = W s := by simp only [H, projIcc_of_mem hlr.le hscc]
      rw [congrFun hval i]
      exact (congrFun (hs hsopen) i).symm
    change c i + (∫ s in l..t, H s i) = c i + (∫ s in l..t, F s i)
    rw [he]
  let β : ℝ → (ι → ℝ) × (ι → ℝ) := fun t => (Qext t, pext t)
  have hβC1 : ContDiff ℝ 1 β := hQextC1.prodMk hpC1
  have hβeq (t : ℝ) (ht : t ∈ Icc l r) : β t = α t := Prod.ext (hQeq ht) (hpeq ht)
  have hβmap (t : ℝ) (ht : t ∈ Icc l r) : (β t).1 ∈ basisChartTarget e a := by
    rw [hβeq t ht]
    exact hmap ht
  have hODE (t : ℝ) (ht : t ∈ Icc l r) : HasDerivAt β (momentumField g e a (β t)) t := by
    have hHval : H t = W t := by simp only [H, projIcc_of_mem hlr.le ht]
    have hval : momentumField g e a (β t) = (V t, H t) := by
      rw [hβeq t ht]
      change (momentumVelocity g e a (Q t) (p t), W t) = (V t, H t)
      rw [hHval]
      rfl
    rw [hval]
    exact (hdQext t ht).prodMk (hdp t)
  have htimeField : ContDiffOn ℝ ∞
      (Function.uncurry (fun (_ : ℝ) z => momentumField g e a z))
      (Icc l r ×ˢ (basisChartTarget e a ×ˢ (univ : Set (ι → ℝ)))) :=
    (momentumField_contDiffOn g e a).comp contDiffOn_snd (fun _ hz => hz.2)
  have hSmooth : ContDiffOn ℝ ∞ β (Icc l r) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := (⊤ : ℕ∞)) htimeField
      (fun t ht => (hODE t ht).hasDerivWithinAt) (fun t ht => ⟨hβmap t ht, mem_univ _⟩)
  have hLift := RiemannianGeodesicSmoothCurve.liftedCurve_contMDiffOn e a β (Icc l r) hSmooth hβmap
  have hRecover (t : ℝ) (ht : t ∈ Icc l r) :
      basisInverseChart e a (Qext t) = segmentCurve g x y t := by
    rw [hQeq ht]
    exact (hrecover t (hsub ht)).2
  have hActual : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ (segmentCurve g x y) (Icc l r) := by
    apply hLift.congr
    intro t ht
    exact (hRecover t ht).symm
  exact ⟨l, r, Qext, pext, hl0, hr1, hlr, hend, hβC1, hβmap, hRecover, hODE, hSmooth, hActual⟩

end NumStability.Geometry.Manifold.RiemannianSegmentBoundaryODE
