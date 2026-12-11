import ComputationalMathematics.Geometry.Manifold.RiemannianSegmentCoordinateMomentum
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Actual C1 coordinates of the constructed Riemannian metric segment

The actual AC momentum representatives give continuous
finite-coordinate functions. Actual positive Gram matrices reconstruct
velocity by one half of the actual inverse Gram applied to that momentum.
Inverse continuity is purely topological and entrywise; no matrix norm or
replacement Hilbert norm on the original Pi space is introduced. The actual
Lipschitz coordinate curve has this continuous derivative a.e. Its actual
scalar AC fundamental theorem identifies it with the primitive of the
continuous recovered velocity, giving a pointwise derivative and C1 on an
interior interval. Neither original Q' continuity, C1, nor an AC/regularity
profile is assumed. Every finite dimension including the empty basis is
retained. Strong EL, smoothness and endpoint extension remain subsequent.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory Function
open scoped Topology Manifold ContDiff ENNReal NNReal Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianSegmentC1Coordinates

open BasisChartCoordinates BasisChartDifferentialTransport
open RiemannianMetricSegmentAEDerivative RiemannianSegmentCoordinateMomentum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- Literal finite-coordinate recovery; all operations are scalar sums in
the original Pi carrier and its original norm. -/
def recoveredVelocity (e : Module.Basis ι ℝ E) (a : M)
    (Q p : ℝ → (ι → ℝ)) (t : ℝ) : ι → ℝ := fun i =>
  (1 / 2 : ℝ) * ∑ j, (basisCoordinateMetric g e a (Q t))⁻¹ i j * p t j

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
private theorem metricEntry_contDiffOn (e : Module.Basis ι ℝ E) (a : M) (i j : ι) :
    ContDiffOn ℝ ∞ (fun z => basisCoordinateMetric g e a z i j) (basisChartTarget e a) := by
  have hm := MetricChartDensity.metricChartGram_entry_contMDiffOn g e a i j
  have hi : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (chartAt E a).symm (chartAt E a).target := contMDiffOn_chart_symm (I := 𝓘(ℝ, E))
  have heSmooth : ContDiff ℝ ∞ (e.equivFunL.symm : (ι → ℝ) → E) := e.equivFunL.symm.contDiff
  have he : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := heSmooth.contMDiff.contMDiffOn
  exact (hm.comp (hi.comp he (fun z hz => hz))
    (fun z hz => (chartAt E a).map_target hz)).contDiffOn

/-- Actual inverse entries are continuous by the pinned topological inverse
theorem. This theorem has no matrix-norm or whole-matrix differentiability
premise or instance. -/
theorem inverseGram_entry_continuousOn (e : Module.Basis ι ℝ E) (a : M) (i j : ι) :
    ContinuousOn (fun z => (basisCoordinateMetric g e a z)⁻¹ i j) (basisChartTarget e a) := by
  have hG : ContinuousOn (basisCoordinateMetric g e a) (basisChartTarget e a) :=
    continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun l =>
      (metricEntry_contDiffOn g e a k l).continuousOn
  intro z hz
  have hGc : ContinuousAt (basisCoordinateMetric g e a) z :=
    hG.continuousAt ((basisChartTarget_isOpen e a).mem_nhds hz)
  have hreal : ContinuousAt (Ring.inverse : ℝ → ℝ) (basisCoordinateMetric g e a z).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (basisCoordinateMetric_posDef g e a z hz).det_pos.ne'
  have hInv := (continuousAt_matrix_inv (basisCoordinateMetric g e a z) hreal).comp hGc
  exact ((continuous_apply j).continuousAt.comp
    ((continuous_apply i).continuousAt.comp hInv)).continuousWithinAt

omit [DecidableEq ι] in
/-- The actual symmetric Gram gives the normalization P=2GQ'. -/
theorem coordinateMomentum_eq_twice_metric_image (e : Module.Basis ι ℝ E) (a : M)
    (Q : ℝ → (ι → ℝ)) (t : ℝ) (ht : Q t ∈ basisChartTarget e a) (i : ι) :
    coordinateMomentum g e a Q t i =
      2 * (basisCoordinateMetric g e a (Q t) *ᵥ deriv Q t) i := by
  have hs (j : ι) : basisCoordinateMetric g e a (Q t) j i =
      basisCoordinateMetric g e a (Q t) i j := by
    simpa only [star_trivial] using
      (basisCoordinateMetric_posDef g e a (Q t) ht).isHermitian.apply i j
  have hcol : (∑ j, deriv Q t j * basisCoordinateMetric g e a (Q t) j i) =
      ∑ j, basisCoordinateMetric g e a (Q t) i j * deriv Q t j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j]
    ring
  unfold coordinateMomentum
  rw [hcol]
  simp only [Matrix.mulVec, dotProduct]
  ring

/-- Algebraic inverse recovery identifies the original ordinary derivative
wherever the actual momentum representative agrees with it. -/
theorem recoveredVelocity_eq_deriv (e : Module.Basis ι ℝ E) (a : M)
    (Q p : ℝ → (ι → ℝ)) (t : ℝ) (ht : Q t ∈ basisChartTarget e a)
    (hp : ∀ i, coordinateMomentum g e a Q t i = p t i) :
    recoveredVelocity g e a Q p t = deriv Q t := by
  have hpe : p t = (2 : ℝ) • (basisCoordinateMetric g e a (Q t) *ᵥ deriv Q t) := by
    ext i
    rw [← hp i, coordinateMomentum_eq_twice_metric_image g e a Q t ht i]
    rfl
  change (1 / 2 : ℝ) • ((basisCoordinateMetric g e a (Q t))⁻¹ *ᵥ p t) = deriv Q t
  rw [hpe, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (basisCoordinateMetric_posDef g e a (Q t) ht).det_pos.ne'), Matrix.one_mulVec]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Actual entrywise inverse continuity and actual continuous momentum
produce a continuous velocity in the unchanged original Pi space. -/
theorem recoveredVelocity_continuousOn (e : Module.Basis ι ℝ E) (a : M)
    (Q p : ℝ → (ι → ℝ)) (S : Set ℝ) (hQ : ContinuousOn Q S)
    (hp : ContinuousOn p S) (hmap : MapsTo Q S (basisChartTarget e a)) :
    ContinuousOn (recoveredVelocity g e a Q p) S := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_const.mul
  apply continuousOn_finsetSum Finset.univ
  intro j _
  exact ((inverseGram_entry_continuousOn g e a i j).comp hQ hmap).mul
    (continuousOn_pi.mp hp j)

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
/-- Actual momentum, inverse Gram and the actual original Lipschitz FTC
derive C1 coordinates near every interior segment time. -/
theorem exists_local_C1_coordinates (e : Module.Basis ι ℝ E)
    (x y : M) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ (W : Set ℝ) (Q V : ℝ → (ι → ℝ)) (K : ℝ≥0),
      IsOpen W ∧ t₀ ∈ W ∧ W ⊆ Ioo (0 : ℝ) 1 ∧ LipschitzWith K Q ∧
      (∀ s ∈ W, basisInverseChart e (segmentCurve g x y t₀) (Q s) = segmentCurve g x y s) ∧
      ContinuousOn V W ∧ (∀ s ∈ W, HasDerivAt Q (V s) s) ∧ ContDiffOn ℝ 1 Q W := by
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
  have hc : ∀ i : ι, ∃ c : ℝ,
      (∀ᵐ t, t ∈ Ioo l r → coordinateMomentum g e a Q t i =
        c + ∫ s in l..t, coordinateForce g e a Q s i) ∧
      AbsolutelyContinuousOnInterval
        (fun t => c + ∫ s in l..t, coordinateForce g e a Q s i) l r := by
    intro i
    obtain ⟨c, he, hAC, _⟩ := (hMom l r hlr.le hsub i).2.2.2
    exact ⟨c, he, hAC⟩
  choose c hce hcc using hc
  let p : ℝ → (ι → ℝ) := fun t i => c i + ∫ s in l..t, coordinateForce g e a Q s i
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
  have hd := hasDerivAt_of_lipschitz_ae_eq_continuous Q V K hQ l r hlr hV hAE
  have hVopen : ContinuousOn V (Ioo l r) := hV.mono (fun s hs => ⟨hs.1.le, hs.2.le⟩)
  have hD : ContinuousOn (deriv Q) (Ioo l r) := hVopen.congr fun s hs => (hd s hs).deriv
  have hC1 : ContDiffOn ℝ 1 Q (Ioo l r) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    simpa only [contDiffOn_zero] using hD
  refine ⟨Ioo l r, Q, V, K, isOpen_Ioo, ht, ?_, hQ, ?_, hVopen, hd, hC1⟩
  · exact fun s hs => hU01 (hsub ⟨hs.1.le, hs.2.le⟩)
  · exact fun s hs => (hrecover s (hsub ⟨hs.1.le, hs.2.le⟩)).2

end NumStability.Geometry.Manifold.RiemannianSegmentC1Coordinates
