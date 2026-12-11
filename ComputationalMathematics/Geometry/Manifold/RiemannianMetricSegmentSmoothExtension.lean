import ComputationalMathematics.Geometry.Manifold.RiemannianSegmentBoundaryODE
import ComputationalMathematics.Analysis.ODE.SmoothArcExtension
import ComputationalMathematics.Geometry.Manifold.RiemannianSegmentSmoothMomentum

/-!
# Genuine smooth extensions of the actual Riemannian metric segment

Actual boundary momentum constructs actual endpoint coupled data and global
C1 auxiliary arcs satisfying the actual metric-derived field on one-sided
closed intervals. The genuine Picard/Gronwall endpoint producer, with every
analytic hypothesis discharged by those actual data, yields a smooth local
extension across each endpoint. True chart-target containment identifies its
inverse-chart lift with the actual metric segment on the closed overlap.
Those two actual extensions and proved interior smoothness are glued by
germs into a single curve smooth on an OPEN interval containing [0,1] and
agreeing with the actual segment on the whole closed interval. The original
clipped curve is never claimed globally smooth. No endpoint velocity,
extension, geodesic/regularity callback or alternate norm is assumed.
Original finite model/Pi/tangent structures and dimension zero are retained.
Connection acceleration and arclength identities remain separate API claims.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory Function
open scoped Topology Manifold ContDiff ENNReal NNReal Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianMetricSegmentSmoothExtension

open BasisChartCoordinates BasisChartDifferentialTransport
open RiemannianMetricSegmentAEDerivative RiemannianSegmentBoundaryODE
open RiemannianGeodesicMomentumField CanonicalRiemannianMetricSegment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- A genuine actual smooth extension across time zero, not an assumed
normal chart, initial velocity or extension callback. -/
theorem exists_smooth_extension_at_zero (e : Module.Basis ι ℝ E) (x y : M) :
    ∃ (Λ : ℝ → M) (δ : ℝ), 0 < δ ∧ δ < 1 ∧
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ Λ (Ioo (-δ) δ) ∧
      EqOn Λ (segmentCurve g x y) (Icc 0 δ) := by
  obtain ⟨l, r, Q, p, hl0, hr1, hlr, hend, hC1, hmem, hrec, hODE, _, _⟩ :=
    exists_endpoint_coupled_orbit g e x y 0 (Or.inl rfl)
  have hl : l = 0 := hend.resolve_right (fun h => by linarith)
  subst l
  let a := segmentCurve g x y 0
  let S := basisChartTarget e a ×ˢ (univ : Set (ι → ℝ))
  let α : ℝ → (ι → ℝ) × (ι → ℝ) := fun t => (Q t, p t)
  obtain ⟨β, δ, hδ, hδr, hβ0, hβS, hβD, hβsmooth, heq⟩ :=
    NumStability.Analysis.ODE.EndpointExtension.exists_smooth_extension_at_left_endpoint
      (momentumField g e a) S ((basisChartTarget_isOpen e a).prod isOpen_univ)
      (momentumField_contDiffOn g e a) α hC1 0 r hlr
      ⟨hmem 0 ⟨le_rfl, hlr.le⟩, mem_univ _⟩ hODE
  have hδr' : δ < r := by linarith
  let Λ := RiemannianGeodesicSmoothCurve.liftedCurve e a β
  have hLift := RiemannianGeodesicSmoothCurve.liftedCurve_contMDiffOn e a β
    (Icc (0 - δ) (0 + δ)) hβsmooth (fun t ht => (hβS t ht).1)
  refine ⟨Λ, δ, hδ, hδr'.trans_le hr1, ?_, ?_⟩
  · exact hLift.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · intro t ht
    have htβ : t ∈ Icc 0 (0 + δ) := ⟨ht.1, by linarith [ht.2]⟩
    change (chartAt E a).symm (e.equivFunL.symm (β t).1) = segmentCurve g x y t
    rw [heq htβ]
    exact hrec t ⟨ht.1, ht.2.trans hδr'.le⟩

set_option backward.isDefEq.respectTransparency false in
/-- The right endpoint is extended through actual left-sided uniqueness;
no reversal identity for the chosen metric segment is assumed. -/
theorem exists_smooth_extension_at_one (e : Module.Basis ι ℝ E) (x y : M) :
    ∃ (Λ : ℝ → M) (δ : ℝ), 0 < δ ∧ δ < 1 ∧
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ Λ (Ioo (1 - δ) (1 + δ)) ∧
      EqOn Λ (segmentCurve g x y) (Icc (1 - δ) 1) := by
  obtain ⟨l, r, Q, p, hl0, hr1, hlr, hend, hC1, hmem, hrec, hODE, _, _⟩ :=
    exists_endpoint_coupled_orbit g e x y 1 (Or.inr rfl)
  have hr : r = 1 := hend.resolve_left (fun h => by linarith)
  subst r
  let a := segmentCurve g x y 1
  let S := basisChartTarget e a ×ˢ (univ : Set (ι → ℝ))
  let α : ℝ → (ι → ℝ) × (ι → ℝ) := fun t => (Q t, p t)
  obtain ⟨β, δ, hδ, hδl, hβ1, hβS, hβD, hβsmooth, heq⟩ :=
    NumStability.Analysis.ODE.EndpointExtension.exists_smooth_extension_at_right_endpoint
      (momentumField g e a) S ((basisChartTarget_isOpen e a).prod isOpen_univ)
      (momentumField_contDiffOn g e a) α hC1 l 1 hlr
      ⟨hmem 1 ⟨hlr.le, le_rfl⟩, mem_univ _⟩ hODE
  let Λ := RiemannianGeodesicSmoothCurve.liftedCurve e a β
  have hLift := RiemannianGeodesicSmoothCurve.liftedCurve_contMDiffOn e a β
    (Icc (1 - δ) (1 + δ)) hβsmooth (fun t ht => (hβS t ht).1)
  refine ⟨Λ, δ, hδ, ?_, hLift.mono Ioo_subset_Icc_self, ?_⟩
  · linarith
  · intro t ht
    change (chartAt E a).symm (e.equivFunL.symm (β t).1) = segmentCurve g x y t
    rw [heq ht]
    exact hrec t ⟨by linarith [ht.1], ht.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- A SINGLE genuine smooth curve on an open interval containing [0,1]
agrees with the actual constructed metric segment there, including endpoints.
Every endpoint/interior regularity input is derived from the actual metric. -/
theorem exists_smooth_open_extension (e : Module.Basis ι ℝ E) (x y : M) :
    ∃ (Λ : ℝ → M) (δ₀ δ₁ : ℝ), 0 < δ₀ ∧ 0 < δ₁ ∧
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ Λ (Ioo (-δ₀) (1 + δ₁)) ∧
      EqOn Λ (segmentCurve g x y) (Icc (0 : ℝ) 1) ∧ Λ 0 = x ∧ Λ 1 = y := by
  classical
  obtain ⟨Λ₀, δ₀, hδ₀, hδ₀1, h₀, he₀⟩ := exists_smooth_extension_at_zero g e x y
  obtain ⟨Λ₁, δ₁, hδ₁, hδ₁1, h₁, he₁⟩ := exists_smooth_extension_at_one g e x y
  let γ := segmentCurve g x y
  let Λ : ℝ → M := fun t => if t < 0 then Λ₀ t else if 1 < t then Λ₁ t else γ t
  have hEq : EqOn Λ γ (Icc (0 : ℝ) 1) := by
    intro t ht
    simp only [Λ, not_lt.mpr ht.1, not_lt.mpr ht.2, ite_false]
  have hInterior (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ γ t := by
    obtain ⟨Q, p, σ, hσ, _, _, _, _, _, hγ⟩ :=
      RiemannianSegmentSmoothMomentum.exists_smooth_local_momentum_orbit g e x y t ht
    exact hγ.contMDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ Λ (Ioo (-δ₀) (1 + δ₁)) := by
    intro t ht
    have hAt : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ Λ t := by
      by_cases hn : t < 0
      · have ha : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ Λ₀ t :=
          h₀.contMDiffAt (isOpen_Ioo.mem_nhds ⟨ht.1, by linarith⟩)
        apply ha.congr_of_eventuallyEq
        filter_upwards [isOpen_Iio.mem_nhds hn] with s hs
        change s < 0 at hs
        change (if s < 0 then Λ₀ s else if 1 < s then Λ₁ s else γ s) = Λ₀ s
        exact ite_eq_left hs
      · by_cases hp : 1 < t
        · have ha : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ Λ₁ t :=
            h₁.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, ht.2⟩)
          apply ha.congr_of_eventuallyEq
          filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hp)] with s hs
          change 1 < s at hs
          have hn' : ¬s < 0 := by linarith
          change (if s < 0 then Λ₀ s else if 1 < s then Λ₁ s else γ s) = Λ₁ s
          rw [ite_eq_right hn', ite_eq_left hs]
        · by_cases hz : t = 0
          · subst t
            have ha : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ Λ₀ 0 :=
              h₀.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ₀⟩)
            apply ha.congr_of_eventuallyEq
            have hN : (0 : ℝ) ∈ Ioo (-δ₀) (min δ₀ 1) :=
              ⟨by linarith, lt_min hδ₀ zero_lt_one⟩
            filter_upwards [isOpen_Ioo.mem_nhds hN] with s hs
            by_cases hs0 : s < 0
            · simp only [Λ, hs0, ite_true]
            · have hscc : s ∈ Icc 0 δ₀ := ⟨not_lt.mp hs0, (lt_min_iff.mp hs.2).1.le⟩
              have hs1 : ¬1 < s := by have := (lt_min_iff.mp hs.2).2; linarith
              simp only [Λ, hs0, hs1, ite_false]
              exact (he₀ hscc).symm
          · by_cases ho : t = 1
            · subst t
              have ha : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ Λ₁ 1 :=
                h₁.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
              apply ha.congr_of_eventuallyEq
              have hN : (1 : ℝ) ∈ Ioo (max 0 (1 - δ₁)) (1 + δ₁) :=
                ⟨max_lt_iff.mpr ⟨zero_lt_one, by linarith⟩, by linarith⟩
              filter_upwards [isOpen_Ioo.mem_nhds hN] with s hs
              have hs0 : ¬s < 0 := by have := (le_max_left 0 (1 - δ₁)).trans_lt hs.1; linarith
              by_cases hs1 : 1 < s
              · simp only [Λ, hs0, hs1, ite_false, ite_true]
              · have hscc : s ∈ Icc (1 - δ₁) 1 :=
                  ⟨(le_max_right 0 (1 - δ₁)).trans hs.1.le, not_lt.mp hs1⟩
                simp only [Λ, hs0, hs1, ite_false]
                exact (he₁ hscc).symm
            · have hti : t ∈ Ioo (0 : ℝ) 1 :=
                ⟨lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hz), lt_of_le_of_ne (not_lt.mp hp) ho⟩
              apply (hInterior t hti).congr_of_eventuallyEq
              filter_upwards [isOpen_Ioo.mem_nhds hti] with s hs
              simp only [Λ, not_lt.mpr hs.1.le, not_lt.mpr hs.2.le, ite_false]
    exact hAt.contMDiffWithinAt
  have hx : γ 0 = x := by
    simpa only [γ, segmentCurve, projIcc_of_mem zero_le_one
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)] using dyadicExtension_start g x y
  have hy : γ 1 = y := by
    simpa only [γ, segmentCurve, projIcc_of_mem zero_le_one
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)] using dyadicExtension_end g x y
  exact ⟨Λ, δ₀, δ₁, hδ₀, hδ₁, hsmooth, hEq,
    (hEq ⟨le_rfl, zero_le_one⟩).trans hx, (hEq ⟨zero_le_one, le_rfl⟩).trans hy⟩

end NumStability.Geometry.Manifold.RiemannianMetricSegmentSmoothExtension
