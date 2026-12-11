import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothDifferentialBound
import ComputationalMathematics.Geometry.Manifold.CanonicalRiemannianMetricSegment
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Basic.ENNReal.Inv

/-!
# Actual minimizing metric segment: local coordinate a.e. differentiability

The actual smooth-map differential estimate is integrated on genuine C1
paths and then passed through the actual path-length infimum, proving its
Lipschitz bound in the actual canonical metric. On compact manifolds the
estimate itself is supplied by the DERIVED compact metric-unit theorem,
not a caller profile. The existing constructed scaled metric segment is
clipped to real time. A genuine localized smooth chart composed with this
actual segment is Lipschitz. Actual Rademacher and the actual chart plateau
then yield a.e. coordinate differentiability on a neighborhood of every time.
No geodesic, normal-coordinate, Lipschitz-coordinate or regularity oracle is
assumed. Weak first variation/Euler--Lagrange and smooth minimizing-geodesic
regularity remain separate obligations. All original norms/atlas retained,
with g-induced fiber norms scoped only to path length as CanonicalDistance.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace NumStability.Geometry.Manifold.RiemannianMetricSegmentAEDerivative

open RiemannianSmoothDifferentialBound CanonicalRiemannianDistance
open CanonicalRiemannianMetricSegment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Literal differential control implies a genuine C1 path length bound,
using the actual target norm and the actual supplied-metric source path norm. -/
theorem edist_map_le_bound_mul_pathLength (f : M → F)
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ f) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (p : M) (v : E),
      @norm F _ ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f p : E →L[ℝ] F) v) ≤
        C * Real.sqrt (g.inner p v v))
    (γ : ℝ → M) (hγ : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ)
    (a b : ℝ) (hab : a ≤ b) :
    edist (f (γ a)) (f (γ b)) ≤ ENNReal.ofReal C * canonicalPathELength g γ a b := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  have hcomp : ContDiff ℝ 1 (f ∘ γ) := ((hf.of_le (by simp)).comp hγ).contDiff
  have hchain (t : ℝ) : deriv (f ∘ γ) t =
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f (γ t) : E →L[ℝ] F)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ)) := by
    calc
      _ = mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, F)) (f ∘ γ) t (1 : ℝ) := by
        rw [mfderiv_eq_fderiv]
        rfl
      _ = _ := mfderiv_comp_apply (E := ℝ) (E' := E) (E'' := F)
        (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, F)) t
        (hf.mdifferentiable (by simp) (γ t)) (hγ.mdifferentiable one_ne_zero t) (1 : ℝ)
  have hpoint (t : ℝ) : ‖deriv (f ∘ γ) t‖ₑ ≤
      ENNReal.ofReal C * ‖mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ)‖ₑ := by
    let v : TangentSpace (𝓘(ℝ, E)) (γ t) :=
      mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ)
    have hn : Real.sqrt (g.inner (γ t) v v) = ‖v‖ := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    have h := ENNReal.ofReal_le_ofReal (hbound (γ t) (v : E))
    have h' :
        @eNorm F _ ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f (γ t) : E →L[ℝ] F) (v : E)) ≤
          ENNReal.ofReal C * ‖v‖ₑ := by
      simpa only [hn, ENNReal.ofReal_mul hC, ofReal_norm] using h
    rw [hchain]
    exact h'
  rw [edist_comm, eDist_eq_eNorm_sub]
  calc
    _ ≤ ∫⁻ t in Icc a b, ‖deriv (f ∘ γ) t‖ₑ :=
      eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcomp.contDiffOn hab
    _ ≤ ∫⁻ t in Icc a b,
        ENNReal.ofReal C * ‖mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ)‖ₑ :=
      setLIntegral_mono' measurableSet_Icc (fun t _ => hpoint t)
    _ = _ := by
      change (∫⁻ t in Icc a b,
        ENNReal.ofReal C * ‖mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ)‖ₑ) =
          ENNReal.ofReal C * Manifold.pathELength (𝓘(ℝ, E)) γ a b
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        Manifold.pathELength_eq_lintegral_mfderiv_Icc]

set_option backward.isDefEq.respectTransparency false in
/-- The actual path infimum and actual near-minimizing C1 producers turn
literal differential control into canonical-distance control. -/
theorem edist_map_le_bound_mul_canonicalEDist (f : M → F)
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ f) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ (p : M) (v : E),
      @norm F _ ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f p : E →L[ℝ] F) v) ≤
        C * Real.sqrt (g.inner p v v)) (x y : M) :
    edist (f x) (f y) ≤ ENNReal.ofReal C * canonicalEDist g x y := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have hdiv : edist (f x) (f y) / ENNReal.ofReal C ≤ canonicalEDist g x y := by
    apply le_of_forall_gt (fun r hr => ?_)
    obtain ⟨γ, h₀, h₁, hγ, hlen, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt
        (I := 𝓘(ℝ, E)) hr zero_lt_one
    have h := edist_map_le_bound_mul_pathLength g f hf C hC.le hbound γ hγ 0 1 zero_le_one
    rw [h₀, h₁] at h
    have hquot := (ENNReal.div_le_iff' hC0 ENNReal.ofReal_ne_top).mpr h
    exact hquot.trans_lt hlen
  exact (ENNReal.div_le_iff' hC0 ENNReal.ofReal_ne_top).mp hdiv

variable [FiniteDimensional ℝ E] [T3Space M] [CompactSpace M] [PreconnectedSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- The compact metric-unit bound is DERIVED from actual smoothness and the
actual metric, so every genuine smooth map is Lipschitz for its canonical
metric. No differential/Lipschitz profile remains in the conclusion's inputs. -/
theorem exists_lipschitz_smoothMap (f : M → F)
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ f) :
    letI : MetricSpace M := canonicalMetricSpace g
    ∃ C : ℝ≥0, LipschitzWith C f := by
  let : MetricSpace M := canonicalMetricSpace g
  obtain ⟨C, hC, hbound⟩ := exists_differential_bound g f hf
  refine ⟨⟨C, hC.le⟩, fun x y => ?_⟩
  have h := edist_map_le_bound_mul_canonicalEDist g f hf C hC hbound x y
  have hcoe : ENNReal.ofReal C = ENNReal.ofNNReal ⟨C, hC.le⟩ :=
    ENNReal.ofReal_eq_coe_nnreal hC.le
  change edist (f x) (f y) ≤ ENNReal.ofNNReal ⟨C, hC.le⟩ * canonicalEDist g x y
  rw [← hcoe]
  exact h

/-- The ACTUAL constructed scaled metric segment, clipped to real time. -/
def segmentCurve (x y : M) (t : ℝ) : M :=
  dyadicExtension g x y (projIcc (0 : ℝ) 1 zero_le_one t)

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
/-- Actual scaled-distance equality and the actual interval projection give
a genuine global Lipschitz bound for the constructed clipped segment. -/
theorem segmentCurve_lipschitz (x y : M) :
    letI : MetricSpace M := canonicalMetricSpace g
    LipschitzWith ⟨dist x y, dist_nonneg⟩ (segmentCurve g x y) := by
  let : MetricSpace M := canonicalMetricSpace g
  have hd : LipschitzWith (⟨dist x y, dist_nonneg⟩ : ℝ≥0) (dyadicExtension g x y) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [dyadicExtension_dist]
    exact le_rfl
  simpa only [mul_one] using! hd.comp (LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one)

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
/-- Continuity of the actual clipped segment in the unchanged original topology. -/
theorem segmentCurve_continuous (x y : M) : Continuous (segmentCurve g x y) := by
  let : MetricSpace M := canonicalMetricSpace g
  exact (segmentCurve_lipschitz g x y).continuous

set_option backward.isDefEq.respectTransparency false in
/-- Genuine localized-chart differential bounds, actual segment Lipschitz
control and pinned Rademacher yield actual a.e. coordinate derivatives near
every time. No assumed local-coordinate Lipschitz/regularity oracle occurs. -/
theorem segment_coordinates_ae_differentiable_near (x y : M) (t₀ : ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧
      ∀ᵐ t ∂volume, t ∈ U → DifferentiableAt ℝ
        ((chartAt E (segmentCurve g x y t₀)) ∘ segmentCurve g x y) t := by
  let : MetricSpace M := canonicalMetricSpace g
  let p := segmentCurve g x y t₀
  let f : M → E := localizedChart (E := E) (M := M) p
  obtain ⟨C, hC⟩ := exists_lipschitz_smoothMap g f (localizedChart_contMDiff (E := E) (M := M) p)
  have hcomp := hC.comp (segmentCurve_lipschitz g x y)
  have hae : ∀ᵐ t ∂volume, DifferentiableAt ℝ (f ∘ segmentCurve g x y) t :=
    hcomp.ae_differentiableAt
  have he : (f ∘ segmentCurve g x y) =ᶠ[𝓝 t₀]
      ((chartAt E p) ∘ segmentCurve g x y) :=
    (segmentCurve_continuous g x y).continuousAt.eventually (localizedChart_eventuallyEq (E := E) (M := M) p)
  obtain ⟨U, hsub, hU, ht₀⟩ := mem_nhds_iff.mp he
  refine ⟨U, hU, ht₀, ?_⟩
  filter_upwards [hae] with t ht htu
  apply ht.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds htu] with s hs
  exact (hsub hs).symm

end NumStability.Geometry.Manifold.RiemannianMetricSegmentAEDerivative
