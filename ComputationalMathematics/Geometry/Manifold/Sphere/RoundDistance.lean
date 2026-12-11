import ComputationalMathematics.Analysis.InnerProductSpace.RegularizedAngle
import ComputationalMathematics.Geometry.Manifold.Sphere.GreatCircleArcs
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Actual round-sphere distance is angular great-circle distance

Smooth regularized angle functions have tangential derivative bounded by
the actual path speed. The scalar integral inequality bounds each endpoint
difference by every actual C1 path length and hence by the actual infimum.
Continuity as the regularization parameter tends to one proves the angular
lower bound. Actual angular-length arcs prove the opposite bound.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Bundle MeasureTheory Filter InnerProductGeometry
open scoped Topology Manifold ContDiff InnerProductSpace ENNReal
namespace NumStability.Geometry.Sphere.RoundDistance
open NumStability.Analysis.InnerProductSpace.RegularizedAngle
open NumStability.Geometry.Manifold.CanonicalRiemannianDistance
open NumStability.Geometry.Sphere.RoundMetric
open NumStability.Geometry.Sphere.RoundPathLength
open NumStability.Geometry.Sphere.GreatCircleEndpoints

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d + 1)]

theorem regularized_path_derivative_le (u : V) (hu : ‖u‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    {γ : ℝ → Metric.sphere (0 : V) 1} (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 d) γ t) :
    |deriv (fun r => regularizedAngle u a (γ r : V)) t| ≤
      ‖deriv (fun r => (γ r : V)) t‖ := by
  have hV : DifferentiableAt ℝ (fun r => (γ r : V)) t :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)).comp t hγ)
  have hF := hasFDerivAt_regularizedAngle u (γ t : V) hu (norm_eq_of_mem_sphere (γ t))
    a ha ha1
  have hv : inner ℝ (γ t : V) (deriv (fun r => (γ r : V)) t) = 0 := by
    rw [← fderiv_apply_one_eq_deriv, ambient_derivative t hγ, real_inner_comm]
    exact tangentEmbedding_orthogonal (d := d) (γ t) (mfderiv 𝓘(ℝ) (𝓡 d) γ t 1)
  change |deriv ((regularizedAngle u a) ∘ (fun r => (γ r : V))) t| ≤ _
  rw [fderiv_comp_deriv t hF.differentiableAt hV]
  exact fderiv_tangent_le u (γ t : V) (deriv (fun r => (γ r : V)) t) hu
    (norm_eq_of_mem_sphere (γ t)) hv a ha ha1

/-- Every genuine C1 sphere path bounds the actual regularized endpoint difference. -/
theorem regularized_diff_le_pathELength (u : V) (hu : ‖u‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    {γ : ℝ → Metric.sphere (0 : V) 1} {l r : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 d) 1 γ (Icc l r)) (hlr : l ≤ r) :
    ENNReal.ofReal |regularizedAngle u a (γ r : V) - regularizedAngle u a (γ l : V)| ≤
      canonicalPathELength (roundMetric (V := V) (d := d)) γ l r := by
  have hV : ContDiffOn ℝ 1 (fun t => (γ t : V)) (Icc l r) :=
    (contMDiff_coe_sphere.comp_contMDiffOn hγ).contDiffOn
  have hF : ContDiffOn ℝ 1 (fun t => regularizedAngle u a (γ t : V)) (Icc l r) := by
    intro t ht
    have hPt : ContDiffAt ℝ 1 (regularizedAngle u a) (γ t : V) :=
      (contDiffAt_regularizedAngle u (γ t : V) hu (norm_eq_of_mem_sphere (γ t))
        a ha ha1).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hcomp := hPt.comp_contDiffWithinAt t (hV t ht)
    exact hcomp
  have hFTC := eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hF hlr
  rw [← ofReal_norm, Real.norm_eq_abs] at hFTC
  refine hFTC.trans ?_
  rw [canonicalPathELength_eq_ambient hγ, ← restrict_Ioo_eq_restrict_Icc]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  rw [← ofReal_norm, Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  have hdiff := (hγ.mdifferentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).mdifferentiableAt
    (Icc_mem_nhds ht.1 ht.2)
  simpa only [fderiv_apply_one_eq_deriv] using regularized_path_derivative_le u hu a ha ha1 t hdiff

/-- Taking the literal C1 path infimum introduces no length characterization premise. -/
theorem regularized_diff_le_canonicalEDist (u : V) (hu : ‖u‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (x y : Metric.sphere (0 : V) 1) :
    ENNReal.ofReal |regularizedAngle u a (y : V) - regularizedAngle u a (x : V)| ≤
      canonicalEDist (roundMetric (V := V) (d := d)) x y := by
  let : RiemannianBundle (fun p : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 d) p) :=
    ⟨(roundMetric (V := V) (d := d)).toRiemannianMetric⟩
  by_contra hn
  have hlt : Manifold.riemannianEDist (𝓡 d) x y <
      ENNReal.ofReal |regularizedAngle u a (y : V) - regularizedAngle u a (x : V)| :=
    lt_of_not_ge hn
  obtain ⟨γ, h0, h1, hγ, hL⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
  have hb := regularized_diff_le_pathELength u hu a ha ha1 hγ zero_le_one
  rw [h0, h1] at hb
  exact (not_lt_of_ge hb) hL

/-- Continuity of actual arccos at the singular endpoints proves the exact lower bound. -/
theorem angle_le_canonicalEDist (x y : Metric.sphere (0 : V) 1) :
    ENNReal.ofReal (angle (x : V) (y : V)) ≤
      canonicalEDist (roundMetric (V := V) (d := d)) x y := by
  have hx : ‖(x : V)‖ = 1 := norm_eq_of_mem_sphere x
  have hy : ‖(y : V)‖ = 1 := norm_eq_of_mem_sphere y
  have hxx : inner ℝ (x : V) (x : V) = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have h0 : regularizedAngle (x : V) 1 (x : V) = 0 := by
    simp only [regularizedAngle, one_mul, hxx, Real.arccos_one]
  have h1 : regularizedAngle (x : V) 1 (y : V) = angle (x : V) (y : V) := by
    simp only [regularizedAngle, one_mul, angle, hx, hy, one_mul, div_one]
  have hcont : Continuous (fun a : ℝ =>
      ENNReal.ofReal |regularizedAngle (x : V) a (y : V) - regularizedAngle (x : V) a (x : V)|) := by
    unfold regularizedAngle
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : Tendsto (fun a : ℝ =>
      ENNReal.ofReal |regularizedAngle (x : V) a (y : V) - regularizedAngle (x : V) a (x : V)|)
      (𝓝[<] (1 : ℝ)) (𝓝 (ENNReal.ofReal (angle (x : V) (y : V)))) := by
    simpa only [h0, h1, sub_zero, abs_of_nonneg (angle_nonneg (x : V) (y : V))] using
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun a : ℝ => ENNReal.ofReal
          |regularizedAngle (x : V) a (y : V) - regularizedAngle (x : V) a (x : V)|)
          (𝓝[<] (1 : ℝ)) (𝓝 (ENNReal.ofReal
            |regularizedAngle (x : V) 1 (y : V) - regularizedAngle (x : V) 1 (x : V)|)))
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha
  exact regularized_diff_le_canonicalEDist (x : V) hx a ha.1.le ha.2 x y

/-- Actual angular-length arcs and the lower bound identify the canonical distance. -/
theorem canonicalEDist_eq_angle (x y : Metric.sphere (0 : V) 1) (hd : 0 < d) :
    canonicalEDist (roundMetric (V := V) (d := d)) x y =
      ENNReal.ofReal (angle (x : V) (y : V)) :=
  le_antisymm (canonicalEDist_le_angle x y hd) (angle_le_canonicalEDist x y)

theorem canonicalEDist_toReal_eq_angle (x y : Metric.sphere (0 : V) 1) (hd : 0 < d) :
    (canonicalEDist (roundMetric (V := V) (d := d)) x y).toReal =
      angle (x : V) (y : V) := by
  rw [canonicalEDist_eq_angle x y hd, ENNReal.toReal_ofReal (angle_nonneg (x : V) (y : V))]

end NumStability.Geometry.Sphere.RoundDistance
