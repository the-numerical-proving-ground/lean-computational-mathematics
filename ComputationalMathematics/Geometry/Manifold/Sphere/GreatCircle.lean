import ComputationalMathematics.Geometry.Manifold.Sphere.RoundPathLength
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Genuine great-circle curves and their actual Riemannian length

An actual orthonormal ambient pair gives a genuine smooth sphere curve.
Its actual derivative has unit speed, so its literal round-metric path
integral is the elapsed time. No path-length characterization is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace ENNReal
namespace NumStability.Geometry.Sphere.GreatCircle
open NumStability.Geometry.Manifold.CanonicalRiemannianDistance
open NumStability.Geometry.Sphere.RoundMetric
open NumStability.Geometry.Sphere.RoundPathLength

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_combination_sq (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (a b : ℝ) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    huu, hvv, huv, hvu]
  ring

theorem norm_circle (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (t : ℝ) :
    ‖Real.cos t • u + Real.sin t • v‖ = 1 := by
  have h := norm_combination_sq u v hu hv huv (Real.cos t) (Real.sin t)
  nlinarith [Real.sin_sq_add_cos_sq t, norm_nonneg (Real.cos t • u + Real.sin t • v)]

theorem hasDerivAt_circle (u v : V) (t : ℝ) :
    HasDerivAt (fun r => Real.cos r • u + Real.sin r • v)
      (-Real.sin t • u + Real.cos t • v) t :=
  ((Real.hasDerivAt_cos t).smul_const u).add ((Real.hasDerivAt_sin t).smul_const v)

theorem norm_velocity (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (t : ℝ) :
    ‖-Real.sin t • u + Real.cos t • v‖ = 1 := by
  have h := norm_combination_sq u v hu hv huv (-Real.sin t) (Real.cos t)
  nlinarith [Real.sin_sq_add_cos_sq t, norm_nonneg (-Real.sin t • u + Real.cos t • v)]

/-- The genuine circle in the plane of an actual orthonormal pair. -/
def greatCircle (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) : ℝ → Metric.sphere (0 : V) 1 :=
  fun t => ⟨Real.cos t • u + Real.sin t • v, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_circle u v hu hv huv t⟩

variable {d : ℕ} [Fact (Module.finrank ℝ V = d + 1)]

theorem contMDiff_greatCircle (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) :
    ContMDiff 𝓘(ℝ) (𝓡 d) ∞ (greatCircle u v hu hv huv) := by
  have hf : ContDiff ℝ ∞ (fun t : ℝ => Real.cos t • u + Real.sin t • v) :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  exact hf.contMDiff.codRestrict_sphere (fun t => by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_circle u v hu hv huv t)

theorem canonicalPathELength_greatCircle (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (a b : ℝ) :
    canonicalPathELength (roundMetric (V := V) (d := d))
      (greatCircle u v hu hv huv) a b = ENNReal.ofReal (b - a) := by
  have hc := (contMDiff_greatCircle (d := d) u v hu hv huv).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  rw [canonicalPathELength_eq_ambient hc.contMDiffOn]
  calc
    _ = ∫⁻ _t in Icc a b, (1 : ℝ≥0∞) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only [greatCircle]
      rw [fderiv_apply_one_eq_deriv, (hasDerivAt_circle u v t).deriv,
        norm_velocity u v hu hv huv t, ENNReal.ofReal_one]
    _ = _ := by simp only [setLIntegral_one, Real.volume_Icc]

theorem canonicalEDist_greatCircle_le (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (a b : ℝ) (hab : a ≤ b) :
    canonicalEDist (roundMetric (V := V) (d := d))
      (greatCircle u v hu hv huv a) (greatCircle u v hu hv huv b) ≤
      ENNReal.ofReal (b - a) := by
  have hc := (contMDiff_greatCircle (d := d) u v hu hv huv).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  exact (canonicalEDist_le_length _ hc.contMDiffOn hab).trans_eq
    (canonicalPathELength_greatCircle u v hu hv huv a b)

end NumStability.Geometry.Sphere.GreatCircle
