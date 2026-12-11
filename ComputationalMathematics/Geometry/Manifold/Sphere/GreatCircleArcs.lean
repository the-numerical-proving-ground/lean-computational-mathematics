import ComputationalMathematics.Geometry.Manifold.Sphere.GreatCircle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Genuine great-circle arcs between every pair of sphere points

Positive tangent dimension gives a true perpendicular unit vector even at
antipodes. Away from collinearity the actual normalized orthogonal component
gives the endpoint formula. The actual smooth arc has the exact angular length.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Bundle MeasureTheory InnerProductGeometry
open scoped Topology Manifold ContDiff InnerProductSpace ENNReal
namespace NumStability.Geometry.Sphere.GreatCircleEndpoints
open NumStability.Geometry.Manifold.CanonicalRiemannianDistance
open NumStability.Geometry.Sphere.RoundMetric
open NumStability.Geometry.Sphere.GreatCircle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d + 1)]

theorem exists_perpendicular_unit (x : Metric.sphere (0 : V) 1) (hd : 0 < d) :
    ∃ v : V, ‖v‖ = 1 ∧ inner ℝ (x : V) v = 0 := by
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
    (ne_zero_of_mem_unit_sphere x)
  let i : Fin d := ⟨0, hd⟩
  refine ⟨(b i : V), ?_, ?_⟩
  · exact b.orthonormal.norm_eq_one i
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property

/-- Actual endpoint representation, including identical and antipodal points. -/
theorem exists_circle_plane (x y : Metric.sphere (0 : V) 1) (hd : 0 < d) :
    ∃ v : V, ‖v‖ = 1 ∧ inner ℝ (x : V) v = 0 ∧
      (y : V) = Real.cos (angle (x : V) (y : V)) • (x : V) +
        Real.sin (angle (x : V) (y : V)) • v := by
  have hx : ‖(x : V)‖ = 1 := norm_eq_of_mem_sphere x
  have hy : ‖(y : V)‖ = 1 := norm_eq_of_mem_sphere y
  by_cases heq : y = x
  · subst y
    obtain ⟨v, hv, huv⟩ := exists_perpendicular_unit (d := d) x hd
    exact ⟨v, hv, huv, by simp [angle_self (ne_zero_of_mem_unit_sphere x)]⟩
  by_cases hneg : y = -x
  · subst y
    obtain ⟨v, hv, huv⟩ := exists_perpendicular_unit (d := d) x hd
    exact ⟨v, hv, huv, by
      simp [angle_self_neg_of_ne_zero (ne_zero_of_mem_unit_sphere x)]⟩
  let a : ℝ := inner ℝ (x : V) (y : V)
  let w : V := (y : V) - a • (x : V)
  have hxx : inner ℝ (x : V) (x : V) = 1 := by
    rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hyy : inner ℝ (y : V) (y : V) = 1 := by
    rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hxy : inner ℝ (x : V) (y : V) = a := rfl
  have hyx : inner ℝ (y : V) (x : V) = a := by rw [real_inner_comm, hxy]
  have hw : inner ℝ (x : V) w = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, hxx, hxy, mul_one, sub_self]
  have hsq : ‖w‖ ^ 2 = 1 - a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hxx, hyy, hxy, hyx]
    ring
  have hne : w ≠ 0 := by
    intro hz
    have hsub : (y : V) = a • (x : V) := sub_eq_zero.mp hz
    have hn := congrArg norm hsub
    rw [hy, norm_smul, Real.norm_eq_abs, hx, mul_one] at hn
    have ha : |a| = |(1 : ℝ)| := by simpa using hn.symm
    rcases eq_or_eq_neg_of_abs_eq ha with h | h
    · apply heq
      apply Subtype.ext
      simpa only [h, abs_one, one_smul] using hsub
    · apply hneg
      apply Subtype.ext
      simpa only [h, abs_one, neg_one_smul] using! hsub
  have ha : a = Real.cos (angle (x : V) (y : V)) :=
    inner_eq_cos_angle_of_norm_eq_one hx hy
  have hn : ‖w‖ = Real.sin (angle (x : V) (y : V)) := by
    rw [ha] at hsq
    nlinarith [Real.sin_sq_add_cos_sq (angle (x : V) (y : V)),
      sin_angle_nonneg (x : V) (y : V), norm_nonneg w]
  refine ⟨NormedSpace.normalize w, NormedSpace.norm_normalize hne, ?_, ?_⟩
  · simp only [NormedSpace.normalize, real_inner_smul_right, hw, mul_zero]
  · change (y : V) = Real.cos (angle (x : V) (y : V)) • (x : V) +
      Real.sin (angle (x : V) (y : V)) • (‖w‖⁻¹ • w)
    rw [← ha, ← hn, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
    change (y : V) = a • (x : V) + ((y : V) - a • (x : V))
    abel

/-- A genuine C∞ path realizes angular distance as its actual round length. -/
theorem exists_angular_length_arc (x y : Metric.sphere (0 : V) 1) (hd : 0 < d) :
    ∃ γ : ℝ → Metric.sphere (0 : V) 1,
      γ 0 = x ∧ γ (angle (x : V) (y : V)) = y ∧
      ContMDiff 𝓘(ℝ) (𝓡 d) ∞ γ ∧
      canonicalPathELength (roundMetric (V := V) (d := d)) γ 0
        (angle (x : V) (y : V)) = ENNReal.ofReal (angle (x : V) (y : V)) := by
  obtain ⟨v, hv, hxv, hrepr⟩ := exists_circle_plane (d := d) x y hd
  let γ := greatCircle (x : V) v (norm_eq_of_mem_sphere x) hv hxv
  refine ⟨γ, ?_, ?_, contMDiff_greatCircle _ _ _ _ _, ?_⟩
  · apply Subtype.ext
    simp [γ, greatCircle]
  · apply Subtype.ext
    exact hrepr.symm
  · simpa only [sub_zero] using
      canonicalPathELength_greatCircle (d := d) (x : V) v
        (norm_eq_of_mem_sphere x) hv hxv 0 (angle (x : V) (y : V))

/-- The actual canonical path infimum is at most the true angular distance. -/
theorem canonicalEDist_le_angle (x y : Metric.sphere (0 : V) 1) (hd : 0 < d) :
    canonicalEDist (roundMetric (V := V) (d := d)) x y ≤
      ENNReal.ofReal (angle (x : V) (y : V)) := by
  obtain ⟨γ, h0, h1, hγ, hL⟩ := exists_angular_length_arc (d := d) x y hd
  have h := canonicalEDist_le_length (roundMetric (V := V) (d := d))
    (hγ.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).contMDiffOn
    (angle_nonneg (x : V) (y : V))
  rw [h0, h1, hL] at h
  exact h

end NumStability.Geometry.Sphere.GreatCircleEndpoints
