import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs
import Mathlib.Tactic

/-!
# Deterministic calculus for scaled projection matrices

Subtraction, norm scaling and exact rescaling of the two closed distortion
inequalities for the literal coordinate-matrix projection. The rescaling lemma
uses positive ambient and target dimensions and every real distortion parameter.

-/

noncomputable section

namespace NumStability.HDP.ProjectorMatrixGrassmannian.ProjectionCalculus

open NumStability.HDP.ProjectorMatrixGrassmannian

private lemma projectedVector_eq_linear (n : ℕ) (P : RealMatrix n)
    (x : Euclidean n) :
    projectedVector n P x = Matrix.toEuclideanLin P x := rfl

private lemma scaledProjection_eq_smul (n m : ℕ) (P : Grassmannian n m)
    (x : Euclidean n) :
    scaledProjection n m P x = Real.sqrt ((n : ℝ) / (m : ℝ)) •
      Matrix.toEuclideanLin P.val x := rfl

/-- The literal scaled projection commutes with subtraction in its original
ambient Euclidean carrier. -/
lemma scaledProjection_sub (n m : ℕ) (P : Grassmannian n m)
    (x y : Euclidean n) :
    scaledProjection n m P (x - y) =
      scaledProjection n m P x - scaledProjection n m P y := by
  simp only [scaledProjection_eq_smul, map_sub, smul_sub]

/-- Its norm is the nonnegative square-root scale times the projected norm.
This identity also retains the totalized zero-dimensional scalars. -/
lemma norm_scaledProjection (n m : ℕ) (P : Grassmannian n m)
    (x : Euclidean n) :
    ‖scaledProjection n m P x‖ =
      Real.sqrt ((n : ℝ) / (m : ℝ)) * ‖projectedVector n P.val x‖ := by
  rw [scaledProjection_eq_smul, projectedVector_eq_linear, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Exact equivalence of the two closed scalar distortion bands. No positivity
of `1 - ε`, nonzero vector or strict target-dimension bound is required. -/
lemma scaledProjection_band_iff (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (P : Grassmannian n m) (ε : ℝ) (z : Euclidean n) :
    ((1 - ε) * ‖z‖ ≤ ‖scaledProjection n m P z‖ ∧
      ‖scaledProjection n m P z‖ ≤ (1 + ε) * ‖z‖) ↔
    ((1 - ε) * Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖ ≤
        ‖projectedVector n P.val z‖ ∧
      ‖projectedVector n P.val z‖ ≤
        (1 + ε) * Real.sqrt ((m : ℝ) / (n : ℝ)) * ‖z‖) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let q := Real.sqrt ((n : ℝ) / (m : ℝ))
  let a := Real.sqrt ((m : ℝ) / (n : ℝ))
  have hq : 0 < q := by dsimp [q]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hqa : q * a = 1 := by
    dsimp [q, a]
    rw [Real.sqrt_div hn'.le, Real.sqrt_div hm'.le]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn'),
      ne_of_gt (Real.sqrt_pos.mpr hm')]
  have haq : a * q = 1 := by nlinarith
  have hcancel (b : ℝ) : q * (b * a * ‖z‖) = b * ‖z‖ := by
    calc
      _ = (q * a) * (b * ‖z‖) := by ring
      _ = _ := by rw [hqa]; ring
  simp only [norm_scaledProjection]
  change ((1 - ε) * ‖z‖ ≤ q * ‖projectedVector n P.val z‖ ∧
      q * ‖projectedVector n P.val z‖ ≤ (1 + ε) * ‖z‖) ↔
    ((1 - ε) * a * ‖z‖ ≤ ‖projectedVector n P.val z‖ ∧
      ‖projectedVector n P.val z‖ ≤ (1 + ε) * a * ‖z‖)
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · calc
        _ = a * ((1 - ε) * ‖z‖) := by ring
        _ ≤ a * (q * ‖projectedVector n P.val z‖) :=
          mul_le_mul_of_nonneg_left hlo ha.le
        _ = _ := by rw [← mul_assoc, haq, one_mul]
    · calc
        _ = a * (q * ‖projectedVector n P.val z‖) := by
          rw [← mul_assoc, haq, one_mul]
        _ ≤ a * ((1 + ε) * ‖z‖) :=
          mul_le_mul_of_nonneg_left hhi ha.le
        _ = _ := by ring
  · rintro ⟨hlo, hhi⟩
    constructor
    · calc
        _ = q * ((1 - ε) * a * ‖z‖) := (hcancel (1 - ε)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo hq.le
    · calc
        _ ≤ q * ((1 + ε) * a * ‖z‖) :=
          mul_le_mul_of_nonneg_left hhi hq.le
        _ = _ := hcancel (1 + ε)

end NumStability.HDP.ProjectorMatrixGrassmannian.ProjectionCalculus

end
