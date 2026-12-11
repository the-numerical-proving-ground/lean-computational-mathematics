import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.Density
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Radial inverse-stereographic differential and absolute Jacobian

The radial extension uses the actual L2 product of the radius and perpendicular
coordinates. Its derivative has radial Gram coefficient one and tangential
coefficient `rho ^ 2 * chartFactor w ^ 2`. The square derivative matrix is taken
in actual orthonormal frames, and its absolute determinant is
`|rho| ^ k * chartDensity k w` for every real radius. No orientation sign or
positive-radius assumption is needed for that algebraic identity. The positive
specialization removes the absolute value. These results assume no inverse,
change-of-variables, volume-law or isoperimetric conclusion.
-/

noncomputable section

namespace NumStability.Geometry.Sphere.Stereographic.Radial

open scoped InnerProductSpace BigOperators
open NumStability.Geometry.Sphere.Stereographic.Differential
open NumStability.Geometry.Sphere.Stereographic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairs of a real radius and a vector orthogonal to `p`, with the Euclidean product norm. -/
abbrev RadialCoordinates (p : E) := WithLp 2 (ℝ × (ℝ ∙ p)ᗮ)

/-- Actual radial extension of the pinned inverse chart. -/
def radialStereo (p : E) (z : RadialCoordinates p) : E :=
  z.fst • stereoInvFunAux p (z.snd : E)

/-- The product-rule derivative, with actual continuous coordinate projections. -/
def radialDifferential (p : E) (z : RadialCoordinates p) : RadialCoordinates p →L[ℝ] E :=
  z.fst • (((stereoDifferential p (z.snd : E)).comp (ℝ ∙ p)ᗮ.subtypeL).comp
    (WithLp.sndL 2 ℝ ℝ (ℝ ∙ p)ᗮ)) +
    (WithLp.fstL 2 ℝ ℝ (ℝ ∙ p)ᗮ).smulRight (stereoInvFunAux p (z.snd : E))

theorem hasFDerivAt_radialStereo (p : E) (z : RadialCoordinates p) :
    HasFDerivAt (radialStereo p) (radialDifferential p z) z := by
  have hc := (WithLp.fstL 2 ℝ ℝ (ℝ ∙ p)ᗮ).hasFDerivAt (x := z)
  have hf := (hasFDerivAt_stereoInvFun_perp_all p z.snd).comp z
    ((WithLp.sndL 2 ℝ ℝ (ℝ ∙ p)ᗮ).hasFDerivAt)
  simpa only [radialStereo, radialDifferential, Pi.smul_apply] using! hc.smul hf

theorem radialDifferential_apply (p : E) (z h : RadialCoordinates p) :
    radialDifferential p z h = h.fst • stereoInvFunAux p (z.snd : E) +
      z.fst • stereoDifferential p (z.snd : E) (h.snd : E) := by
  simp only [radialDifferential, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    Submodule.subtypeL_apply]
  exact add_comm _ _

/-- The existing actual inverse-chart derivative is tangent to its actual unit
sphere value, derived from the checked correction identities. -/
theorem inverseChart_inner_derivative_zero (p : E) (hp : ‖p‖ = 1)
    (w h : (ℝ ∙ p)ᗮ) :
    inner ℝ (stereoInvFunAux p (w : E))
      (stereoDifferential p (w : E) (h : E)) = 0 := by
  let F := stereoInvFunAux p (w : E)
  have hunit : inner ℝ F F = 1 := by
    have hf := stereoInvFunAux_mem hp w.property
    rw [Metric.mem_sphere, dist_zero_right] at hf
    rw [real_inner_self_eq_norm_sq, hf]
    norm_num
  have hpp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hhp : inner ℝ (h : E) p = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp h.property
  have hfh : inner ℝ F (h : E) = chartFactor w * inner ℝ (w : E) (h : E) := by
    have ht := tangent_correction_inner p hp w h
    rw [inner_sub_right, hhp] at ht
    rw [real_inner_comm (h : E) F]
    change inner ℝ (h : E) F = _
    change 0 - inner ℝ (h : E) F = -chartFactor w * inner ℝ (w : E) (h : E) at ht
    linarith
  have hc : inner ℝ (p - F) (p - F) = 4 * chartFactor w := by
    convert correction_inner_self p hp w using 1
    simp only [chartFactor, ← Submodule.norm_coe]
    ring
  have hnormal : inner ℝ F (p - F) = -2 * chartFactor w := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hpp, hunit,
      real_inner_comm p F] at hc
    rw [inner_sub_right, hunit, real_inner_comm p F]
    linarith
  rw [stereoDifferential_apply, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hfh, hnormal]
  unfold chartFactor
  ring

/-- Full radial/tangential Gram identity, with no positive-radius assumption
needed for differentiability or algebra. -/
theorem radialDifferential_inner (p : E) (hp : ‖p‖ = 1)
    (z h l : RadialCoordinates p) :
    inner ℝ (radialDifferential p z h) (radialDifferential p z l) =
      h.fst * l.fst + z.fst ^ 2 * chartFactor z.snd ^ 2 * inner ℝ h.snd l.snd := by
  have hunit : inner ℝ (stereoInvFunAux p (z.snd : E))
      (stereoInvFunAux p (z.snd : E)) = 1 := by
    have hf := stereoInvFunAux_mem hp z.snd.property
    rw [Metric.mem_sphere, dist_zero_right] at hf
    rw [real_inner_self_eq_norm_sq, hf]
    norm_num
  rw [radialDifferential_apply, radialDifferential_apply]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [hunit, inverseChart_inner_derivative_zero p hp z.snd l.snd,
    real_inner_comm (stereoInvFunAux p (z.snd : E))
      (stereoDifferential p (z.snd : E) (h.snd : E)),
    inverseChart_inner_derivative_zero p hp z.snd h.snd,
    stereoDifferential_gram p hp z.snd h.snd l.snd]
  change _ = h.fst * l.fst + z.fst ^ 2 * (4 / (‖(z.snd : E)‖ ^ 2 + 4)) ^ 2 *
    inner ℝ (h.snd : E) (l.snd : E)
  ring

/-- This is an actual orthonormal basis of the L2 product, not the sup-norm
plain product. -/
def radialFrame {k : ℕ} (p : E) (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) :
    OrthonormalBasis (Unit ⊕ Fin k) ℝ (RadialCoordinates p) :=
  (OrthonormalBasis.singleton Unit ℝ).prod b

/-- Gram matrix of literal fderiv columns in the actual product ONB. -/
def radialGram {k : ℕ} (p : E) (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (z : RadialCoordinates p) : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ :=
  Matrix.gram ℝ (fun i => fderiv ℝ (radialStereo p) z (radialFrame p b i))

set_option backward.isDefEq.respectTransparency false in
theorem radialGram_eq_diagonal {k : ℕ} (p : E) (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) (z : RadialCoordinates p) :
    radialGram p b z = Matrix.diagonal
      (Sum.elim (fun _ : Unit => (1 : ℝ))
        (fun _ : Fin k => z.fst ^ 2 * chartFactor z.snd ^ 2)) := by
  have hfd : fderiv ℝ (radialStereo p) z = radialDifferential p z :=
    (hasFDerivAt_radialStereo p z).fderiv
  ext i j
  simp only [radialGram, Matrix.gram_apply, hfd]
  rw [radialDifferential_inner p hp z]
  cases i <;> cases j <;>
    simp [radialFrame, OrthonormalBasis.prod_apply,
      Matrix.diagonal_apply, b.inner_eq_ite]

theorem det_radialGram {k : ℕ} (p : E) (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) (z : RadialCoordinates p) :
    (radialGram p b z).det = (z.fst ^ k * chartDensity k z.snd) ^ 2 := by
  calc
    _ = (z.fst ^ 2 * chartFactor z.snd ^ 2) ^ k := by
      rw [radialGram_eq_diagonal p hp b z, Matrix.det_diagonal]
      simp [Fintype.prod_sum_type]
    _ = _ := by
      unfold chartDensity
      rw [mul_pow, mul_pow]
      congr 1 <;> rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]

theorem sqrt_det_radialGram {k : ℕ} (p : E) (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) (z : RadialCoordinates p) :
    Real.sqrt (radialGram p b z).det = |z.fst| ^ k * chartDensity k z.snd := by
  rw [det_radialGram p hp b z]
  unfold chartDensity
  rw [Real.sqrt_sq_eq_abs, abs_mul, abs_pow,
    abs_of_pos (pow_pos (chartFactor_pos z.snd) k)]

/-- The actual square coordinate matrix of fderiv, with the same finite index
in source and target. The codomain frame is coordinate data, not a rank oracle. -/
def radialCoordinateMatrix {k : ℕ} (p : E)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (z : RadialCoordinates p) :
    Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ :=
  LinearMap.toMatrix (radialFrame p b).toBasis c.toBasis
    (fderiv ℝ (radialStereo p) z).toLinearMap

set_option backward.isDefEq.respectTransparency false in
theorem radialCoordinateMatrix_transpose_mul {k : ℕ} (p : E)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (z : RadialCoordinates p) :
    (radialCoordinateMatrix p b c z).transpose * radialCoordinateMatrix p b c z =
      radialGram p b z := by
  ext i j
  simp only [radialCoordinateMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, radialGram, Matrix.gram_apply]
  convert c.sum_inner_mul_inner
    (fderiv ℝ (radialStereo p) z (radialFrame p b i))
    (fderiv ℝ (radialStereo p) z (radialFrame p b j)) using 1
  apply Finset.sum_congr rfl
  intro a ha
  apply congrArg₂ (· * ·)
  · exact real_inner_comm _ _
  · rfl

/-- Absolute determinant of the actual square derivative matrix, for every
real radius. Positive-radius specialization removes the absolute value. -/
theorem abs_det_radialCoordinateMatrix {k : ℕ} (p : E) (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (z : RadialCoordinates p) :
    |(radialCoordinateMatrix p b c z).det| = |z.fst| ^ k * chartDensity k z.snd := by
  calc
    _ = Real.sqrt (((radialCoordinateMatrix p b c z).transpose *
        radialCoordinateMatrix p b c z).det) := by
      rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two, Real.sqrt_sq_eq_abs]
    _ = Real.sqrt (radialGram p b z).det := by
      rw [radialCoordinateMatrix_transpose_mul]
    _ = _ := sqrt_det_radialGram p hp b z

theorem abs_det_radialCoordinateMatrix_of_pos {k : ℕ} (p : E) (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (z : RadialCoordinates p)
    (hz : 0 < z.fst) :
    |(radialCoordinateMatrix p b c z).det| = z.fst ^ k * chartDensity k z.snd := by
  rw [abs_det_radialCoordinateMatrix p hp b c z, abs_of_pos hz]

end NumStability.Geometry.Sphere.Stereographic.Radial

end
