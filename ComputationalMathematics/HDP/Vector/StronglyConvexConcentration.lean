import ComputationalMathematics.Analysis.Convex.PrekopaLeindler.GaussianDominated
import ComputationalMathematics.Analysis.Convex.ExponentialTilt
import ComputationalMathematics.Analysis.Convex.SecondDerivative
import ComputationalMathematics.HDP.Vector.StronglyConvexDensity
import ComputationalMathematics.HDP.Scalar.SubGaussian.MGF
import ComputationalMathematics.HDP.Scalar.SubGaussian.Law
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic

/-!
# Dimension-free concentration from positive Hessian curvature

Finite-dimensional integral comparison bounds opposite exponential moments.
Jensen centers at the actual expectation, and the centered MGF controls the
intrinsic psi2 norm. Every finite dimension, arbitrary measurable realizations,
zero Lipschitz scale and the exact nonnegative optimal Lipschitz constant are
retained. Only actual local twice Frechet differentiability is required; no
continuity of second derivatives or concentration assumption is introduced.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal
namespace NumStability.HDP.Vector.StronglyConvexConcentration
open MeasureTheory Set
open scoped NNReal BigOperators
open NumStability.PrekopaLeindler.GaussianDominated
open NumStability.StrongConvexTilt

/-- Every linear Lipschitz tilt of a positively curved potential has a positive continuous Gaussian envelope. -/
lemma tilted_positive_gaussian_density (n : ℕ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (κ : ℝ) (hk : 0 < κ) (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) (lam : ℝ) :
    PositiveGaussianDensity n
      (fun x : Fin n → ℝ => Real.exp (lam * f (WithLp.toLp 2 x) - U (WithLp.toLp 2 x))) := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr (fun x => (hU x).continuousAt)
  have htc : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    PiLp.continuous_toLp 2 _
  refine ⟨Real.continuous_exp.comp (((hf.continuous.comp htc).const_mul lam).sub (hUc.comp htc)),
    fun _ => Real.exp_pos _, ?_⟩
  let B := |lam| * |f 0| + (‖fderiv ℝ U 0‖ ^ 2 / κ - U 0) + 2 * (lam ^ 2 * (L : ℝ) ^ 2 / κ)
  refine ⟨Real.exp B, Real.exp_pos _, κ / 8, by positivity, ?_⟩
  intro z
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 z
  have hn : ‖x‖ ^ 2 = ∑ i : Fin n, (z i) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, x, Real.norm_eq_abs, sq_abs]
  have hlip : |f x - f 0| ≤ (L : ℝ) * ‖x‖ := by
    simpa only [Real.dist_eq, dist_zero_right] using hf.dist_le_mul x 0
  have htri := abs_add_le (f x - f 0) (f 0)
  rw [sub_add_cancel] at htri
  have hg : |f x| ≤ |f 0| + (L : ℝ) * ‖x‖ := by linarith
  have hm : lam * f x ≤ |lam| * (|f 0| + (L : ℝ) * ‖x‖) := by
    calc
      _ ≤ |lam * f x| := le_abs_self _
      _ = |lam| * |f x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
  have hy := young_curvature (κ / 2) (|lam| * (L : ℝ)) ‖x‖ (by positivity)
  simp only [mul_pow, sq_abs, show 2 * (κ / 2) = κ by ring] at hy
  have hp := NumStability.positive_curvature_coercive U κ hk hU hDU hκ x
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← hn]
  change lam * f x - U x ≤ B + -(κ / 8) * ‖x‖ ^ 2
  dsimp [B]
  nlinarith

end NumStability.HDP.Vector.StronglyConvexConcentration

namespace NumStability.HDP.Vector.StronglyConvexConcentration
open MeasureTheory Set
open scoped NNReal BigOperators
open NumStability.PrekopaLeindler.GaussianDominated
open NumStability.StrongConvexTilt

/-- Positive scalar multiplication preserves the Gaussian-dominated density class. -/
lemma density_const_mul {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : PositiveGaussianDensity n f) (c : ℝ) (hc : 0 < c) :
    PositiveGaussianDensity n (fun x => c * f x) := by
  refine ⟨hf.continuous.const_mul c, fun x => mul_pos hc (hf.positive x), ?_⟩
  obtain ⟨A, hA, b, hb, hbound⟩ := hf.envelope
  refine ⟨c * A, mul_pos hc hA, b, hb, ?_⟩
  intro x
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hbound x) hc.le

/-- Opposite Lipschitz tilts satisfy the dimension-free moment-product bound for a normalized potential. -/
lemma raw_moment_product_bound (n : ℕ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (κ : ℝ) (hk : 0 < κ) (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hStrong : StrongConvexOn univ κ U)
    (hZ : (∫ x, Real.exp (-U x)) = 1)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) (lam : ℝ) :
    (∫ x, Real.exp (lam * f x - U x)) * (∫ x, Real.exp (-lam * f x - U x)) ≤
      Real.exp (lam ^ 2 * (L : ℝ) ^ 2 / κ) := by
  let C := lam ^ 2 * (L : ℝ) ^ 2 / (2 * κ)
  let F := fun x : Fin n → ℝ => Real.exp (lam * f (WithLp.toLp 2 x) - U (WithLp.toLp 2 x))
  let G := fun x : Fin n → ℝ => Real.exp (-lam * f (WithLp.toLp 2 x) - U (WithLp.toLp 2 x))
  let H := fun x : Fin n → ℝ => Real.exp C * Real.exp (-U (WithLp.toLp 2 x))
  have hF := tilted_positive_gaussian_density n U κ hk hU hDU hκ f L hf lam
  have hG := tilted_positive_gaussian_density n U κ hk hU hDU hκ f L hf (-lam)
  have hρ : PositiveGaussianDensity n (fun x : Fin n → ℝ => Real.exp (-U (WithLp.toLp 2 x))) := by
    simpa only [zero_mul, zero_sub] using tilted_positive_gaussian_density n U κ hk hU hDU hκ f L hf 0
  have hH := density_const_mul hρ (Real.exp C) (Real.exp_pos _)
  have hmid := midpoint_gaussian_dominated n F G H hF hG hH (by
    intro x y
    have heq : WithLp.toLp 2 (fun i => (x i + y i) / 2) =
        (1 / 2 : ℝ) • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) +
          (1 / 2 : ℝ) • (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) := by
      ext i
      change (x i + y i) / 2 = (1 / 2) * x i + (1 / 2) * y i
      ring
    have hm := tilted_density_midpoint U f κ hk hStrong L hf lam (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    apply hm.trans_eq
    dsimp [H, C]
    rw [heq, ← Real.exp_add]
    rfl)
  have htransport (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
      (∫ x : Fin n → ℝ, φ (WithLp.toLp 2 x)) = ∫ x, φ x :=
    (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding φ
  dsimp [F, G, H] at hmid
  rw [integral_const_mul,
    htransport (fun x => Real.exp (lam * f x - U x)),
    htransport (fun x => Real.exp (-lam * f x - U x)),
    htransport (fun x => Real.exp (-U x)), hZ, mul_one] at hmid
  have hp : 0 ≤ (∫ x, Real.exp (lam * f x - U x)) * (∫ x, Real.exp (-lam * f x - U x)) :=
    mul_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))
      (integral_nonneg (fun _ => (Real.exp_pos _).le))
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmid 2
  rw [Real.sq_sqrt hp] at hs
  have he : Real.exp C ^ 2 = Real.exp (lam ^ 2 * (L : ℝ) ^ 2 / κ) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    dsimp [C]
    ring
  rwa [he] at hs

end NumStability.HDP.Vector.StronglyConvexConcentration

namespace NumStability.HDP.Vector.StronglyConvexConcentration
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
open NumStability.PrekopaLeindler.GaussianDominated

/-- The actual measure with density exp(-U) against Euclidean volume. -/
def potentialMeasure {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))

/-- Integrate against the actual potential density. -/
lemma integral_potential {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ) (hU : Continuous U)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x, φ x ∂potentialMeasure U) = ∫ x, Real.exp (-U x) * φ x := by
  unfold potentialMeasure
  have hρ : Measurable (fun x => ENNReal.ofReal (Real.exp (-U x))) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hρ
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- Probability normalization is exactly unit integral of the density. -/
lemma potential_normalization {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : Continuous U) [IsProbabilityMeasure (potentialMeasure U)] :
    (∫ x, Real.exp (-U x)) = 1 := by
  have h := integral_potential U hU (fun _ => 1)
  simpa using h.symm

/-- Every Lipschitz exponential tilt is integrable under the potential measure. -/
lemma integrable_exp_mul_potential (n : ℕ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (κ : ℝ) (hk : 0 < κ) (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) (lam : ℝ) :
    Integrable (fun x => Real.exp (lam * f x)) (potentialMeasure U) := by
  have hp := (tilted_positive_gaussian_density n U κ hk hU hDU hκ f L hf lam).integrable
  have hr : Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (lam * f x - U x)) volume :=
    ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding).mp hp
  have hUc : Continuous U := continuous_iff_continuousAt.mpr (fun x => (hU x).continuousAt)
  unfold potentialMeasure
  have hρ : Measurable (fun x => ENNReal.ofReal (Real.exp (-U x))) := by fun_prop
  apply (integrable_withDensity_iff_integrable_smul' hρ
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  convert hr using 1
  funext x
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
  congr 1
  ring

/-- The actual centered MGF has Gaussian proxy L squared over the curvature, without a dimension factor. -/
lemma centered_mgf_bound (n : ℕ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    [IsProbabilityMeasure (potentialMeasure U)]
    (κ : ℝ) (hk : 0 < κ) (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) (lam : ℝ) :
    (∫ x, Real.exp (lam * (f x - ∫ y, f y ∂potentialMeasure U)) ∂potentialMeasure U) ≤
      Real.exp (lam ^ 2 * (L : ℝ) ^ 2 / κ) := by
  let μ := potentialMeasure U
  let m := ∫ x, f x ∂μ
  have hUc : Continuous U := continuous_iff_continuousAt.mpr (fun x => (hU x).continuousAt)
  have hfi : Integrable f μ :=
    NumStability.HDP.Vector.StronglyConvexDensity.positive_curvature_lipschitz_integrable
      n U κ hk hU hDU hκ f L hf
  have hexp (t : ℝ) : Integrable (fun x => Real.exp (t * f x)) μ :=
    integrable_exp_mul_potential n U κ hk hU hDU hκ f L hf t
  have hmom (t : ℝ) : (∫ x, Real.exp (t * f x) ∂μ) = ∫ x, Real.exp (t * f x - U x) := by
    rw [integral_potential U hUc]
    congr 1
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod := raw_moment_product_bound n U κ hk hU hDU hκ
    (NumStability.strongConvexOn_of_second_fderiv U κ hU hDU hκ)
    (potential_normalization U hUc) f L hf lam
  rw [← hmom lam, ← hmom (-lam)] at hprod
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall (fun x => mem_univ ((-lam) * f x)))
    (hfi.const_mul (-lam)) (hexp (-lam))
  rw [integral_const_mul] at hj
  have hA : 0 ≤ ∫ x, Real.exp (lam * f x) ∂μ := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hc : (∫ x, Real.exp (lam * (f x - m)) ∂μ) =
      (∫ x, Real.exp (lam * f x) ∂μ) * Real.exp (-lam * m) := by
    rw [← integral_mul_const]
    congr 1
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hc]
  exact (mul_le_mul_of_nonneg_left hj hA).trans hprod

end NumStability.HDP.Vector.StronglyConvexConcentration

namespace NumStability.HDP.Vector.StronglyConvexConcentration
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open NumStability.HDP.Scalar.SubGaussian

/-- The centered Lipschitz image has the concrete sub-Gaussian MGF proxy, including zero scale. -/
lemma centered_hasSubgaussianMGF (n : ℕ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    [IsProbabilityMeasure (potentialMeasure U)]
    (κ : ℝ) (hk : 0 < κ) (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂potentialMeasure U)
      ⟨2 * (L : ℝ) ^ 2 / κ, by positivity⟩ (potentialMeasure U) := by
  constructor
  · intro t
    have hi := (integrable_exp_mul_potential n U κ hk hU hDU hκ f L hf t).mul_const
      (Real.exp (-t * ∫ y, f y ∂potentialMeasure U))
    convert hi using 1
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  · intro t
    change (∫ x, Real.exp (t * (f x - ∫ y, f y ∂potentialMeasure U)) ∂potentialMeasure U) ≤
      Real.exp ((2 * (L : ℝ) ^ 2 / κ) * t ^ 2 / 2)
    apply (centered_mgf_bound n U κ hk hU hDU hκ f L hf t).trans_eq
    congr 1
    ring

/-- Positive curvature controls the actual centered intrinsic sub-Gaussian norm in every finite dimension. -/
lemma potential_centered_psiTwo (n : ℕ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    [IsProbabilityMeasure (potentialMeasure U)]
    (κ : ℝ) (hk : 0 < κ) (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    Integrable f (potentialMeasure U) ∧
    IsSubGaussian (potentialMeasure U) (fun x => f x - ∫ y, f y ∂potentialMeasure U) ∧
    PsiTwoNorm (potentialMeasure U) (fun x => f x - ∫ y, f y ∂potentialMeasure U) ≤
      ENNReal.ofReal (((4096 * Real.exp 1) * Real.sqrt 2) * (L : ℝ) / Real.sqrt κ) := by
  have hi : Integrable f (potentialMeasure U) :=
    NumStability.HDP.Vector.StronglyConvexDensity.positive_curvature_lipschitz_integrable
    n U κ hk hU hDU hκ f L hf
  have hm : (∫ x, (f x - ∫ y, f y ∂potentialMeasure U) ∂potentialMeasure U) = 0 := by
    rw [integral_sub hi (integrable_const (μ := potentialMeasure U) _)]
    simp
  have hb := psiTwoNorm_le_of_centered_mgf (hf.continuous.measurable.sub measurable_const)
    (centered_hasSubgaussianMGF n U κ hk hU hDU hκ f L hf) hm
  have hs : Real.sqrt (2 * (L : ℝ) ^ 2 / κ) = Real.sqrt 2 * (L : ℝ) / Real.sqrt κ := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (L : ℝ) from L.property)]
  change PsiTwoNorm (potentialMeasure U) (fun x => f x - ∫ y, f y ∂potentialMeasure U) ≤
    ENNReal.ofReal ((4096 * Real.exp 1) * Real.sqrt (2 * (L : ℝ) ^ 2 / κ)) at hb
  rw [hs] at hb
  have hb' : PsiTwoNorm (potentialMeasure U) (fun x => f x - ∫ y, f y ∂potentialMeasure U) ≤
      ENNReal.ofReal (((4096 * Real.exp 1) * Real.sqrt 2) * (L : ℝ) / Real.sqrt κ) := by
    convert hb using 1
    congr 1
    ring
  exact ⟨hi, isSubGaussian_iff_psiTwoNorm_finite.mpr (hb'.trans_lt ENNReal.ofReal_lt_top), hb'⟩

end NumStability.HDP.Vector.StronglyConvexConcentration

namespace NumStability.HDP.Vector.StronglyConvexConcentration
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open NumStability.HDP.Scalar.SubGaussian
open NumStability.HDP.Metric.LipschitzConstants

/-- The actual coordinate Hessian lower bound gives concentration for arbitrary measurable realizations at the exact nonnegative optimal Lipschitz scale. -/
lemma hessian_realization_optimal_bound (n : ℕ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (κ : ℝ) (hk : 0 < κ)
    (hnear : ∀ x, ∀ᶠ y in nhds x, DifferentiableAt ℝ U y)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hM : ∀ x, Matrix.PosSemidef
      (NumStability.HDP.Metric.Hessian.secondDerivativeMatrix U x
        (fun i => EuclideanSpace.single i 1) - κ • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin n)) (hX : Measurable X) (hLaw : HasLaw X (potentialMeasure U) P)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hne : (nonnegativeAdmissible f).Nonempty) :
    Integrable (fun ω => f (X ω)) P ∧
    IsSubGaussian P (fun ω => f (X ω) - ∫ η, f (X η) ∂P) ∧
    PsiTwoNorm P (fun ω => f (X ω) - ∫ η, f (X η) ∂P) ≤
      ENNReal.ofReal (((4096 * Real.exp 1) * Real.sqrt 2) * sInf (nonnegativeAdmissible f) / Real.sqrt κ) := by
  let : IsProbabilityMeasure (potentialMeasure U) := hLaw.isProbabilityMeasure_iff.mp inferInstance
  have hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v := by
    intro x v
    apply NumStability.BilinearMatrix.diagonal_bound_of_matrix_posSemidef
      (fderiv ℝ (fderiv ℝ U) x) κ _ v
    simpa only [NumStability.BilinearMatrix.coordinateMatrix,
      NumStability.HDP.Metric.Hessian.secondDerivativeMatrix] using! hM x
  let L : ℝ≥0 := ⟨sInf (nonnegativeAdmissible f), sInf_nonnegativeAdmissible_nonneg f hne⟩
  have hf : LipschitzWith L f := lipschitzWith_sInf_nonnegativeAdmissible f hne
  obtain ⟨hi, _, hb⟩ := potential_centered_psiTwo n U κ hk
    (fun x => (hnear x).self_of_nhds) hDU hκ f L hf
  have hmean : (∫ ω, f (X ω) ∂P) = ∫ x, f x ∂potentialMeasure U :=
    hLaw.integral_comp hf.continuous.measurable.aestronglyMeasurable
  have hp : MeasurePreserving X P (potentialMeasure U) := ⟨hX, hLaw.map_eq⟩
  have hbound : PsiTwoNorm P (fun ω => f (X ω) - ∫ η, f (X η) ∂P) ≤
      ENNReal.ofReal (((4096 * Real.exp 1) * Real.sqrt 2) * sInf (nonnegativeAdmissible f) / Real.sqrt κ) := by
    rw [hmean, psiTwoNorm_comp_hasLaw (f := fun x => f x - ∫ y, f y ∂potentialMeasure U) hX hLaw
      (hf.continuous.measurable.sub measurable_const)]
    exact hb
  exact ⟨hp.integrable_comp_of_integrable hi,
    isSubGaussian_iff_psiTwoNorm_finite.mpr (hbound.trans_lt ENNReal.ofReal_lt_top), hbound⟩

end NumStability.HDP.Vector.StronglyConvexConcentration

