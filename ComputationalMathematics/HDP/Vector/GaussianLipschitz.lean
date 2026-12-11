import ComputationalMathematics.HDP.Vector.JointProjectiveLimit
import ComputationalMathematics.HDP.Vector.GaussianDensity
import ComputationalMathematics.HDP.Metric.Sphere.CoordinateProjection
import ComputationalMathematics.HDP.Metric.Sphere.LipschitzConcentration
import ComputationalMathematics.HDP.Scalar.SubGaussianCentering
import ComputationalMathematics.HDP.Scalar.SubGaussian.Limits
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Dimension-free Gaussian concentration for Lipschitz functions

Joint projections of growing uniform spheres converge to the Gaussian law.
Actual sphere concentration supplies a common exponential-square bound;
bounded means, Fatou's lemma and recentering give concentration about the
actual Gaussian expectation. All finite dimensions and zero Lipschitz scale
are included, with one universal constant before every parameter.
-/

noncomputable section
namespace NumStability.HDP.Vector.GaussianLipschitz
open NumStability.HDP.Scalar.SubGaussian.Limits
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
open NumStability.HDP.Metric.Sphere
open NumStability.EuclideanProjection
open NumStability.HDP.Scalar.SubGaussian
open NumStability.HDP.Vector.Spherical.ProjectiveLimit
/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The projection of `ℝ^(d + n + 1)` onto its first `n` coordinates. -/
def prefixE (n d : ℕ) (x : E (d+n+1)) : E n := NumStability.HDP.Vector.Spherical.JointProjectiveLimit.prefixProjection n d (WithLp.ofLp x)

theorem prefixE_norm_eq_mask (n d : ℕ) (x : E (d+n+1)) :
    ‖prefixE n d x‖ = ‖coordinateMask (firstCoordinates (d+n+1) n (by omega)) x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, coordinateMask_norm_sq]
  unfold firstCoordinates
  rw [Finset.sum_image]
  · simp only [prefixE, NumStability.HDP.Vector.Spherical.JointProjectiveLimit.prefixProjection, Real.norm_eq_abs, sq_abs]
    rfl
  · intro i hi j hj hij
    exact Fin.castLE_injective _ hij

theorem prefixE_norm_le (n d : ℕ) (x : E (d+n+1)) : ‖prefixE n d x‖ ≤ ‖x‖ := by
  rw [prefixE_norm_eq_mask]
  exact coordinateMask_norm_le _ _

theorem prefixE_sub (n d : ℕ) (x y : E (d+n+1)) :
    prefixE n d (x-y)=prefixE n d x-prefixE n d y := by
  ext i
  rfl

theorem prefixE_lipschitz (n d : ℕ) : LipschitzWith 1 (prefixE n d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← prefixE_sub]
  exact prefixE_norm_le n d (x-y)

/-- The normalized area measure on the sphere of radius `√(d + n + 1)` in `ℝ^(d + n + 1)`. -/
def sphereArea (n d : ℕ) := sqrtDimensionArea (d+n+1) (by omega)
/-- The first `n` coordinates of a point on the sphere of radius `√(d + n + 1)` in
`ℝ^(d + n + 1)`. -/
def spherePrefix (n d : ℕ) (x : RadiusSphere (E (d+n+1)) (Real.sqrt ((d+n+1:ℕ):ℝ))) : E n :=
  prefixE n d x.val

instance sphereArea_probability (n d : ℕ) : IsProbabilityMeasure (sphereArea n d) :=
  RadialScaling.area_probability (by omega) _ (RadialScaling.sqrt_dimension_pos (by omega))

theorem spherePrefix_lipschitz (n d : ℕ) : LipschitzWith 1 (spherePrefix n d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (prefixE_lipschitz n d).dist_le_mul x.val y.val
  simpa only [NNReal.coe_one, one_mul] using! h

theorem spherePrefix_hasLaw (n d : ℕ) :
    HasLaw (spherePrefix n d) (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.sphericalPrefixMeasure n d) (sphereArea n d) := by
  have hraw : HasLaw (RadialScaling.radiusSphereCoordinates (d+n+1) (Real.sqrt ((d+n+1:ℕ):ℝ)))
      (NumStability.HDP.Vector.Spherical.sphericalVectorMeasure (d+n+1)) (sphereArea n d) := by
    refine ⟨(RadialScaling.continuous_radiusSphereCoordinates _ _).measurable.aemeasurable, ?_⟩
    exact RadialScaling.sqrtDimensionArea_coordinate_map (by omega)
  have hp : HasLaw (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.prefixProjection n d) (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.sphericalPrefixMeasure n d)
      (NumStability.HDP.Vector.Spherical.sphericalVectorMeasure (d+n+1)) :=
    ⟨(NumStability.HDP.Vector.Spherical.JointProjectiveLimit.measurable_prefixProjection n d).aemeasurable, rfl⟩
  exact hp.fun_comp hraw

theorem spherePrefix_square_integrable (n d : ℕ) :
    Integrable (fun x => ‖spherePrefix n d x‖^2) (sphereArea n d) := by
  simpa only [spherePrefix, prefixE_norm_eq_mask] using!
    coordinateNorm_square_integrable (d+n+1) (by omega)
      (firstCoordinates (d+n+1) n (by omega))

theorem spherePrefix_secondMoment (n d : ℕ) :
    (∫ x, ‖spherePrefix n d x‖^2 ∂sphereArea n d) = (n:ℝ) := by
  have h := coordinateNorm_secondMoment (d+n+1) (by omega)
      (firstCoordinates (d+n+1) n (by omega))
  rw [firstCoordinates_card] at h
  simpa only [spherePrefix, prefixE_norm_eq_mask, sphereArea] using h

theorem spherePrefix_norm_integral_bound (n d : ℕ) :
    Integrable (fun x => ‖spherePrefix n d x‖) (sphereArea n d) ∧
      (∫ x, ‖spherePrefix n d x‖ ∂sphereArea n d) ≤ n+1 := by
  have hdom : Integrable (fun x => ‖spherePrefix n d x‖^2 + 1) (sphereArea n d) :=
    (spherePrefix_square_integrable n d).add (integrable_const 1)
  have hle : ∀ x, ‖spherePrefix n d x‖ ≤ ‖spherePrefix n d x‖^2 + 1 := by
    intro x
    nlinarith [sq_nonneg (‖spherePrefix n d x‖-1)]
  have hInt : Integrable (fun x => ‖spherePrefix n d x‖) (sphereArea n d) := by
    apply hdom.mono' ((spherePrefix_lipschitz n d).continuous.measurable.norm.aestronglyMeasurable)
    exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hle x)
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ x, ‖spherePrefix n d x‖^2 + 1 ∂sphereArea n d :=
      integral_mono_ae hInt hdom (ae_of_all _ hle)
    _ = n+1 := by rw [integral_add (spherePrefix_square_integrable n d) (integrable_const 1), spherePrefix_secondMoment]; simp

theorem lipschitz_growth {n : ℕ} {f : E n → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (x : E n) :
    ‖f x‖ ≤ |f 0|+(L:ℝ)*‖x‖ := by
  have hdist := hf.dist_le_mul x 0
  have htriangle := norm_add_le (f x-f 0) (f 0)
  simp only [dist_eq_norm, sub_zero] at hdist
  simp only [Real.norm_eq_abs] at hdist htriangle ⊢
  simpa only [sub_add_cancel] using htriangle.trans (by linarith)

theorem sphere_mean_bound (n d : ℕ) (f : E n → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    Integrable (fun x => f (spherePrefix n d x)) (sphereArea n d) ∧
    |∫ x, f (spherePrefix n d x) ∂sphereArea n d| ≤ |f 0|+(L:ℝ)*(n+1) := by
  have hi := spherePrefix_norm_integral_bound n d
  have hdom : Integrable (fun x => |f 0|+(L:ℝ)*‖spherePrefix n d x‖) (sphereArea n d) :=
    (integrable_const _).add (hi.1.const_mul _)
  have hInt : Integrable (fun x => f (spherePrefix n d x)) (sphereArea n d) :=
    hdom.mono' ((hf.comp (spherePrefix_lipschitz n d)).continuous.measurable.aestronglyMeasurable)
      (ae_of_all _ (fun x => lipschitz_growth hf _))
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ x, ‖f (spherePrefix n d x)‖ ∂sphereArea n d := norm_integral_le_integral_norm _
    _ ≤ ∫ x, |f 0|+(L:ℝ)*‖spherePrefix n d x‖ ∂sphereArea n d :=
      integral_mono_ae hInt.norm hdom (ae_of_all _ (fun x => lipschitz_growth hf _))
    _ = |f 0|+(L:ℝ)*(∫ x, ‖spherePrefix n d x‖ ∂sphereArea n d) := by
      rw [integral_add (integrable_const _) (hi.1.const_mul _), integral_const_mul]
      simp
    _ ≤ _ := by gcongr; exact hi.2

end NumStability.HDP.Vector.GaussianLipschitz

namespace NumStability.HDP.Vector.GaussianLipschitz
open NumStability.HDP.Scalar.SubGaussian.Limits
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Scalar.SubGaussian
open NumStability.HDP.Vector.Spherical.ProjectiveLimit

/-- The mean of `f` over the first `n` coordinates of a uniform point on the sphere of radius
`√(d + n + 1)` in `ℝ^(d + n + 1)`. -/
def sphereMean (n : ℕ) (f : E n → ℝ) (d : ℕ) : ℝ :=
  ∫ x, f (spherePrefix n d x) ∂sphereArea n d

theorem uniform_common_centered_gauge :
    ∃ C : ℝ, 0<C ∧ ∀ (n d : ℕ) (f : E n → ℝ) (L : ℝ≥0), LipschitzWith L f →
      PsiTwoNorm infiniteStandardGaussianMeasure
        (fun ω => f (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.scaledCommonPrefix n d ω)-sphereMean n f d) ≤
        ENNReal.ofReal (C*(L:ℝ)) := by
  obtain ⟨C,hC,hSphere⟩ := Concentration.canonical_sphere_mean_psiTwo
  refine ⟨C,hC,?_⟩
  intro n d f L hf
  have hg : LipschitzWith L (fun x => f (spherePrefix n d x)) := by
    simpa only [mul_one] using! hf.comp (spherePrefix_lipschitz n d)
  have hbound := (hSphere (d+n+1) (by omega) (fun x => f (spherePrefix n d x)) L hg).2
  have hmeas := hf.continuous.measurable.sub (measurable_const : Measurable (fun _ : E n => sphereMean n f d))
  calc
    _ = PsiTwoNorm (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.sphericalPrefixMeasure n d)
        (fun z => f z-sphereMean n f d) :=
      psiTwoNorm_comp_hasLaw
        (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.measurable_scaledCommonPrefix n d)
        (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.scaledCommonPrefix_hasLaw_sphericalPrefix n d) hmeas
    _ = PsiTwoNorm (sphereArea n d) (fun x => f (spherePrefix n d x)-sphereMean n f d) :=
      (psiTwoNorm_comp_hasLaw (spherePrefix_lipschitz n d).continuous.measurable (spherePrefix_hasLaw n d) hmeas).symm
    _ ≤ _ := hbound

/-- An actual center at the uniform limiting scale, from sphere concentration
and the genuine joint Gaussian/spherical coupling. -/
theorem exists_uniform_limit_center :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (f : E n → ℝ) (L : ℝ≥0), LipschitzWith L f → 0<(L:ℝ) →
      ∃ c : ℝ, SubGaussianSquarePoint infiniteStandardGaussianMeasure
        (fun ω => f (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.fixedGaussianPrefix n ω)-c)
        (2*C*(L:ℝ)) := by
  obtain ⟨C,hC,hgauge⟩ := uniform_common_centered_gauge
  refine ⟨C,hC,?_⟩
  intro n f L hf hL
  let X : ℕ → (ℕ → ℝ) → ℝ := fun d ω =>
    f (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.scaledCommonPrefix n d ω)
  let Y : (ℕ → ℝ) → ℝ := fun ω =>
    f (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.fixedGaussianPrefix n ω)
  let M : ℝ := |f 0|+(L:ℝ)*(n+1)
  let K : ℝ := 2*C*(L:ℝ)
  have hX : ∀ d, Measurable (X d) := fun d => hf.continuous.measurable.comp
    (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.measurable_scaledCommonPrefix n d)
  have hY : Measurable Y := hf.continuous.measurable.comp
    (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.measurable_fixedGaussianPrefix n)
  have hlim : ∀ᵐ ω ∂infiniteStandardGaussianMeasure,
      Tendsto (fun d => X d ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [NumStability.HDP.Vector.Spherical.JointProjectiveLimit.scaledCommonPrefix_tendsto_ae n] with ω hω
    exact hf.continuous.continuousAt.tendsto.comp hω
  have hcenters : ∀ d, sphereMean n f d ∈ Icc (-M) M := by
    intro d
    exact abs_le.mp (sphere_mean_bound n d f L hf).2
  have hbound : ∀ d, (∫⁻ ω, ENNReal.ofReal (Real.exp ((X d ω-sphereMean n f d)^2/K^2))
        ∂infiniteStandardGaussianMeasure) ≤ 2 := by
    intro d
    have h := lintegral_exp_square_of_gauge_le infiniteStandardGaussianMeasure
      (fun ω => X d ω-sphereMean n f d) (C*(L:ℝ)) (mul_pos hC hL) (hgauge n d f L hf)
    simpa only [K, mul_assoc] using h
  obtain ⟨c,hc,hcbound⟩ := NumStability.HDP.Scalar.SubGaussian.Limits.exists_center_of_ae_limit
    infiniteStandardGaussianMeasure X Y (sphereMean n f) M K hX hlim hcenters hbound
  refine ⟨c,?_⟩
  exact squarePoint_of_lintegral_exp_bound infiniteStandardGaussianMeasure
    (fun ω => Y ω-c) K (hY.sub measurable_const) (by dsimp [K]; positivity) hcbound

end NumStability.HDP.Vector.GaussianLipschitz

namespace NumStability.HDP.Vector.GaussianLipschitz
open NumStability.HDP.Scalar.SubGaussian.Limits
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
open NumStability.HDP.Scalar.SubGaussian
open NumStability.HDP.Vector.Spherical.ProjectiveLimit

/-- Global Lipschitz functions are integrable for the actual canonical finite
Gaussian law, by linear growth and ordinary Gaussian first moments. -/
theorem integrable_gaussian_lipschitz (n : ℕ) (f : E n → ℝ) (L : ℝ≥0)
    (hf : LipschitzWith L f) : Integrable f (NumStability.standardGaussianEuclideanMeasure n) := by
  let : IsProbabilityMeasure (NumStability.standardGaussianEuclideanMeasure n) :=
    NumStability.HDP.Vector.GaussianDensity.euclideanGaussian_isProbabilityMeasure n
  have hi : Integrable (fun x : E n => x) (NumStability.standardGaussianEuclideanMeasure n) :=
    IsGaussian.integrable_fun_id
  have hdom : Integrable (fun x : E n => |f 0|+(L:ℝ)*‖x‖)
      (NumStability.standardGaussianEuclideanMeasure n) :=
    (integrable_const _).add (hi.norm.const_mul _)
  exact hdom.mono' hf.continuous.measurable.aestronglyMeasurable
    (ae_of_all _ (fun x => lipschitz_growth hf x))

/-- Dimension-free Gaussian Lipschitz concentration derived from actual sphere
concentration and the proved joint spherical/Gaussian coupling. All finite
Gaussian dimensions and zero Lipschitz scale are included. -/
theorem gaussian_lipschitz_mean_psiTwo :
    ∃ D : ℝ, 0<D ∧ ∀ (n : ℕ) (f : E n → ℝ) (L : ℝ≥0), LipschitzWith L f →
      Integrable f (NumStability.standardGaussianEuclideanMeasure n) ∧
      PsiTwoNorm (NumStability.standardGaussianEuclideanMeasure n)
        (fun x => f x - ∫ y, f y ∂NumStability.standardGaussianEuclideanMeasure n) ≤
        ENNReal.ofReal (D*(L:ℝ)) := by
  obtain ⟨C,hC,hlimit⟩ := exists_uniform_limit_center
  obtain ⟨B,hB,hrecenter⟩ := centeredSubGaussianPsiTwoNorm_uniform
  let D : ℝ := 2*B*C
  have hBpos : 0<B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro n f L hf
  have hInt := integrable_gaussian_lipschitz n f L hf
  let : IsProbabilityMeasure (NumStability.standardGaussianEuclideanMeasure n) :=
    NumStability.HDP.Vector.GaussianDensity.euclideanGaussian_isProbabilityMeasure n
  refine ⟨hInt,?_⟩
  by_cases hL : L=0
  · subst L
    have hconst : ∀ x, f x=f 0 := by
      intro x
      have h := hf.dist_le_mul x 0
      simp only [NNReal.coe_zero, zero_mul] at h
      exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
    have hzero : (fun x => f x-∫ y, f y ∂NumStability.standardGaussianEuclideanMeasure n) =
        (fun _ : E n => (0:ℝ)) := by
      funext x
      simp only [hconst]
      simp
    rw [hzero]
    simpa only [NNReal.coe_zero, mul_zero, ENNReal.ofReal_zero, PsiTwoNorm] using
      (le_of_eq (psiTwoGauge_zero (μ := NumStability.standardGaussianEuclideanMeasure n)))
  · have hLpos : 0<(L:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hL : 0<L)
    obtain ⟨c,hpoint⟩ := hlimit n f L hf hLpos
    let Y : (ℕ → ℝ) → ℝ := fun ω =>
      f (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.fixedGaussianPrefix n ω)
    let Z : (ℕ → ℝ) → ℝ := fun ω => Y ω-c
    have hSub : IsSubGaussian infiniteStandardGaussianMeasure Z :=
      ⟨hpoint.1,2*C*(L:ℝ),by positivity,hpoint⟩
    have hcenter := hrecenter hSub
    have hYInt : Integrable Y infiniteStandardGaussianMeasure :=
      ((NumStability.HDP.Vector.Spherical.JointProjectiveLimit.fixedGaussianPrefix_hasLaw n).measurePreserving
        (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.measurable_fixedGaussianPrefix n)).integrable_comp_of_integrable hInt
    have hmean : (∫ ω, Y ω ∂infiniteStandardGaussianMeasure) =
        ∫ y, f y ∂NumStability.standardGaussianEuclideanMeasure n :=
      (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.fixedGaussianPrefix_hasLaw n).integral_comp
        hf.continuous.measurable.aestronglyMeasurable
    have hZmean : (∫ ω, Z ω ∂infiniteStandardGaussianMeasure) =
        (∫ ω, Y ω ∂infiniteStandardGaussianMeasure)-c := by
      dsimp [Z]
      rw [integral_sub hYInt (integrable_const c)]
      simp
    have hfunc : (fun ω => Z ω-∫ z, Z z ∂infiniteStandardGaussianMeasure) =
        (fun ω => Y ω-∫ z, Y z ∂infiniteStandardGaussianMeasure) := by
      funext ω
      rw [hZmean]
      dsimp [Z]
      ring
    rw [hfunc] at hcenter
    have hpointbound : PsiTwoNorm infiniteStandardGaussianMeasure Z ≤
        ENNReal.ofReal (2*C*(L:ℝ)) := psiTwoGauge_le_of_squarePoint hpoint
    have hlaw := psiTwoNorm_comp_hasLaw
      (f := fun x => f x - ∫ y, f y ∂NumStability.standardGaussianEuclideanMeasure n)
      (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.measurable_fixedGaussianPrefix n)
      (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.fixedGaussianPrefix_hasLaw n)
      (hf.continuous.measurable.sub
        (measurable_const : Measurable (fun _ : E n => ∫ y, f y ∂NumStability.standardGaussianEuclideanMeasure n)))
    rw [←hlaw,←hmean]
    calc
      _ ≤ ENNReal.ofReal B * PsiTwoNorm infiniteStandardGaussianMeasure Z := hcenter.2
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (2*C*(L:ℝ)) := mul_le_mul_right hpointbound _
      _ = _ := by
        rw [← ENNReal.ofReal_mul hBpos.le]
        congr 1
        dsimp [D]
        ring

end NumStability.HDP.Vector.GaussianLipschitz
