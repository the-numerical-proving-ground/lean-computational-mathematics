import ComputationalMathematics.HDP.Vector.ProjectiveLimit
import ComputationalMathematics.HDP.Vector.GaussianNormConcentration
import Mathlib.Tactic

/-!
# Joint Gaussian limits of projected uniform spheres

A common sequence of independent standard Gaussian coordinates couples the
fixed finite prefix with the corresponding projection of a growing sphere.
The actual canonical projected spherical probability laws converge weakly
to the joint standard Gaussian law. Relative-radius tail and deterministic
normalization-error estimates are also provided.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace NumStability.HDP.Vector.Spherical.JointProjectiveLimit

open NumStability.HDP.Vector
open NumStability.HDP.Vector.Gaussian
open NumStability.HDP.Vector.Spherical
open NumStability.HDP.Vector.Spherical.ProjectiveLimit

/-- Relative-radius concentration is an exact specialization of the actual
standard Gaussian norm theorem. The exponent retains the ambient dimension. -/
theorem relative_radius_tail :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 ≤ δ →
      (NumStability.standardGaussianVectorMeasure N).real
          {x | |NumStability.vecNorm2 x / Real.sqrt N - 1| ≥ δ} ≤
        2 * Real.exp (-(c * δ ^ 2 * N)) := by
  obtain ⟨c, hc, htail⟩ := standardGaussianEuclideanNormDeviation_tail
  refine ⟨c, hc, ?_⟩
  intro N hN δ hδ
  let : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hevent : {x : Fin N → ℝ | |NumStability.vecNorm2 x / Real.sqrt N - 1| ≥ δ} =
      {x | |NumStability.vecNorm2 x - Real.sqrt N| ≥ δ * Real.sqrt N} := by
    ext x
    change δ ≤ |NumStability.vecNorm2 x / Real.sqrt N - 1| ↔
      δ * Real.sqrt N ≤ |NumStability.vecNorm2 x - Real.sqrt N|
    rw [div_sub_one hs.ne', abs_div, abs_of_pos hs]
    exact le_div_iff₀ hs
  rw [hevent]
  have h := htail (fun (i : Fin N) (x : Fin N → ℝ) => x i)
    (fun i => measurable_pi_apply i) (canonical_isStandardNormal N)
    (t := δ * Real.sqrt N) (mul_nonneg hδ hs.le)
  convert h using 1
  congr 2
  rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)]
  ring

/-- Exact vector normalization error; no probability assumption. -/
theorem scaled_vector_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s r : ℝ) (z : E) :
    ‖(s / r) • z - z‖ = |s / r - 1| * ‖z‖ := by
  rw [show (s / r) • z - z = (s / r - 1) • z by module,
    norm_smul, Real.norm_eq_abs]

/-- On the half-radius shell, relative radial error controls each fixed
projection's normalization error using its own norm. -/
theorem scaled_vector_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s r δ : ℝ) (z : E) (hs : 0 < s) (hr : s / 2 ≤ r)
    (hδ : 0 ≤ δ) (hrel : |r / s - 1| ≤ δ) :
    ‖(s / r) • z - z‖ ≤ 2 * δ * ‖z‖ := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hid : s / r - 1 = -(r / s - 1) * (s / r) := by
    field_simp
    ring
  have hsr : s / r ≤ 2 := (div_le_iff₀ hrpos).mpr (by linarith)
  have habs : |s / r - 1| ≤ 2 * δ := by
    rw [hid, abs_mul, abs_neg, abs_of_pos (div_pos hs hrpos)]
    calc
      |r / s - 1| * (s / r) ≤ δ * 2 :=
        mul_le_mul hrel hsr (div_pos hs hrpos).le hδ
      _ = 2 * δ := by ring
  rw [scaled_vector_error]
  exact mul_le_mul_of_nonneg_right habs (norm_nonneg z)

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Fixed firstn Gaussian coordinates on the existing genuine common iid law. -/
def fixedGaussianPrefix (n : ℕ) (ω : ℕ → ℝ) : E n :=
  WithLp.toLp 2 (fun i : Fin n => ω i)

theorem measurable_fixedGaussianPrefix (n : ℕ) : Measurable (fixedGaussianPrefix n) := by
  unfold fixedGaussianPrefix
  fun_prop

theorem fixedGaussianPrefix_hasLaw (n : ℕ) :
    HasLaw (fixedGaussianPrefix n) (NumStability.standardGaussianEuclideanMeasure n)
      infiniteStandardGaussianMeasure := by
  have hraw : IsStandardNormal infiniteStandardGaussianMeasure
      (fun i : Fin n => fun ω : ℕ → ℝ => ω i) := by
    apply isStandardNormal_iff_iIndepFun_hasLaw.mpr
    constructor
    · have hindep : iIndepFun (fun i : ℕ => fun ω : ℕ → ℝ => ω i)
          infiniteStandardGaussianMeasure := by
        unfold infiniteStandardGaussianMeasure
        exact iIndepFun_infinitePi (fun _ => measurable_id)
      exact iIndepFun.precomp (g := fun i : Fin n => (i : ℕ)) Fin.val_injective hindep
    · intro i
      exact coordinate_hasStandardNormalLaw i
  have hto : HasLaw (WithLp.toLp 2 : (Fin n → ℝ) → E n)
      (NumStability.standardGaussianEuclideanMeasure n)
      (NumStability.standardGaussianVectorMeasure n) := by
    exact ⟨(WithLp.measurable_toLp 2 _).aemeasurable, rfl⟩
  simpa only [fixedGaussianPrefix, Function.comp_def] using! hto.fun_comp hraw

/-- Ambient dimension isd+n+1, so every fixed prefix coordinate genuinely fits. -/
def scaledCommonPrefix (n d : ℕ) (ω : ℕ → ℝ) : E n :=
  gaussianRadiusScale (d + n) ω • fixedGaussianPrefix n ω

theorem measurable_scaledCommonPrefix (n d : ℕ) : Measurable (scaledCommonPrefix n d) := by
  exact (measurable_gaussianRadiusScale (d + n)).smul (measurable_fixedGaussianPrefix n)

/-- Actual joint convergence on the common iid space, for every fixed finiten. -/
theorem scaledCommonPrefix_tendsto_ae (n : ℕ) :
    ∀ᵐ ω ∂infiniteStandardGaussianMeasure,
      Tendsto (fun d => scaledCommonPrefix n d ω) atTop (𝓝 (fixedGaussianPrefix n ω)) := by
  filter_upwards [gaussianRadiusScale_tendsto_one_ae] with ω hω
  have h := (hω.comp (tendsto_add_atTop_nat n)).smul_const (fixedGaussianPrefix n ω)
  simpa only [scaledCommonPrefix, one_smul] using! h

theorem scaledCommonPrefix_tendstoInMeasure (n : ℕ) :
    TendstoInMeasure infiniteStandardGaussianMeasure (scaledCommonPrefix n) atTop
      (fixedGaussianPrefix n) := by
  exact tendstoInMeasure_of_tendsto_ae
    (fun d => (measurable_scaledCommonPrefix n d).aestronglyMeasurable)
    (scaledCommonPrefix_tendsto_ae n)

theorem scaledCommonPrefix_tendstoInDistribution (n : ℕ) :
    TendstoInDistribution (scaledCommonPrefix n) atTop (fixedGaussianPrefix n)
      (fun _ => infiniteStandardGaussianMeasure) infiniteStandardGaussianMeasure :=
  (scaledCommonPrefix_tendstoInMeasure n).tendstoInDistribution
    (fun d => (measurable_scaledCommonPrefix n d).aemeasurable)

/-- Literal firstn-coordinate projection from ambient dimensiond+n+1. -/
def prefixProjection (n d : ℕ) (x : Fin (d + n + 1) → ℝ) : E n :=
  WithLp.toLp 2 (fun i : Fin n => x ⟨i.val, by omega⟩)

theorem measurable_prefixProjection (n d : ℕ) : Measurable (prefixProjection n d) := by
  unfold prefixProjection
  fun_prop

/-- Projected actual canonical radius-sqrt(d+n+1) uniform sphere law. -/
def sphericalPrefixMeasure (n d : ℕ) : Measure (E n) :=
  (sphericalVectorMeasure (d + n + 1)).map (prefixProjection n d)

/-- The common Gaussian-ratio approximant has the genuine projected sphere law;
the total zero-direction branch is handled by actual Gaussian zero nullity. -/
theorem scaledCommonPrefix_hasLaw_sphericalPrefix (n d : ℕ) :
    HasLaw (scaledCommonPrefix n d) (sphericalPrefixMeasure n d)
      infiniteStandardGaussianMeasure := by
  have hfinite := firstGaussianVector_isStandardNormal (d + n)
  have hnormalized := (gaussianDirectionVectorLaw (d + n)).fun_comp hfinite
  have hproj : HasLaw (prefixProjection n d) (sphericalPrefixMeasure n d)
      (sphericalVectorMeasure (d + n + 1)) :=
    ⟨(measurable_prefixProjection n d).aemeasurable, rfl⟩
  have hcanonical : ∀ᵐ x ∂NumStability.standardGaussianVectorMeasure (d + n + 1), x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      NumStability.standardGaussianVectorMeasure_singleton_zero (d + n)
  have hne : ∀ᵐ ω ∂infiniteStandardGaussianMeasure,
      firstGaussianVector (d + n) ω ≠ 0 :=
    (hfinite.ae_iff (by fun_prop)).mpr hcanonical
  apply (hproj.fun_comp hnormalized).congr
  filter_upwards [hne] with ω hω
  ext i
  change gaussianRadiusScale (d + n) ω * ω i =
    gaussianDirectionVector (d + n) (firstGaussianVector (d + n) ω) ⟨i.val, by omega⟩
  simp only [gaussianDirectionVector, NumStability.gaussianUnitDirection,
    NumStability.gaussianUnitDirectionValue, hω, ite_false,
    PiLp.smul_apply, smul_eq_mul]
  rw [norm_toLp_eq_vecNorm2]
  unfold gaussianRadiusScale firstGaussianVector
  ring

/-- The law of the first `n` coordinates of a uniform point on the sphere of radius
`√(d + n + 1)` in `ℝ^(d + n + 1)`, as a probability measure. -/
def sphericalPrefixProbabilityMeasure (n d : ℕ) : ProbabilityMeasure (E n) :=
  ⟨sphericalPrefixMeasure n d,
    (scaledCommonPrefix_hasLaw_sphericalPrefix n d).isProbabilityMeasure_iff.mp inferInstance⟩

/-- The standard Gaussian law on `ℝⁿ`, as a probability measure. -/
def gaussianPrefixProbabilityMeasure (n : ℕ) : ProbabilityMeasure (E n) :=
  ⟨NumStability.standardGaussianEuclideanMeasure n,
    (fixedGaussianPrefix_hasLaw n).isProbabilityMeasure_iff.mp inferInstance⟩

/-- Genuine finite-dimensional projected spherical laws converge weakly to the
actual joint standard Gaussian law, including the empty fixed prefixn=0. -/
theorem tendsto_sphericalPrefixProbabilityMeasure (n : ℕ) :
    Tendsto (sphericalPrefixProbabilityMeasure n) atTop
      (𝓝 (gaussianPrefixProbabilityMeasure n)) := by
  have h := (scaledCommonPrefix_tendstoInDistribution n).tendsto
  have hseq : (fun d =>
      (⟨infiniteStandardGaussianMeasure.map (scaledCommonPrefix n d),
        inferInstance⟩ :
          ProbabilityMeasure (E n))) = sphericalPrefixProbabilityMeasure n := by
    funext d
    apply Subtype.ext
    exact (scaledCommonPrefix_hasLaw_sphericalPrefix n d).map_eq
  have hlim :
      (⟨infiniteStandardGaussianMeasure.map (fixedGaussianPrefix n),
        inferInstance⟩ :
          ProbabilityMeasure (E n)) = gaussianPrefixProbabilityMeasure n := by
    apply Subtype.ext
    exact (fixedGaussianPrefix_hasLaw n).map_eq
  rw [hseq, hlim] at h
  exact h

end NumStability.HDP.Vector.Spherical.JointProjectiveLimit
