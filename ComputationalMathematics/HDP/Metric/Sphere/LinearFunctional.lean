import ComputationalMathematics.HDP.Metric.Sphere.CoordinateProjection
import ComputationalMathematics.HDP.Metric.Sphere.LipschitzConcentration
import Mathlib.Tactic

/-!
# Linear observables on Euclidean spheres

Restricted linear functionals have exact chordal Lipschitz norm equal to their
coefficient norm. Central symmetry gives zero mean under normalized spherical
area and every realization of its law. General spherical concentration supplies
a universal psi2 bound in all positive dimensions, including the two-point case.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal InnerProductSpace
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Concentration
open NumStability.HDP.Scalar.SubGaussian

namespace NumStability.HDP.Metric.Sphere.LinearFunctional

/-- Cauchy--Schwarz bounds the actual restricted chordal Lipschitz constants. -/
theorem norm_mem_restricted_inner_constants (n : ℕ) (R : ℝ) (θ : Euclidean n) :
    ‖θ‖ ∈ realLipschitzConstants
      (fun x : RadiusSphere (Euclidean n) R => inner ℝ x.val θ) := by
  intro x y
  change |inner ℝ x.val θ - inner ℝ y.val θ| ≤ ‖θ‖ * dist x.val y.val
  rw [← inner_sub_left, dist_eq_norm]
  simpa only [mul_comm] using abs_real_inner_le_norm (x.val - y.val) θ

/-- Opposite points along a nonzero coefficient realize the exact chordal
Lipschitz scale. For θ=0, a nontrivial sphere excludes negative real constants. -/
theorem norm_le_restricted_inner_constant (n : ℕ) (hn : 0 < n)
    (R : ℝ) (hR : 0 < R) (θ : Euclidean n) (L : ℝ)
    (hL : L ∈ realLipschitzConstants
      (fun x : RadiusSphere (Euclidean n) R => inner ℝ x.val θ)) :
    ‖θ‖ ≤ L := by
  let := NumStability.HDP.Metric.Sphere.Concentration.radiusSphere_nontrivial n hn R hR
  by_cases hθ : θ = 0
  · simpa only [hθ, norm_zero] using realLipschitzConstant_nonneg hL
  · have hnorm : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
    let a : Euclidean n := (R / ‖θ‖) • θ
    have ha : ‖a‖ = R := by
      dsimp only [a]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hnorm)]
      exact div_mul_cancel₀ R hnorm.ne'
    let p : RadiusSphere (Euclidean n) R := ⟨a, ha⟩
    let q : RadiusSphere (Euclidean n) R := ⟨-a, by rw [norm_neg, ha]⟩
    have hinner : inner ℝ a θ = R * ‖θ‖ := by
      dsimp only [a]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hnorm.ne']
    have hdist : dist p q = 2 * R := by
      change ‖a - (-a)‖ = 2 * R
      rw [sub_neg_eq_add, ← two_smul ℝ a, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), ha]
    have hout : dist (inner ℝ p.val θ) (inner ℝ q.val θ) = 2 * R * ‖θ‖ := by
      change |inner ℝ a θ - inner ℝ (-a) θ| = 2 * R * ‖θ‖
      rw [inner_neg_left, hinner, sub_neg_eq_add,
        abs_of_nonneg (by positivity)]
      ring
    have hpq := hL p q
    change dist (inner ℝ p.val θ) (inner ℝ q.val θ) ≤ L * dist p q at hpq
    rw [hout, hdist] at hpq
    have hcancel : (2 * R) * ‖θ‖ ≤ (2 * R) * L := by nlinarith
    exact le_of_mul_le_mul_left hcancel (by positivity : (0 : ℝ) < 2 * R)

/-- Literal infimum over ALL admissible real constants, with no NNReal
clipping and with θ=0 included. -/
theorem restricted_inner_lipschitz_norm (n : ℕ) (hn : 0 < n)
    (R : ℝ) (hR : 0 < R) (θ : Euclidean n) :
    (realLipschitzConstants
      (fun x : RadiusSphere (Euclidean n) R => inner ℝ x.val θ)).Nonempty ∧
    sInf (realLipschitzConstants
      (fun x : RadiusSphere (Euclidean n) R => inner ℝ x.val θ)) = ‖θ‖ := by
  have hm := norm_mem_restricted_inner_constants n R θ
  have hl : ∀ L ∈ realLipschitzConstants
      (fun x : RadiusSphere (Euclidean n) R => inner ℝ x.val θ), ‖θ‖ ≤ L := by
    intro L hL
    exact norm_le_restricted_inner_constant n hn R hR θ L hL
  have hb : BddBelow (realLipschitzConstants
      (fun x : RadiusSphere (Euclidean n) R => inner ℝ x.val θ)) := ⟨‖θ‖, hl⟩
  refine ⟨⟨‖θ‖, hm⟩, le_antisymm (csInf_le hb hm) ?_⟩
  exact le_csInf ⟨‖θ‖, hm⟩ hl

/-- Actual normalized sphere area is centrally symmetric. Transport its odd
linear integral to every measurable realization of the stated actual law. -/
@[nolint unusedArguments]
theorem mean_inner_uniform_sqrtSphere_eq_zero
    (n : ℕ) (hn : 0 < n) (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n))
    (_hX : Measurable X) (hLaw : HasLaw X (sqrtDimensionArea n hn) μ)
    (θ : Euclidean n) :
    (∫ ω, inner ℝ (X ω).val θ ∂μ) = 0 := by
  let f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ :=
    fun x => inner ℝ x.val θ
  have hf : Measurable f := by dsimp only [f]; fun_prop
  let g : Metric.sphere (0 : Euclidean n) 1 → ℝ :=
    fun x => inner ℝ ((Real.sqrt n) • (x : Euclidean n)) θ
  have hg : AEStronglyMeasurable g
      (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n) := by
    dsimp only [g]
    fun_prop
  let e : Euclidean n ≃ₗᵢ[ℝ] Euclidean n := LinearIsometryEquiv.neg ℝ
  have hodd : (fun x => g (NumStability.HDP.Vector.Spherical.unitSphereMap e x)) =
      fun x => -g x := by
    funext x
    change inner ℝ ((Real.sqrt n) • (-(x : Euclidean n))) θ =
      -inner ℝ ((Real.sqrt n) • (x : Euclidean n)) θ
    rw [smul_neg, inner_neg_left]
  have hinv := NumStability.HDP.Vector.Spherical.integral_comp_unitSphereMap e g hg
  rw [hodd, integral_neg] at hinv
  have hgmean : (∫ x, g x
      ∂(@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n)) = 0 := by
    linarith
  have hrad := (scaledUnitVector_hasLaw n hn).integral_comp hf.aestronglyMeasurable
  change (∫ x : Metric.sphere (0 : Euclidean n) 1, g x
      ∂(@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n)) =
    ∫ x, f x ∂(sqrtDimensionArea n hn) at hrad
  have hrealization := hLaw.integral_comp hf.aestronglyMeasurable
  calc
    (∫ ω, inner ℝ (X ω).val θ ∂μ) = ∫ x, f x ∂(sqrtDimensionArea n hn) :=
      hrealization
    _ = ∫ x, g x ∂(@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n) :=
      hrad.symm
    _ = 0 := hgmean

end NumStability.HDP.Metric.Sphere.LinearFunctional

namespace NumStability.HDP.Metric.Sphere.LinearFunctional

/-- Uniform concentration for linear sphere observables, with exact mean
and restricted Lipschitz norm. -/
theorem linear_functional_concentration :
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
    Measurable X → HasLaw X (sqrtDimensionArea n hn) μ →
    ∀ θ : Euclidean n,
      let f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ := fun x => inner ℝ x.val θ
      let Y : Ω → ℝ := fun ω => f (X ω)
      Integrable Y μ ∧ (∫ ω, Y ω ∂μ) = 0 ∧
      IsSubGaussian μ Y ∧
      (realLipschitzConstants f).Nonempty ∧
      sInf (realLipschitzConstants f) = ‖θ‖ ∧
      PsiTwoNorm μ (fun ω => Y ω - ∫ z, Y z ∂μ) = PsiTwoNorm μ Y ∧
      PsiTwoNorm μ Y ≤ ENNReal.ofReal (C * ‖θ‖) ∧
      PsiTwoNorm μ (fun ω => Y ω - ∫ z, Y z ∂μ) ≤
        ENNReal.ofReal (C * sInf (realLipschitzConstants f)) := by
  obtain ⟨C, hC, hbound⟩ :=
    NumStability.HDP.Metric.Sphere.Concentration.sphere_mean_psiTwo_sInf_all_realizations
  refine ⟨C, hC, ?_⟩
  intro n hn Ω _ μ _ X hX hLaw θ
  let f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ :=
    fun x => inner ℝ x.val θ
  let Y : Ω → ℝ := fun ω => f (X ω)
  have hLip := NumStability.HDP.Metric.Sphere.LinearFunctional.restricted_inner_lipschitz_norm
    n hn (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn) θ
  have hdata := hbound n hn Ω μ X hX hLaw f hLip.1
  have hmean : (∫ ω, Y ω ∂μ) = 0 :=
    NumStability.HDP.Metric.Sphere.LinearFunctional.mean_inner_uniform_sqrtSphere_eq_zero
      n hn Ω μ X hX hLaw θ
  have hcenter : PsiTwoNorm μ (fun ω => Y ω - ∫ z, Y z ∂μ) =
      PsiTwoNorm μ Y := by
    simp only [hmean, sub_zero]
  have hraw : PsiTwoNorm μ Y ≤ ENNReal.ofReal (C * ‖θ‖) := by
    have hh := hdata.2
    change PsiTwoNorm μ (fun ω => Y ω - ∫ z, Y z ∂μ) ≤
      ENNReal.ofReal (C * sInf (realLipschitzConstants f)) at hh
    rw [hcenter, hLip.2] at hh
    exact hh
  have hSG : IsSubGaussian μ Y :=
    isSubGaussian_iff_psiTwoNorm_finite.mpr (hraw.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hdata.1, hmean, hSG, hLip.1, hLip.2, hcenter, hraw, hdata.2⟩

end NumStability.HDP.Metric.Sphere.LinearFunctional
