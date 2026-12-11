import ComputationalMathematics.Analysis.PartialDifferentialEquations.CoordinateUniformRemainder
import ComputationalMathematics.Analysis.Geometry.EuclideanWeightedDivergence
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Fixed-input mollified weak-equation cutoff energy bounds

All scalar coordinate calculus uses the original finite Pi norm. One outer
compact localization and its actual Haar-L2 input stay fixed before the scale
varies. Genuine coefficient extensions, kernel differentiation and the original
weak equation give the smooth flux equation. Compact-support Haar integration
by parts with the literal eta-squared times mollification test, finite scalar
Young absorption and derived compact ellipticity yield a uniform inner
coordinate-gradient squared-L2 bound at every sufficiently small positive scale.

The actual manifold specialization derives that weak equation from the same
global shifted annihilator, using actual chart input and normalized metric
volume. No H1, mollified-PDE, coercivity, test-identity or interchange profile
is assumed in that final producer. The ordinary kernel is globally smooth,
compactly supported, nonnegative and has Haar mass one; its positive dilations
retain that mass. Original model, matrix, Pi and Haar-L2 norms, nonorientable
manifolds and finite dimension zero are retained. A global uniform energy
approximation, completed-energy lift and elliptic regularity remain separate.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal Convolution Manifold

namespace NumStability.Analysis.PartialDifferentialEquations.CoordinateMollifiedCutoffEnergy
open NumStability.Analysis.Geometry.CoordinateKoszul
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateCovariantDivergence
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Analysis.Geometry.EuclideanWeightedDivergence
open NumStability.Geometry.Manifold.FiniteModelChartEllipticity
open NumStability.Geometry.Manifold.RiemannianChartWeakEquation
open NumStability.MeasureTheory.Function.HaarYoungL1L2
open FriedrichsCommutator FriedrichsCommutatorL2 FriedrichsKernelDilation
open CoordinateLocalizedMollification CoordinateMollifiedDivergence CoordinateUniformRemainder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev μ : Measure (CoordinateVector ι) := (Pi.basisFun ℝ ι).addHaar
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

omit [DecidableEq ι] in
private theorem dot_abs_le_sum (d R : CoordinateVector ι) :
    |d ⬝ᵥ R| ≤ ‖d‖ * ∑ i, |R i| := by
  calc
    _ ≤ ∑ i, |d i * R i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖d‖ * |R i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i)
        (abs_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

omit [DecidableEq ι] in
private theorem dot_matrix_abs_le (A : Matrix ι ι ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ‖A‖ ≤ C) (d t : CoordinateVector ι) :
    |t ⬝ᵥ (A *ᵥ d)| ≤ (Fintype.card ι : ℝ) ^ 2 * C * ‖t‖ * ‖d‖ := by
  have hentry (i j : ι) : |A i j| ≤ C := by
    calc
      |A i j| = ‖A i j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ := Matrix.norm_apply_le_norm A
      _ ≤ C := hA
  have hv (i : ι) : |(A *ᵥ d) i| ≤ (Fintype.card ι : ℝ) * C * ‖d‖ := by
    calc
      _ ≤ ∑ j, |A i j * d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, C * ‖d‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hentry i j)
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm d j) (abs_nonneg _) hC
      _ = _ := by simp; ring
  calc
    _ ≤ ‖t‖ * ∑ i, |(A *ᵥ d) i| := dot_abs_le_sum t _
    _ ≤ ‖t‖ * ∑ _i : ι, (Fintype.card ι : ℝ) * C * ‖d‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hv i) (norm_nonneg _)
    _ = _ := by simp; ring

private theorem weighted_young (c a b : ℝ) : c * a * b ≤ c ^ 2 / 4 * a ^ 2 + b ^ 2 := by
  nlinarith only [sq_nonneg (c * a / 2 - b)]

omit [DecidableEq ι] in
private theorem abs_sum_sq_le (R : CoordinateVector ι) :
    (∑ i, |R i|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (R i) ^ 2 := by
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sq_abs]
    using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => |R i|)

/-- The literal pointwise test integrand; no PDE assertion is encoded here. -/
def testIntegrand (G : CoordinateVector ι → Matrix ι ι ℝ)
    (v η src : CoordinateVector ι → ℝ) (R : CoordinateVector ι → CoordinateVector ι)
    (x : CoordinateVector ι) : ℝ :=
  η x ^ 2 * metricQuadratic G x (differentialCoordinates v x) + η x ^ 2 * v x * src x +
    2 * η x * v x * (differentialCoordinates η x ⬝ᵥ
      (ellipticMatrix G x *ᵥ differentialCoordinates v x)) -
    η x ^ 2 * (differentialCoordinates v x ⬝ᵥ R x) -
    2 * η x * v x * (differentialCoordinates η x ⬝ᵥ R x)

/-- The finite scalar absorption constant is explicit and retains empty indices. -/
def absorptionConstant (c C B : ℝ) : ℝ :=
  1 + 2 * c + 4 * (((Fintype.card ι : ℝ) ^ 2 * C * B) ^ 2) +
    (1 + c * B ^ 2) * (Fintype.card ι : ℝ)

private theorem cutoff_pointwise
    (G : CoordinateVector ι → Matrix ι ι ℝ) (v η src : CoordinateVector ι → ℝ)
    (R : CoordinateVector ι → CoordinateVector ι) (x : CoordinateVector ι)
    (c C B : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hη : 0 ≤ η x ∧ η x ≤ 1) (hDη : ‖differentialCoordinates η x‖ ≤ B)
    (hA : ‖ellipticMatrix G x‖ ≤ C)
    (hcoerc : c * ‖differentialCoordinates v x‖ ^ 2 ≤ metricQuadratic G x (differentialCoordinates v x)) :
    c ^ 2 / 2 * (η x ^ 2 * ‖differentialCoordinates v x‖ ^ 2) ≤
      c * testIntegrand G v η src R x + absorptionConstant (ι := ι) c C B *
        ((src x) ^ 2 + (v x) ^ 2 + ∑ i, (R x i) ^ 2) := by
  let d := differentialCoordinates v x
  let t := differentialCoordinates η x
  let H : ℝ := ∑ i, |R x i|
  let N : ℝ := Fintype.card ι
  let L : ℝ := N ^ 2 * C * B
  have hN : 0 ≤ N := by positivity
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hη0 : 0 ≤ η x := hη.1
  have hη1 : η x ≤ 1 := hη.2
  change c * ‖d‖ ^ 2 ≤ metricQuadratic G x d at hcoerc
  have hηsq : η x ^ 2 ≤ 1 := by nlinarith only [hη0, hη1]
  have hηsqη : η x ^ 2 ≤ η x := by nlinarith only [hη0, hη1]
  have hdotA : |t ⬝ᵥ (ellipticMatrix G x *ᵥ d)| ≤ L * ‖d‖ := by
    exact (dot_matrix_abs_le _ C hC hA d t).trans (by
      dsimp only [L]
      gcongr)
  have hdotR : |d ⬝ᵥ R x| ≤ ‖d‖ * H := dot_abs_le_sum d (R x)
  have htR : |t ⬝ᵥ R x| ≤ B * H :=
    (dot_abs_le_sum t (R x)).trans (mul_le_mul_of_nonneg_right hDη hH)
  have hs : -(c * (η x ^ 2 * v x * src x)) ≤ c / 2 * ((src x) ^ 2 + (v x) ^ 2) := by
    calc
      _ = (c * η x ^ 2) * -(v x * src x) := by ring
      _ ≤ (c * η x ^ 2) * (|v x| * |src x|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← abs_mul]
        exact neg_le_abs _
      _ ≤ c * (|v x| * |src x|) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le hηsq)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ _ := by nlinarith [sq_nonneg (|v x| - |src x|), sq_abs (v x), sq_abs (src x)]
  have hcrossA : -(c * (2 * η x * v x * (t ⬝ᵥ (ellipticMatrix G x *ᵥ d)))) ≤
      c ^ 2 / 4 * (η x ^ 2 * ‖d‖ ^ 2) + 4 * L ^ 2 * (v x) ^ 2 := by
    calc
      _ = (2 * c * η x) * -(v x * (t ⬝ᵥ (ellipticMatrix G x *ᵥ d))) := by ring
      _ ≤ (2 * c * η x) * (|v x| * |t ⬝ᵥ (ellipticMatrix G x *ᵥ d)|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← abs_mul]
        exact neg_le_abs _
      _ ≤ (2 * c * η x) * (|v x| * (L * ‖d‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdotA (abs_nonneg _))
          (mul_nonneg (mul_nonneg (by norm_num) hc.le) hη0)
      _ = c * (η x * ‖d‖) * (2 * L * |v x|) := by ring
      _ ≤ c ^ 2 / 4 * (η x * ‖d‖) ^ 2 + (2 * L * |v x|) ^ 2 := weighted_young _ _ _
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
  have hcrossR : c * (η x ^ 2 * (d ⬝ᵥ R x)) ≤
      c ^ 2 / 4 * (η x ^ 2 * ‖d‖ ^ 2) + H ^ 2 := by
    calc
      _ ≤ c * (η x ^ 2 * (‖d‖ * H)) := by
        gcongr
        exact (le_abs_self _).trans hdotR
      _ ≤ c * (η x * (‖d‖ * H)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hηsqη (mul_nonneg (norm_nonneg _) hH)) hc.le
      _ = c * (η x * ‖d‖) * H := by ring
      _ ≤ c ^ 2 / 4 * (η x * ‖d‖) ^ 2 + H ^ 2 := weighted_young _ _ _
      _ = _ := by rw [mul_pow]
  have hcutR : c * (2 * η x * v x * (t ⬝ᵥ R x)) ≤
      c * (v x) ^ 2 + c * B ^ 2 * H ^ 2 := by
    calc
      _ ≤ 2 * c * η x * |v x| * |t ⬝ᵥ R x| := by
        have h : v x * (t ⬝ᵥ R x) ≤ |v x| * |t ⬝ᵥ R x| := by
          rw [← abs_mul]
          exact le_abs_self _
        nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * c * η x)]
      _ = (2 * c * |v x|) * (η x * |t ⬝ᵥ R x|) := by ring
      _ ≤ (2 * c * |v x|) * (1 * (B * H)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hη1 htR (abs_nonneg _) zero_le_one) (by positivity)
      _ = 2 * c * |v x| * (B * H) := by ring
      _ ≤ _ := by
        nlinarith [mul_nonneg hc.le (sq_nonneg (|v x| - B * H)), sq_abs (v x)]
  have hq := mul_le_mul_of_nonneg_left hcoerc (by positivity : 0 ≤ c * η x ^ 2)
  have hbase : c ^ 2 / 2 * (η x ^ 2 * ‖d‖ ^ 2) ≤
      c * testIntegrand G v η src R x + c / 2 * (src x) ^ 2 +
        (3 * c / 2 + 4 * L ^ 2) * (v x) ^ 2 + (1 + c * B ^ 2) * H ^ 2 := by
    change c ^ 2 / 2 * (η x ^ 2 * ‖d‖ ^ 2) ≤
      c * (η x ^ 2 * metricQuadratic G x d + η x ^ 2 * v x * src x +
        2 * η x * v x * (t ⬝ᵥ (ellipticMatrix G x *ᵥ d)) -
        η x ^ 2 * (d ⬝ᵥ R x) - 2 * η x * v x * (t ⬝ᵥ R x)) +
        c / 2 * src x ^ 2 + (3 * c / 2 + 4 * L ^ 2) * v x ^ 2 +
        (1 + c * B ^ 2) * H ^ 2
    linarith only [hq, hs, hcrossA, hcrossR, hcutR]
  have hHsq : H ^ 2 ≤ N * ∑ i, (R x i) ^ 2 := abs_sum_sq_le (R x)
  have hpositive : 0 ≤ (1 + c * B ^ 2) * N :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hc.le (sq_nonneg B))) hN
  have hcoeffS : c / 2 ≤ absorptionConstant (ι := ι) c C B := by
    change c / 2 ≤ 1 + 2 * c + 4 * L ^ 2 + (1 + c * B ^ 2) * N
    linarith only [hc.le, sq_nonneg L, hpositive]
  have hcoeffV : 3 * c / 2 + 4 * L ^ 2 ≤ absorptionConstant (ι := ι) c C B := by
    change 3 * c / 2 + 4 * L ^ 2 ≤ 1 + 2 * c + 4 * L ^ 2 + (1 + c * B ^ 2) * N
    linarith only [hc.le, hpositive]
  have hcoeffR : (1 + c * B ^ 2) * N ≤ absorptionConstant (ι := ι) c C B := by
    change (1 + c * B ^ 2) * N ≤ 1 + 2 * c + 4 * L ^ 2 + (1 + c * B ^ 2) * N
    linarith only [hc.le, sq_nonneg L]
  calc
    _ ≤ c * testIntegrand G v η src R x + c / 2 * (src x) ^ 2 +
        (3 * c / 2 + 4 * L ^ 2) * (v x) ^ 2 + (1 + c * B ^ 2) * H ^ 2 := hbase
    _ ≤ c * testIntegrand G v η src R x +
        absorptionConstant (ι := ι) c C B * (src x) ^ 2 +
        absorptionConstant (ι := ι) c C B * (v x) ^ 2 +
        absorptionConstant (ι := ι) c C B * ∑ i, (R x i) ^ 2 := by
      have hR : (1 + c * B ^ 2) * H ^ 2 ≤
          absorptionConstant (ι := ι) c C B * ∑ i, (R x i) ^ 2 := by
        calc
          _ ≤ (1 + c * B ^ 2) * (N * ∑ i, (R x i) ^ 2) :=
            mul_le_mul_of_nonneg_left hHsq (by positivity)
          _ = ((1 + c * B ^ 2) * N) * ∑ i, (R x i) ^ 2 := (mul_assoc _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoeffR
            (Finset.sum_nonneg fun i _ => sq_nonneg (R x i))
      nlinarith only [mul_le_mul_of_nonneg_right hcoeffS (sq_nonneg (src x)),
        mul_le_mul_of_nonneg_right hcoeffV (sq_nonneg (v x)), hR]
    _ = _ := by ring

private theorem differential_smooth (f : CoordinateVector ι → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (differentialCoordinates f) :=
  contDiff_pi.mpr fun i => (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [DecidableEq ι] in
private theorem dot_continuousOn {K : Set (CoordinateVector ι)}
    {f g : CoordinateVector ι → CoordinateVector ι} (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    ContinuousOn (fun x => f x ⬝ᵥ g x) K :=
  continuousOn_finsetSum Finset.univ fun i _ =>
    (continuousOn_pi.mp hf i).mul (continuousOn_pi.mp hg i)

omit [DecidableEq ι] in
private theorem mulVec_continuousOn {K : Set (CoordinateVector ι)}
    {A : CoordinateVector ι → Matrix ι ι ℝ} {f : CoordinateVector ι → CoordinateVector ι}
    (hA : ContinuousOn A K) (hf : ContinuousOn f K) :
    ContinuousOn (fun x => A x *ᵥ f x) K := by
  apply continuousOn_pi.mpr
  intro i
  exact continuousOn_finsetSum Finset.univ fun j _ =>
    (continuousOn_pi.mp (continuousOn_pi.mp hA i) j).mul (continuousOn_pi.mp hf j)

set_option backward.isDefEq.respectTransparency false in
private theorem test_continuousOn
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef) (hKS : K ⊆ S)
    (v η src : CoordinateVector ι → ℝ) (R : CoordinateVector ι → CoordinateVector ι)
    (hv : ContDiff ℝ ∞ v) (hη : ContDiff ℝ ∞ η) (hs : Continuous src) (hR : ContinuousOn R K) :
    ContinuousOn (testIntegrand G v η src R) K := by
  have hd := (differential_smooth v hv).continuous.continuousOn (s := K)
  have ht := (differential_smooth η hη).continuous.continuousOn (s := K)
  have hA := (ellipticMatrix_contDiffOn G S hG hpos).continuousOn.mono hKS
  have hAd := mulVec_continuousOn hA hd
  have hq := dot_continuousOn hd hAd
  have hcross := dot_continuousOn ht hAd
  have hdR := dot_continuousOn hd hR
  have htR := dot_continuousOn ht hR
  have htwo : ContinuousOn (fun _ : CoordinateVector ι => (2 : ℝ)) K := continuousOn_const
  have h1 := (hη.continuous.continuousOn.pow 2).mul hq
  have h2 : ContinuousOn (fun x => η x ^ 2 * v x * src x) K :=
    ((hη.continuous.continuousOn.pow 2).mul hv.continuous.continuousOn).mul hs.continuousOn
  have h3 := ((htwo.mul hη.continuous.continuousOn).mul hv.continuous.continuousOn).mul hcross
  have h4 := (hη.continuous.continuousOn.pow 2).mul hdR
  have h5 := ((htwo.mul hη.continuous.continuousOn).mul hv.continuous.continuousOn).mul htR
  simpa only [testIntegrand, metricQuadratic] using! (((h1.add h2).add h3).sub h4).sub h5

omit [DecidableEq ι] in
private theorem test_product_derivative
    (v η : CoordinateVector ι → ℝ) (hv : ContDiff ℝ ∞ v) (hη : ContDiff ℝ ∞ η)
    (x V : CoordinateVector ι) :
    fderiv ℝ (fun z => η z ^ 2 * v z) x V =
      η x ^ 2 * fderiv ℝ v x V + 2 * η x * v x * fderiv ℝ η x V := by
  have hd := ((((hη.differentiable (by simp)) x).hasFDerivAt.pow 2).mul
    (((hv.differentiable (by simp)) x).hasFDerivAt)).fderiv
  have he := congrArg (fun L : CoordinateVector ι →L[ℝ] ℝ => L V) hd
  calc
    _ = η x ^ 2 * fderiv ℝ v x V + v x * ((2 : ℝ) * η x * fderiv ℝ η x V) := by
      simpa only [add_apply, smul_apply,
        smul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat, nsmul_eq_mul] using! he
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- Honest scalar/vector input lemma for the actual product test. In the final
producer below, BOTH flux and divergence identities are discharged from the
literal original weak equation; neither is a caller profile there. -/
private theorem actual_test_identity
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (hK : IsCompact K) (hKS : K ⊆ S)
    (v η src : CoordinateVector ι → ℝ) (F R : CoordinateVector ι → CoordinateVector ι)
    (hv : ContDiff ℝ ∞ v) (hη : ContDiff ℝ ∞ η) (hs : Continuous src)
    (hF : ContDiff ℝ ∞ F) (hR : ContinuousOn R K)
    (hηc : HasCompactSupport η) (hηK : tsupport η ⊆ K)
    (hflux : ∀ x ∈ K, F x = metricFlux G v x - R x)
    (hdiv : ∀ x ∈ K, divergence F x = src x) :
    IntegrableOn (testIntegrand G v η src R) K μ ∧
      (∫ x in K, testIntegrand G v η src R x ∂μ) = 0 := by
  let φ : CoordinateVector ι → ℝ := fun x => η x ^ 2 * v x
  let W : CoordinateVector ι → CoordinateVector ι := fun x => φ x • F x
  have hφ : ContDiff ℝ ∞ φ := (hη.pow 2).mul hv
  have hφcomp : HasCompactSupport φ := by
    have h := hηc.mul_right (f' := η) |>.mul_right (f' := v)
    convert h using 1
    funext x
    change η x ^ 2 * v x = η x * η x * v x
    ring
  have hW := hφ.smul hF
  have hWcomp : HasCompactSupport W := hφcomp.smul_right
  have hWs : tsupport W ⊆ tsupport η := by
    apply closure_minimal _ (isClosed_tsupport η)
    intro x hx
    apply subset_tsupport η
    intro hzero
    apply hx
    change (η x ^ 2 * v x) • F x = 0
    rw [hzero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_smul]
  have hzero := integral_divergence_eq_zero (Pi.basisFun ℝ ι) W
    (show ContDiff ℝ 1 W from hW.of_le (by simp)) hWcomp
  have hpoint : divergence W = K.indicator (testIntegrand G v η src R) := by
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, divergence_smul φ F x
        ((hφ.differentiable (by simp)) x) ((hF.differentiable (by simp)) x), hdiv x hx]
      rw [test_product_derivative v η hv hη x (F x),
        ← differentialCoordinates_pairing v x (F x), ← differentialCoordinates_pairing η x (F x)]
      have hFx : F x = ellipticMatrix G x *ᵥ differentialCoordinates v x - R x := by
        rw [ellipticMatrix_mul_differential]
        exact hflux x hx
      rw [hFx, dotProduct_sub, dotProduct_sub]
      dsimp only [φ, testIntegrand, metricQuadratic]
      ring
    · rw [indicator_of_notMem hx]
      have hnot : x ∉ tsupport W := fun h => hx (hηK (hWs h))
      have hd : fderiv ℝ W x = 0 := fderiv_of_notMem_tsupport ℝ hnot
      rw [divergence_eq_sum]
      simp only [hd, zero_apply, Pi.zero_apply, Finset.sum_const_zero]
  refine ⟨(test_continuousOn G S K hG hpos hKS v η src R hv hη hs hR).integrableOn_compact hK, ?_⟩
  rwa [hpoint, integral_indicator hK.measurableSet] at hzero

set_option backward.isDefEq.respectTransparency false in
private theorem actual_cutoff_energy_le
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (hK : IsCompact K) (hKS : K ⊆ S)
    (v η src : CoordinateVector ι → ℝ) (F R : CoordinateVector ι → CoordinateVector ι)
    (hv : ContDiff ℝ ∞ v) (hη : ContDiff ℝ ∞ η) (hs : Continuous src)
    (hF : ContDiff ℝ ∞ F) (hR : ContinuousOn R K)
    (hηc : HasCompactSupport η) (hηK : tsupport η ⊆ K)
    (hflux : ∀ x ∈ K, F x = metricFlux G v x - R x)
    (hdiv : ∀ x ∈ K, divergence F x = src x)
    (c C B : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hηrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hDη : ∀ x, ‖differentialCoordinates η x‖ ≤ B)
    (hbounds : ∀ x ∈ K, ‖ellipticMatrix G x‖ ≤ C ∧
      ∀ d : CoordinateVector ι, c * ‖d‖ ^ 2 ≤ metricQuadratic G x d) :
    c ^ 2 / 2 * (∫ x in K, η x ^ 2 * ‖differentialCoordinates v x‖ ^ 2 ∂μ) ≤
      absorptionConstant (ι := ι) c C B * ((∫ x in K, src x ^ 2 ∂μ) +
        (∫ x in K, v x ^ 2 ∂μ) + (∫ x in K, ∑ i, R x i ^ 2 ∂μ)) := by
  obtain ⟨hIZ, hZ⟩ := actual_test_identity G S K hG hpos hK hKS v η src F R hv hη hs
    hF hR hηc hηK hflux hdiv
  have hIE : IntegrableOn (fun x => η x ^ 2 * ‖differentialCoordinates v x‖ ^ 2) K μ :=
    ((hη.continuous.pow 2).mul ((differential_smooth v hv).continuous.norm.pow 2)).continuousOn.integrableOn_compact hK
  have hIs : IntegrableOn (fun x => src x ^ 2) K μ := (hs.pow 2).continuousOn.integrableOn_compact hK
  have hIv : IntegrableOn (fun x => v x ^ 2) K μ := (hv.continuous.pow 2).continuousOn.integrableOn_compact hK
  have hIR : IntegrableOn (fun x => ∑ i, R x i ^ 2) K μ :=
    (continuousOn_finsetSum Finset.univ fun i _ => (continuousOn_pi.mp hR i).pow 2).integrableOn_compact hK
  have hi := integral_mono_ae (hIE.const_mul (c ^ 2 / 2))
    ((hIZ.const_mul c).add (((hIs.add hIv).add hIR).const_mul (absorptionConstant (ι := ι) c C B)))
    ((ae_restrict_mem hK.measurableSet).mono fun x hx =>
      cutoff_pointwise G v η src R x c C B hc hC hB (hηrange x) (hDη x)
        (hbounds x hx).1 ((hbounds x hx).2 _))
  change (∫ x in K, (c ^ 2 / 2) * (η x ^ 2 * ‖differentialCoordinates v x‖ ^ 2) ∂μ) ≤
    ∫ x in K, c * testIntegrand G v η src R x +
      absorptionConstant (ι := ι) c C B * (src x ^ 2 + v x ^ 2 + ∑ i, R x i ^ 2) ∂μ at hi
  have hSV : IntegrableOn (fun x => src x ^ 2 + v x ^ 2) K μ := hIs.add hIv
  have hSum : (∫ x in K, src x ^ 2 + v x ^ 2 + ∑ i, R x i ^ 2 ∂μ) =
      (∫ x in K, src x ^ 2 ∂μ) + (∫ x in K, v x ^ 2 ∂μ) +
        (∫ x in K, ∑ i, R x i ^ 2 ∂μ) := by
    calc
      _ = (∫ x in K, src x ^ 2 + v x ^ 2 ∂μ) + (∫ x in K, ∑ i, R x i ^ 2 ∂μ) :=
        integral_add hSV hIR
      _ = _ := congrArg (fun z => z + (∫ x in K, ∑ i, R x i ^ 2 ∂μ)) (integral_add hIs hIv)
  have hRight : IntegrableOn (fun x => absorptionConstant (ι := ι) c C B *
      (src x ^ 2 + v x ^ 2 + ∑ i, R x i ^ 2)) K μ := ((hIs.add hIv).add hIR).const_mul _
  have hSplit : (∫ x in K, c * testIntegrand G v η src R x +
      absorptionConstant (ι := ι) c C B * (src x ^ 2 + v x ^ 2 + ∑ i, R x i ^ 2) ∂μ) =
      c * (∫ x in K, testIntegrand G v η src R x ∂μ) +
      absorptionConstant (ι := ι) c C B * ((∫ x in K, src x ^ 2 ∂μ) +
        (∫ x in K, v x ^ 2 ∂μ) + (∫ x in K, ∑ i, R x i ^ 2 ∂μ)) := by
    calc
      _ = (∫ x in K, c * testIntegrand G v η src R x ∂μ) +
          (∫ x in K, absorptionConstant (ι := ι) c C B *
            (src x ^ 2 + v x ^ 2 + ∑ i, R x i ^ 2) ∂μ) := integral_add (hIZ.const_mul c) hRight
      _ = _ := by rw [integral_const_mul, integral_const_mul, hSum]
  rw [integral_const_mul, hSplit, hZ, mul_zero, zero_add] at hi
  exact hi

omit [DecidableEq ι] in
private theorem mollification_smooth (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (u : Lp ℝ 2 μ) : ContDiff ℝ ∞ (mollification κ u) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    ((Lp.memLp u).locallyIntegrable (by norm_num)) hκ

omit [DecidableEq ι] in
private theorem smooth_distribution_test
    (a κ : CoordinateVector ι → ℝ) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (u : Lp ℝ 2 μ) (v : CoordinateVector ι) :
    ContDiff ℝ ∞ (fun x => weakDirectional μ u v (kernelTest a κ x)) := by
  let Dκ : CoordinateVector ι → ℝ := fun z => fderiv ℝ κ z v
  let Da : CoordinateVector ι → ℝ := fun z => fderiv ℝ a z v
  have hDκ : ContDiff ℝ ∞ Dκ := (hκ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDa : ContDiff ℝ ∞ Da := (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDκc : HasCompactSupport Dκ := hc.fderiv_apply ℝ v
  have hDac : HasCompactSupport Da := hac.fderiv_apply ℝ v
  have hu := (Lp.memLp u).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h1 : Integrable (fun y => a y * u y) μ := by
    simpa only [smul_eq_mul] using hu.integrable_smul_left_of_hasCompactSupport ha.continuous hac
  have h2 : Integrable (fun y => Da y * u y) μ := by
    simpa only [smul_eq_mul] using hu.integrable_smul_left_of_hasCompactSupport hDa.continuous hDac
  let c1 := (fun y => a y * u y) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] Dκ
  let c2 := (fun y => Da y * u y) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] κ
  have he : (fun x => weakDirectional μ u v (kernelTest a κ x)) = fun x => c1 x - c2 x := by
    funext x
    have hi1 := hDκc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) h1.locallyIntegrable hDκ.continuous x
    have hi2 := hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) h2.locallyIntegrable hκ.continuous x
    unfold weakDirectional
    have heq : (fun y => u y * fderiv ℝ (kernelTest a κ x) y v) =
        fun y => (Da y * u y) * κ (x - y) - (a y * u y) * Dκ (x - y) := by
      funext y
      rw [kernelTest_fderiv_apply a κ ha hκ v x y]
      dsimp only [Da, Dκ]
      ring
    change Integrable (fun y => a y * u y * Dκ (x - y)) μ at hi1
    change Integrable (fun y => Da y * u y * κ (x - y)) μ at hi2
    rw [heq, integral_sub hi2 hi1]
    change -(c2 x - c1 x) = c1 x - c2 x
    ring
  rw [he]
  exact (hDκc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) h1.locallyIntegrable hDκ).sub
    (hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) h2.locallyIntegrable hκ)

set_option backward.isDefEq.respectTransparency false in
private theorem fixed_distributionFlux_smooth
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (p : CoordinateVector ι) (r : ℝ) (hr : 0 < r) (houter : Metric.closedBall p (4 * r) ⊆ S)
    (u : Lp ℝ 2 μ) (hu : ∀ᵐ y ∂μ, y ∉ Metric.closedBall p (2 * r) → u y = 0)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) :
    ContDiff ℝ ∞ (distributionFlux G κ u) := by
  obtain ⟨a, _A, _hA, ha, _hDa, he⟩ := exists_coefficient_extensions G S hS hG hpos p r hr houter
  have heq (j i : ι) (x : CoordinateVector ι) :
      weakDirectional μ u (Pi.single i 1) (kernelTest (ellipticMatrix G · j i) κ x) =
        weakDirectional μ u (Pi.single i 1) (kernelTest (a j i) κ x) := by
    unfold weakDirectional
    congr 1
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    by_cases hyK : y ∈ Metric.closedBall p (2 * r)
    · have hg : kernelTest (a j i) κ x =ᶠ[𝓝 y] kernelTest (ellipticMatrix G · j i) κ x :=
        (he j i y hyK).mono fun z hz => by change a j i z * κ (x - z) = ellipticMatrix G z j i * κ (x - z); rw [hz]
      rw [hg.fderiv_eq]
    · rw [hy hyK, zero_mul, zero_mul]
  have heF : distributionFlux G κ u = fun x j =>
      ∑ i, weakDirectional μ u (Pi.single i 1) (kernelTest (a j i) κ x) := by
    funext x j
    change (∑ i, weakDirectional μ u (Pi.single i 1) (kernelTest (ellipticMatrix G · j i) κ x)) = _
    exact Finset.sum_congr rfl fun i _ => heq j i x
  rw [heF]
  exact contDiff_pi.mpr fun j => ContDiff.sum fun i _ =>
    smooth_distribution_test (a j i) κ (ha j i).1 (ha j i).2 hκ hc u (Pi.single i 1)

omit [DecidableEq ι] in
private theorem integral_sq_L2 (u : Lp ℝ 2 (μ (ι := ι))) : (∫ x, u x ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by change u x ^ 2 = u x * u x; ring

omit [DecidableEq ι] in
private theorem integral_sq_toLp {f : CoordinateVector ι → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  have he := hf.coeFn_toLp
  rw [← integral_sq_L2 (hf.toLp f)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  exact congrArg (fun r : ℝ => r ^ 2) hx.symm

omit [DecidableEq ι] in
private theorem mollification_memLp_sq
    (κ : CoordinateVector ι → ℝ) (hκ : Integrable κ μ) (hκ0 : ∀ x, 0 ≤ κ x)
    (hκ1 : (∫ x, κ x ∂μ) = 1) (u : Lp ℝ 2 μ) :
    MemLp (mollification κ u) 2 μ ∧ (∫ x, mollification κ u x ^ 2 ∂μ) ≤ ‖u‖ ^ 2 := by
  have he : youngConvolution μ κ u = mollification κ u := by
    funext x
    change (κ ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] u) x = ∫ y, u y * κ (x - y) ∂μ
    rw [convolution_mul_swap]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have hm := young_convolution_memLp μ κ hκ hκ0 u
  have hn := young_convolution_norm_le μ κ hκ hκ0 u
  rw [hκ1, one_mul] at hn
  refine ⟨he ▸ hm, ?_⟩
  rw [← he, integral_sq_toLp hm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn

omit [DecidableEq ι] in
private theorem scaled_mass (κ : CoordinateVector ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ z, scaledKernel κ δ z ∂μ) = ∫ z, κ z ∂μ := by
  change (∫ z, (δ ^ Module.finrank ℝ (CoordinateVector ι))⁻¹ * κ (δ⁻¹ • z) ∂μ) = _
  rw [integral_const_mul]
  have h := Measure.integral_comp_inv_smul_of_nonneg μ κ hδ.le
  rw [h]
  change (δ ^ Module.finrank ℝ (CoordinateVector ι))⁻¹ *
    (δ ^ Module.finrank ℝ (CoordinateVector ι) * ∫ z, κ z ∂μ) = _
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne'), one_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem localized_support
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (hK : IsCompact K) (hKS : K ⊆ S) (w : Lp ℝ 2 (metricCoordinateMeasure G S)) :
    ∀ᵐ y ∂μ, y ∉ K → localizedInput G S hS hG hpos K hK hKS w y = 0 := by
  filter_upwards [(compact_indicator_memLp G S hS hG hpos K hK hKS w).coeFn_toLp] with y hy
  intro hn
  change localizedInput G S hS hG hpos K hK hKS w y = K.indicator w y at hy
  rw [hy, indicator_of_notMem hn]

set_option backward.isDefEq.respectTransparency false in
private theorem density_input
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (hK : IsCompact K) (hKS : K ⊆ S) (u : Lp ℝ 2 μ)
    (hu : ∀ᵐ y ∂μ, y ∉ K → u y = 0) (C : ℝ) (_hC : 0 ≤ C)
    (hρ : ∀ y ∈ K, metricDensity G y ≤ C) :
    ∃ U : Lp ℝ 2 μ, (U : CoordinateVector ι → ℝ) =ᵐ[μ] (fun y => metricDensity G y * u y) ∧
      ‖U‖ ≤ C * ‖u‖ := by
  have hρcont : ContinuousOn (metricDensity G) K :=
    (sqrt_det_contDiffOn G S hG hpos).continuousOn.mono hKS
  have hsquare : IntegrableOn (fun y => (metricDensity G y * u y) ^ 2) K μ := by
    have h := IntegrableOn.continuousOn_mul (hρcont.pow 2)
      (Lp.memLp u).integrable_sq.integrableOn hK
    simpa only [mul_pow] using! h
  have hm : AEStronglyMeasurable (fun y => metricDensity G y * u y) (μ.restrict K) :=
    (hρcont.aemeasurable hK.measurableSet).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u).restrict
  have hmk := (memLp_two_iff_integrable_sq hm).mpr hsquare
  have hi := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hmk
  have he : K.indicator (fun y => metricDensity G y * u y) =ᵐ[μ]
      fun y => metricDensity G y * u y := by
    filter_upwards [hu] with y hy
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyK]
    · rw [indicator_of_notMem hyK, hy hyK, mul_zero]
  have hraw := hi.ae_eq he
  let U := hraw.toLp (fun y => metricDensity G y * u y)
  refine ⟨U, hraw.coeFn_toLp, ?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hraw.coeFn_toLp, hu] with y hU hy
  rw [hU]
  change |metricDensity G y * u y| ≤ C * |u y|
  by_cases hyK : y ∈ K
  · rw [abs_mul, abs_of_nonneg (show 0 ≤ metricDensity G y from Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hρ y hyK) (abs_nonneg _)
  · rw [hy hyK, mul_zero, abs_zero, mul_zero]

omit [DecidableEq ι] in
private theorem translated_support
    (κ : CoordinateVector ι → ℝ) (p x : CoordinateVector ι) {r R δ : ℝ}
    (hκ : tsupport κ ⊆ Metric.closedBall 0 R) (hδ : 0 < δ)
    (hx : x ∈ Metric.closedBall p r) (hscale : δ * R ≤ r) :
    tsupport (translatedKernel (scaledKernel κ δ) x) ⊆ Metric.closedBall p (2 * r) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hn : κ (δ⁻¹ • (x - y)) ≠ 0 := by
    change (δ ^ Module.finrank ℝ (CoordinateVector ι))⁻¹ * κ (δ⁻¹ • (x - y)) ≠ 0 at hy
    exact (mul_ne_zero_iff.mp hy).2
  have hN : ‖δ⁻¹ • (x - y)‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hκ (subset_tsupport κ hn)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)] at hN
  have hxy := mul_le_mul_of_nonneg_left hN hδ.le
  rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hxy
  have hyx : dist y x ≤ δ * R := by simpa only [dist_eq_norm, norm_sub_rev] using hxy
  change dist y p ≤ 2 * r
  exact (dist_triangle y x p).trans (by linarith [show dist x p ≤ r from hx])

private theorem differential_norm_le (η : CoordinateVector ι → ℝ) (x : CoordinateVector ι) :
    ‖differentialCoordinates η x‖ ≤ ‖fderiv ℝ η x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa only [differentialCoordinates, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one]
    using (fderiv ℝ η x).le_opNorm (Pi.single i (1 : ℝ))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- ONE original outer localization and one actual cutoff yield a genuine
uniform inner gradient bound for the ACTUAL mollification at every small
positive scale. The original weak equation is the only equation premise.
The actual PDE, smooth flux, source/remainder integrability, positive
coercivity, coefficient bounds, scalar FTC/IBP and all scale bounds are
DERIVED; no H1, ellipticity, interchange, mollified-PDE or energy oracle is supplied. -/
theorem fixed_outer_cutoff_energy_bound
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (p : CoordinateVector ι) (r : ℝ) (hr : 0 < r) (houter : Metric.closedBall p (4 * r) ⊆ S)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hκ0 : ∀ z, 0 ≤ κ z) (hκ1 : (∫ z, κ z ∂μ) = 1) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 ≤ C ∧
      ∀ w : Lp ℝ 2 (metricCoordinateMeasure G S),
        (∀ ψ : CoordinateVector ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S →
          (∫ y in S, w y * (metricDensity G y * ψ y - divergence (metricFlux G ψ) y) ∂μ) = 0) →
        ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          let K := Metric.closedBall p (2 * r)
          let hKS : K ⊆ S := (Metric.closedBall_subset_closedBall (by linarith)).trans houter
          let u := localizedInput G S hS hG hpos K (isCompact_closedBall p (2 * r)) hKS w
          IntegrableOn (fun x => ‖differentialCoordinates (mollification (scaledKernel κ δ) u) x‖ ^ 2)
            (Metric.closedBall p (r / 4)) μ ∧
          (∫ x in Metric.closedBall p (r / 4),
              ‖differentialCoordinates (mollification (scaledKernel κ δ) u) x‖ ^ 2 ∂μ) ≤ C * ‖u‖ ^ 2 := by
  classical
  let K := Metric.closedBall p (2 * r)
  let O := Metric.closedBall p r
  have hKS : K ⊆ S := (Metric.closedBall_subset_closedBall (by linarith)).trans houter
  have hOK : O ⊆ K := Metric.closedBall_subset_closedBall (by linarith)
  have hOS : O ⊆ S := hOK.trans hKS
  obtain ⟨c, D, hcpos, hD, hb⟩ := exists_compact_ellipticity_bounds G S K hS hG hpos
    (isCompact_closedBall p (2 * r)) hKS
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  obtain ⟨CR, hCR, hRbound⟩ := fixed_outer_remainder_bound G S hS hG hpos p r hr houter κ hκ hc
  let η : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hηO : tsupport (η : CoordinateVector ι → ℝ) ⊆ O := by
    rw [η.tsupport_eq]
    exact Metric.closedBall_subset_closedBall (by change r / 2 ≤ r; linarith)
  have hηsmooth : ContDiff ℝ ∞ (η : CoordinateVector ι → ℝ) := η.contDiff
  obtain ⟨B₀, hB₀⟩ := (hηsmooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (η.hasCompactSupport.fderiv ℝ)
  let B : ℝ := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  have hDη : ∀ x, ‖differentialCoordinates (η : CoordinateVector ι → ℝ) x‖ ≤ B :=
    fun x => (differential_norm_le η x).trans ((hB₀ x).trans (le_max_right _ _))
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  let R₀ : ℝ := max 1 M
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hkbound : tsupport κ ⊆ Metric.closedBall 0 R₀ := by
    intro z hz
    change dist z 0 ≤ R₀
    rw [dist_zero_right]
    exact (hM z hz).trans (le_max_right _ _)
  let C₀ := absorptionConstant (ι := ι) c D B
  let C := (2 / c ^ 2) * C₀ * (D ^ 2 + 1 + CR)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀, absorptionConstant]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨r / R₀, C, div_pos hr hR₀, hC, ?_⟩
  intro w hw δ hδ hsmall
  let u := localizedInput G S hS hG hpos K (isCompact_closedBall p (2 * r)) hKS w
  let k := scaledKernel κ δ
  let v := mollification k u
  let F := distributionFlux G k u
  let R := commutatorRemainder G k u
  have hu := localized_support G S K hS hG hpos (isCompact_closedBall p (2 * r)) hKS w
  have hk : ContDiff ℝ ∞ k := scaledKernel_contDiff κ hκ δ
  have hkc : HasCompactSupport k := scaledKernel_hasCompactSupport κ hc hδ
  have hk0 : ∀ z, 0 ≤ k z := fun z => mul_nonneg (by positivity) (hκ0 _)
  have hk1 : (∫ z, k z ∂μ) = 1 := (scaled_mass κ hδ).trans hκ1
  have hkI : Integrable k μ := hk.continuous.integrable_of_hasCompactSupport hkc
  have hv : ContDiff ℝ ∞ v := mollification_smooth k hk hkc u
  have hv2 := mollification_memLp_sq k hkI hk0 hk1 u
  obtain ⟨U, hU, hUnorm⟩ := density_input G S K hG hpos (isCompact_closedBall p (2 * r)) hKS
    u hu D hD0 (fun y hy => (hb y hy).2.1)
  let src := mollification k U
  have hsrc : ContDiff ℝ ∞ src := mollification_smooth k hk hkc U
  have hsrc2 := mollification_memLp_sq k hkI hk0 hk1 U
  have hsrcraw (x : CoordinateVector ι) : src x = ∫ y, u y * metricDensity G y * k (x - y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hU] with y hy
    change U y * k (x - y) = u y * metricDensity G y * k (x - y)
    rw [hy]
    ring
  have hF : ContDiff ℝ ∞ F := fixed_distributionFlux_smooth G S hS hG hpos p r hr houter u hu k hk hkc
  have hflux (x : CoordinateVector ι) : F x = metricFlux G v x - R x := by
    have he := mollified_flux_eq_distribution_add_commutator G k hk hkc u x
    change metricFlux G v x = F x + R x at he
    exact (eq_sub_iff_add_eq).mpr he.symm
  have hdiv (x : CoordinateVector ι) (hx : x ∈ O) : divergence F x = src x := by
    rw [hsrcraw]
    exact fixed_outer_mollified_pde G S K hS hG hpos (isCompact_closedBall p (2 * r)) hKS w hw
      k hk hkc x (translated_support κ p x hkbound hδ hx ((lt_div_iff₀ hR₀).mp hsmall).le)
  have hmetricFlux : ContinuousOn (metricFlux G v) O := by
    have hA := (ellipticMatrix_contDiffOn G S hG hpos).continuousOn.mono hOS
    have hd := (differential_smooth v hv).continuous.continuousOn (s := O)
    exact (mulVec_continuousOn hA hd).congr fun x _ => (ellipticMatrix_mul_differential G v x).symm
  have hRcont : ContinuousOn R O := by
    have he : R = fun x => metricFlux G v x - F x := funext fun x => by
      rw [hflux x]
      abel
    rw [he]
    exact hmetricFlux.sub hF.continuous.continuousOn
  have hbounds (x : CoordinateVector ι) (hx : x ∈ O) :
      ‖ellipticMatrix G x‖ ≤ D ∧ ∀ d, c * ‖d‖ ^ 2 ≤ metricQuadratic G x d := by
    have h := hb x (hOK hx)
    exact ⟨h.2.2.1, fun d => (h.2.2.2.2 d).1⟩
  have henergy := actual_cutoff_energy_le G S O hG hpos (isCompact_closedBall p r) hOS
    v η src F R hv η.contDiff hsrc.continuous hF hRcont η.hasCompactSupport hηO
    (fun x _ => hflux x) hdiv c D B hcpos hD0 hB (fun _ => ⟨η.nonneg, η.le_one⟩) hDη hbounds
  have hRlocal := hRbound w δ hδ
  have hRv : (∫ x in O, ∑ i, R x i ^ 2 ∂μ) ≤ CR * ‖u‖ ^ 2 := hRlocal.2
  have hvlocal : (∫ x in O, v x ^ 2 ∂μ) ≤ ‖u‖ ^ 2 :=
    (setIntegral_le_integral hv2.1.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)).trans hv2.2
  have hslocal : (∫ x in O, src x ^ 2 ∂μ) ≤ D ^ 2 * ‖u‖ ^ 2 := by
    have hnorm := (sq_le_sq₀ (norm_nonneg U) (mul_nonneg hD0 (norm_nonneg u))).mpr hUnorm
    exact ((setIntegral_le_integral hsrc2.1.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)).trans
      hsrc2.2).trans (by simpa only [mul_pow] using hnorm)
  have hIweighted : IntegrableOn (fun x => η x ^ 2 * ‖differentialCoordinates v x‖ ^ 2) O μ :=
    ((hηsmooth.continuous.pow 2).mul ((differential_smooth v hv).continuous.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall p r)
  have hinner : Metric.closedBall p (r / 4) ⊆ O := Metric.closedBall_subset_closedBall (by linarith)
  have hintegrable : IntegrableOn (fun x => ‖differentialCoordinates v x‖ ^ 2)
      (Metric.closedBall p (r / 4)) μ :=
    ((differential_smooth v hv).continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall p (r / 4))
  have hweighted : (∫ x in Metric.closedBall p (r / 4), ‖differentialCoordinates v x‖ ^ 2 ∂μ) ≤
      ∫ x in O, η x ^ 2 * ‖differentialCoordinates v x‖ ^ 2 ∂μ := by
    calc
      _ = ∫ x in Metric.closedBall p (r / 4), η x ^ 2 * ‖differentialCoordinates v x‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
        rw [η.one_of_mem_closedBall hx, one_pow, one_mul]
      _ ≤ _ := setIntegral_mono_set hIweighted
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Eventually.of_forall fun _ hx => hinner hx)
  refine ⟨hintegrable, ?_⟩
  have hscaled : c ^ 2 / 2 * (∫ x in O, η x ^ 2 * ‖differentialCoordinates v x‖ ^ 2 ∂μ) ≤
      C₀ * ((D ^ 2 + 1 + CR) * ‖u‖ ^ 2) :=
    henergy.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hslocal, hvlocal, hRv]) hC₀)
  have hposc : 0 < c ^ 2 / 2 := by positivity
  have hfinal : (∫ x in O, η x ^ 2 * ‖differentialCoordinates v x‖ ^ 2 ∂μ) ≤
      (C₀ * ((D ^ 2 + 1 + CR) * ‖u‖ ^ 2)) / (c ^ 2 / 2) :=
    (le_div_iff₀ hposc).mpr (by
      calc
        _ = c ^ 2 / 2 * (∫ x in O, η x ^ 2 * ‖differentialCoordinates v x‖ ^ 2 ∂μ) := mul_comm _ _
        _ ≤ _ := hscaled)
  have heq : (C₀ * ((D ^ 2 + 1 + CR) * ‖u‖ ^ 2)) / (c ^ 2 / 2) = C * ‖u‖ ^ 2 := by
    dsimp only [C]
    field_simp [hcpos.ne']
  exact hweighted.trans (hfinal.trans_eq heq)

section ActualChart
open NumStability.Geometry.Manifold
open BasisChartCoordinates BasisChartDifferentialTransport RiemannianVolumeGluing SmoothScalarDensity
open RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- ACTUAL manifold specialization: the SAME global shifted annihilator,
actual chart-density L2 representative, actual Gram producer and compact
localization discharge ALL weak-equation/ellipticity/input premises. The
outer input is fixed before delta varies; no local PDE/H1 profile remains. -/
theorem actual_chart_cutoff_energy_bound (a : M) (p : CoordinateVector ι) (r : ℝ)
    (hr : 0 < r) (houter : Metric.closedBall p (4 * r) ⊆ basisChartTarget e a)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hκ0 : ∀ z, 0 ≤ κ z) (hκ1 : (∫ z, κ z ∂μ) = 1) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 ≤ C ∧
      ∀ w : Lp ℝ 2 (normalizedChartVolume g e),
        (∀ f : scalarAlgebra (E := E) (M := M),
          inner ℝ w (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) = 0) →
        ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          let G := basisCoordinateMetric g e a
          let S := basisChartTarget e a
          let K := Metric.closedBall p (2 * r)
          let hKS : K ⊆ S := (Metric.closedBall_subset_closedBall (by linarith)).trans houter
          let u := localizedInput G S (basisChartTarget_isOpen e a)
            (basisCoordinateMetric_contDiffOn g e a) (basisCoordinateMetric_posDef g e a)
            K (isCompact_closedBall p (2 * r)) hKS (chartInput g e a w)
          IntegrableOn (fun x => ‖differentialCoordinates (mollification (scaledKernel κ δ) u) x‖ ^ 2)
            (Metric.closedBall p (r / 4)) μ ∧
          (∫ x in Metric.closedBall p (r / 4),
              ‖differentialCoordinates (mollification (scaledKernel κ δ) u) x‖ ^ 2 ∂μ) ≤ C * ‖u‖ ^ 2 := by
  let G := basisCoordinateMetric g e a
  let S := basisChartTarget e a
  have hS := basisChartTarget_isOpen e a
  have hG := basisCoordinateMetric_contDiffOn g e a
  have hpos := basisCoordinateMetric_posDef g e a
  obtain ⟨δ₀, C, hδ₀, hC, hbound⟩ :=
    fixed_outer_cutoff_energy_bound G S hS hG hpos p r hr houter κ hκ hc hκ0 hκ1
  refine ⟨δ₀, C, hδ₀, hC, ?_⟩
  intro w hw
  apply hbound (chartInput g e a w)
  have hρ : AEMeasurable (fun z => ENNReal.ofReal (metricDensity G z)) (μ.restrict S) :=
    ((sqrt_det_contDiffOn G S hG hpos).continuousOn.aemeasurable hS.measurableSet).ennreal_ofReal
  have heWeighted := (coordinateRepresentative_memLp g e a w).coeFn_toLp
  change (chartInput g e a w : CoordinateVector ι → ℝ) =ᵐ[
    (μ.restrict S).withDensity (fun z => ENNReal.ofReal (metricDensity G z))]
      (fun z => w (basisInverseChart e a z)) at heWeighted
  have hh := (ae_withDensity_iff' hρ).mp heWeighted
  have he : (chartInput g e a w : CoordinateVector ι → ℝ) =ᵐ[μ.restrict S]
      fun z => w (basisInverseChart e a z) := by
    filter_upwards [hh, ae_restrict_mem hS.measurableSet] with z hz hzs
    exact hz (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr (hpos z hzs).det_pos))
  intro ψ hψ hcomp hsub
  have hz := (annihilator_chart_test_equation g e a w hw ψ hψ hcomp hsub).2
  refine (integral_congr_ae ?_).trans hz
  filter_upwards [he] with z hzeq
  rw [hzeq]

end ActualChart
end NumStability.Analysis.PartialDifferentialEquations.CoordinateMollifiedCutoffEnergy
