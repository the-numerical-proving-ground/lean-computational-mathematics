import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Law
import ComputationalMathematics.HDP.Vector.GaussianBallTransport
import ComputationalMathematics.HDP.Vector.GaussianConcentrationFromIsoperimetry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Concentration of intrinsic uniform-ball observables

One positive constant controls the actual mean-centered psi-two norm of every
intrinsic Lipschitz real function on a Euclidean closed ball of radius `sqrt n`.
The constant precedes all finite dimensions, probability spaces and measurable
realizations with the full conditional-volume inclusion law. Integrability is
a conclusion, and the literal attained nonnegative Lipschitz infimum is used,
including optimum zero.

The proof composes the intrinsic function with the actual Gaussian-to-ball
transport and reuses Gaussian concentration from isoperimetry. A measurable
subtype embedding transfers the whole intrinsic law, means and psi-two norm.
The dimension-zero case uses the genuine singleton Gaussian and volume laws.
A universal full-law transport existential is provided as a separate interface.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open NumStability.HDP.Scalar.SubGaussian
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Vector.GaussianBallRadialTransport
open scoped ENNReal NNReal

namespace NumStability.HDP.Vector.UniformBallConcentration

universe u

/-- The intrinsic Euclidean closed ball of radius `sqrt n`, including the singleton at zero. -/
abbrev Ball (n : ℕ) := Metric.closedBall (0 : E n) (Real.sqrt (n : ℝ))

private lemma ball_zero_eq_univ : Ball 0 = Set.univ := by
  ext x
  have hx : x = (0 : E 0) := Subsingleton.elim x 0
  simp [Ball, hx]

private lemma conditional_closedBall_zero_eq_dirac :
    ProbabilityTheory.cond (volume : Measure (E 0)) (Ball 0) = Measure.dirac 0 := by
  rw [ball_zero_eq_univ, volume_euclideanSpace_eq_dirac (Fin 0)]
  simp

private lemma standardGaussian_zero_eq_dirac :
    NumStability.standardGaussianEuclideanMeasure 0 = Measure.dirac (0 : E 0) := by
  unfold NumStability.standardGaussianEuclideanMeasure NumStability.standardGaussianVectorMeasure
  rw [Measure.pi_of_empty _ (0 : Fin 0 → ℝ)]
  rw [Measure.map_dirac' (WithLp.measurable_toLp 2 (Fin 0 → ℝ))]
  exact congrArg (Measure.dirac : E 0 → Measure (E 0)) (Subsingleton.elim _ _)

/-- One fixed dimension-free transport scale. -/
def transportScale : ℝ≥0 := ⟨3 * Real.exp (1 / 2), by positivity⟩

/-- The universal transport scale is strictly positive. -/
lemma transportScale_pos : 0 < transportScale := by
  change (0 : ℝ) < 3 * Real.exp (1 / 2)
  positivity

/-- The actual intrinsic map is constant on the genuine zero-dimensional space. -/
private lemma intrinsicTransport_zero_const :
    gaussianBallIntrinsicMap 0 = fun _ => gaussianBallIntrinsicMap 0 (0 : E 0) := by
  funext x
  exact Subsingleton.elim _ _

/-- The intrinsic transport is Borel measurable in every finite dimension. -/
lemma measurable_intrinsicTransport_all (n : ℕ) : Measurable (gaussianBallIntrinsicMap n) := by
  by_cases hn : 0 < n
  · exact measurable_gaussianBallIntrinsicMap n hn
  · have hn0 : n = 0 := by omega
    subst n
    rw [intrinsicTransport_zero_const]
    exact measurable_const

/-- The same intrinsic map has the universal Lipschitz scale in every finite dimension. -/
lemma intrinsicTransport_lipschitz_all (n : ℕ) :
    LipschitzWith transportScale (gaussianBallIntrinsicMap n) := by
  by_cases hn : 0 < n
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (gaussianBallMap_lipschitz n hn).dist_le_mul x y
  · have hn0 : n = 0 := by omega
    subst n
    rw [intrinsicTransport_zero_const]
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_self]
    exact mul_nonneg transportScale.coe_nonneg dist_nonneg

/-- The full actual ambient inclusion law is valid also for the genuine n=0 law. -/
lemma map_intrinsicTransport_ambient_all (n : ℕ) :
    (NumStability.standardGaussianEuclideanMeasure n).map
        (fun x => (gaussianBallIntrinsicMap n x : E n)) =
      ProbabilityTheory.cond (volume : Measure (E n)) (Ball n) := by
  by_cases hn : 0 < n
  · exact map_gaussianBallMap n hn
  · have hn0 : n = 0 := by omega
    subst n
    have hfunc : (fun x : E 0 => (gaussianBallIntrinsicMap 0 x : E 0)) = fun _ => (0 : E 0) := by
      funext x
      exact Subsingleton.elim _ _
    rw [hfunc, standardGaussian_zero_eq_dirac,
      Measure.map_dirac' measurable_const]
    exact conditional_closedBall_zero_eq_dirac.symm

/-- A universal positive scale precedes every finite-dimensional intrinsic full-law transport.
The zero-dimensional clause uses the actual singleton Gaussian and volume laws. -/
theorem exists_allfinite_gaussian_ball_transport :
    ∃ L0 : ℝ≥0, 0 < L0 ∧ ∀ n : ℕ, ∃ φ : E n → Ball n,
      Measurable φ ∧ LipschitzWith L0 φ ∧
      (NumStability.standardGaussianEuclideanMeasure n).map (fun x => (φ x : E n)) =
        ProbabilityTheory.cond (volume : Measure (E n)) (Ball n) := by
  refine ⟨transportScale, transportScale_pos, ?_⟩
  intro n
  exact ⟨gaussianBallIntrinsicMap n, measurable_intrinsicTransport_all n,
    intrinsicTransport_lipschitz_all n, map_intrinsicTransport_ambient_all n⟩

/-- Full ambient inclusion law determines the entire intrinsic realization law. -/
lemma realization_intrinsic_law {Ω : Type u} [MeasurableSpace Ω] (n : ℕ)
    (P : Measure Ω) (X : Ω → Ball n) (hX : Measurable X)
    (hambient : P.map (fun ω => (X ω : E n)) =
      ProbabilityTheory.cond (volume : Measure (E n)) (Ball n)) :
    HasLaw X ((NumStability.standardGaussianEuclideanMeasure n).map
      (gaussianBallIntrinsicMap n)) P := by
  refine ⟨hX.aemeasurable, ?_⟩
  apply (MeasurableEmbedding.subtype_coe
    (Metric.isClosed_closedBall : IsClosed (Ball n)).measurableSet).map_injective
  calc
    _ = P.map (fun ω => (X ω : E n)) := by
      rw [Measure.map_map measurable_subtype_coe hX]
      rfl
    _ = ProbabilityTheory.cond (volume : Measure (E n)) (Ball n) := hambient
    _ = (NumStability.standardGaussianEuclideanMeasure n).map
        (fun x => (gaussianBallIntrinsicMap n x : E n)) :=
      (map_intrinsicTransport_ambient_all n).symm
    _ = _ := by
      rw [Measure.map_map measurable_subtype_coe (measurable_intrinsicTransport_all n)]
      rfl

/-- One universal positive real constant precedes dimensions, probability spaces,
full-law realizations and all intrinsic real observables. The literal attained
nonnegative optimum, including zero, controls the actual mean-centered gauge. -/
theorem exists_allfinite_ball_realization_concentration :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Ball n),
      Measurable X →
      P.map (fun ω => (X ω : E n)) =
        ProbabilityTheory.cond (volume : Measure (E n)) (Ball n) →
      ∀ f : Ball n → ℝ, (nonnegativeAdmissible f).Nonempty →
        Integrable (fun ω => f (X ω)) P ∧
        PsiTwoNorm P (fun ω => f (X ω) - ∫ η, f (X η) ∂P) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible f)) := by
  obtain ⟨D, hD, hGaussian⟩ :=
    GaussianConcentrationFromIsoperimetry.gaussian_lipschitz_mean_psiTwo_from_isoperimetry
  have hscale : (0 : ℝ) < transportScale := by exact_mod_cast transportScale_pos
  refine ⟨D * (transportScale : ℝ), mul_pos hD hscale, ?_⟩
  intro n Ω _ P _ X hX hambient f hne
  let Γ := NumStability.standardGaussianEuclideanMeasure n
  let φ := gaussianBallIntrinsicMap n
  let μ := Γ.map φ
  let K : ℝ≥0 := NNReal.mk (sInf (nonnegativeAdmissible f)) (sInf_nonnegativeAdmissible_nonneg f hne)
  have hf : LipschitzWith K f := lipschitzWith_sInf_nonnegativeAdmissible f hne
  have hφ : Measurable φ := measurable_intrinsicTransport_all n
  have hφlaw : HasLaw φ μ Γ := ⟨hφ.aemeasurable, rfl⟩
  have hXlaw : HasLaw X μ P := realization_intrinsic_law n P X hX hambient
  have hcomp : LipschitzWith (K * transportScale) (fun x => f (φ x)) :=
    hf.comp (intrinsicTransport_lipschitz_all n)
  obtain ⟨hint, hbound⟩ := hGaussian n (fun x => f (φ x)) (K * transportScale) hcomp
  change Integrable (fun x => f (φ x)) Γ at hint
  change PsiTwoNorm Γ (fun x => f (φ x) - ∫ y, f (φ y) ∂Γ) ≤
    ENNReal.ofReal (D * ((K * transportScale : ℝ≥0) : ℝ)) at hbound
  have hμint : Integrable f μ := by
    exact (integrable_map_measure hf.continuous.measurable.aestronglyMeasurable
      hφ.aemeasurable).mpr hint
  have hmeanφ : (∫ x, f (φ x) ∂Γ) = ∫ x, f x ∂μ :=
    hφlaw.integral_comp hf.continuous.measurable.aestronglyMeasurable
  have hmeanX : (∫ ω, f (X ω) ∂P) = ∫ x, f x ∂μ :=
    hXlaw.integral_comp hf.continuous.measurable.aestronglyMeasurable
  have hμbound : PsiTwoNorm μ (fun x => f x - ∫ y, f y ∂μ) ≤
      ENNReal.ofReal (D * ((K * transportScale : ℝ≥0) : ℝ)) := by
    rw [hmeanφ, psiTwoNorm_comp_hasLaw hφ hφlaw
      (hf.continuous.measurable.fun_sub measurable_const)] at hbound
    exact hbound
  refine ⟨(hXlaw.measurePreserving hX).integrable_comp_of_integrable hμint, ?_⟩
  rw [hmeanX, psiTwoNorm_comp_hasLaw hX hXlaw (hf.continuous.measurable.fun_sub measurable_const)]
  convert hμbound using 1
  congr 1
  simp only [NNReal.coe_mul, K, NNReal.coe_mk]
  ring

/-- The positive-dimensional specialization of the universal realization bound. -/
theorem exists_positive_ball_realization_concentration :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Ball n),
      Measurable X →
      P.map (fun ω => (X ω : E n)) =
        ProbabilityTheory.cond (volume : Measure (E n)) (Ball n) →
      ∀ f : Ball n → ℝ, (nonnegativeAdmissible f).Nonempty →
        Integrable (fun ω => f (X ω)) P ∧
        PsiTwoNorm P (fun ω => f (X ω) - ∫ η, f (X η) ∂P) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible f)) := by
  obtain ⟨C, hC, h⟩ := exists_allfinite_ball_realization_concentration
  refine ⟨C, hC, ?_⟩
  intro n _
  exact h n

/-- In particular the attained optimum-zero case has exactly zero centered gauge. -/
theorem allfinite_ball_realization_optimal_zero {Ω : Type u} [MeasurableSpace Ω]
    (n : ℕ) (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Ball n)
    (hX : Measurable X)
    (hambient : P.map (fun ω => (X ω : E n)) =
      ProbabilityTheory.cond (volume : Measure (E n)) (Ball n))
    (f : Ball n → ℝ) (hne : (nonnegativeAdmissible f).Nonempty)
    (hzero : sInf (nonnegativeAdmissible f) = 0) :
    Integrable (fun ω => f (X ω)) P ∧
      PsiTwoNorm P (fun ω => f (X ω) - ∫ η, f (X η) ∂P) = 0 := by
  obtain ⟨C, _, h⟩ := exists_allfinite_ball_realization_concentration
  obtain ⟨hi, hb⟩ := h n Ω P X hX hambient f hne
  rw [hzero, mul_zero, ENNReal.ofReal_zero] at hb
  exact ⟨hi, le_antisymm hb (zero_le)⟩

end NumStability.HDP.Vector.UniformBallConcentration
