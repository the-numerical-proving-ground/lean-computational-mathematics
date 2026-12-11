import ComputationalMathematics.HDP.Matrix.RealSpectral.TraceExponential

/-!
# Laplace

Single-trace Laplace bounds with exact factor n and finite ordinary exponential moments.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.RealSpectral
open NumStability
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.CGF
open NumStability.MatrixBernsteinGeneralLaw.SumMGF
open NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization
open NumStability.MatrixInequalities.GoldenThompson

/-- The real normed space structure on real `n × n` matrices given by `Matrix.normedSpace`. -/
local instance laplaceRealNS {n : ℕ} : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance laplaceRealMS {n : ℕ} : MeasurableSpace (RealMatrix n) := borel _
local instance laplaceRealBS {n : ℕ} : BorelSpace (RealMatrix n) := ⟨rfl⟩
/-- The Borel σ-algebra on complex `n × n` C⋆-matrices. -/
local instance laplaceComplexMS {n : ℕ} : MeasurableSpace (CStarMatrix (Fin n) (Fin n) ℂ) := borel _
local instance laplaceComplexBS {n : ℕ} : BorelSpace (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
local instance laplaceComplexFD {n : ℕ} : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ]
    CStarMatrix (Fin n) (Fin n) ℂ).toLinearEquiv.finiteDimensional
local instance laplaceRealFD {n : ℕ} : FiniteDimensional ℝ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  FiniteDimensional.trans ℝ ℂ _
/-- The rational normed algebra structure on complex `n × n` C⋆-matrices, by restriction of
scalars from `ℂ`. -/
local instance laplaceRatNA {n : ℕ} : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _


/-- Ordinary Markov on a SINGLE trace; no largest-eigenvalue tail premise. -/
lemma largest_tail_le_trace_integral {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Ω → RealMatrix n} (hsa : ∀ᵐ ω ∂μ, RawSymmetric (A ω))
    {theta t : ℝ} (htheta : 0 ≤ theta)
    (hi : Integrable (fun ω => trExp (theta • finiteComplexCStarMatrix (A ω))) μ) :
    μ.real {ω | t ≤ largestEigenvalue (A ω)} ≤
      Real.exp (-theta * t) *
        (∫ ω, trExp (theta • finiteComplexCStarMatrix (A ω)) ∂μ) := by
  let F : Ω → ℝ := fun ω => trExp (theta • finiteComplexCStarMatrix (A ω))
  have hFn : 0 ≤ᵐ[μ] F := by
    filter_upwards [hsa] with ω hω
    exact trExp_nonneg (cstarMatrix_real_smul_isSelfAdjoint
      (finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric _ hω) theta)
  have hsub : {ω | t ≤ largestEigenvalue (A ω)} ≤ᵐ[μ]
      {ω | Real.exp (theta * t) ≤ F ω} := by
    filter_upwards [hsa] with ω hω
    intro h
    exact ((Real.exp_le_exp).2 (mul_le_mul_of_nonneg_left h htheta)).trans
      (exp_largest_le_trace hn hω theta)
  have hm : μ.real {ω | t ≤ largestEigenvalue (A ω)} ≤
      μ.real {ω | Real.exp (theta * t) ≤ F ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hFn hi (Real.exp (theta * t))
  have hdiv : μ.real {ω | Real.exp (theta * t) ≤ F ω} ≤
      (∫ ω, F ω ∂μ) / Real.exp (theta * t) :=
    (le_div_iff₀' (Real.exp_pos _)).2 hmarkov
  calc
    μ.real {ω | t ≤ largestEigenvalue (A ω)} ≤
        (∫ ω, F ω ∂μ) / Real.exp (theta * t) := hm.trans hdiv
    _ = _ := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      simp only [neg_mul]
      ring

/-- Exact factor-n Laplace tail from the original stochastic matrix data. -/
theorem real_largest_tail_chernoff_nonnegative_bound {n : ℕ} (hn : 0 < n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → RealMatrix n) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω))
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    {theta K t : ℝ} (htheta : 0 ≤ theta) (hK : 0 ≤ K)
    (hwin : theta * K < 3)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    (hind : iIndepFun X μ) :
    μ.real {ω | t ≤ largestEigenvalue (∑ i, X i ω)} ≤
      (n : ℝ) * Real.exp (bernsteinG theta K *
        realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ) - theta * t) := by
  classical
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let Y : κ → Ω → CStarMatrix (Fin n) (Fin n) ℂ :=
    fun i ω => finiteComplexCStarMatrix (X i ω)
  let S : Ω → CStarMatrix (Fin n) (Fin n) ℂ := fun ω => ∑ i, Y i ω
  have hmY : ∀ i, Measurable (Y i) := fun i =>
    realMatrixComplexificationCLM.continuous.measurable.comp (hm i)
  have hsaY : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (Y i ω) := by
    intro i
    filter_upwards [hsym i] with ω hω
    exact finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric _ hω
  have hbY : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ K := by
    simpa only [Y, norm_complexification_eq_real_operatorNorm] using hb
  have hmeanY : ∀ i, (∫ ω, Y i ω ∂μ) = 0 := by
    intro i
    change (∫ ω, finiteComplexCStarMatrix (X i ω) ∂μ) = 0
    rw [integral_complexification (bounded_real_integrable μ (hm i) hK (hb i)).1,
      hmean i]
    exact complexification_matrix_zero
  have hiY : iIndepFun Y μ := hind.comp (fun _ => finiteComplexCStarMatrix)
    (fun _ => realMatrixComplexificationCLM.continuous.measurable)
  have hV : (∑ i, ∫ ω, Y i ω * Y i ω ∂μ) =
      finiteComplexCStarMatrix (∑ i, ∫ ω, X i ω * X i ω ∂μ) :=
    variance_complexification μ X hm hK hb
  have hS (ω : Ω) : S ω = finiteComplexCStarMatrix (∑ i, X i ω) :=
    (map_sum realMatrixComplexificationCLM _ _).symm
  have hmS : Measurable S := by fun_prop
  have hbS : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ (Fintype.card κ : ℝ) * K := by
    have hall : ∀ᵐ ω ∂μ, ∀ i, ‖Y i ω‖ ≤ K := Filter.eventually_all.2 hbY
    filter_upwards [hall] with ω hω
    exact (norm_sum_le _ _).trans (by simpa using! Finset.sum_le_sum (fun i _ => hω i))
  have hint : Integrable (fun ω => trExp (theta • S ω)) μ := by
    have hh : ∀ᵐ ω ∂μ, ‖theta • S ω‖ ≤ |theta| * ((Fintype.card κ : ℝ) * K) := by
      filter_upwards [hbS] with ω hω
      simpa only [norm_smul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left hω (abs_nonneg theta)
    simpa only [zero_add] using! integrable_trExp_add_of_bound μ 0
      (hmS.const_smul theta).aestronglyMeasurable hh
  have hSumSym : ∀ᵐ ω ∂μ, RawSymmetric (∑ i, X i ω) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i, RawSymmetric (X i ω) := Filter.eventually_all.2 hsym
    filter_upwards [hall] with ω hω
    intro r s
    simp only [Matrix.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => hω i r s)
  have hp := largest_tail_le_trace_integral hn μ hSumSym htheta
    (by simpa only [hS] using hint) (t := t)
  have hmgf := trace_mgf_le_card_exp_bernstein_variance μ Y hmY hsaY hmeanY
    htheta hK hwin hbY hiY
  have hmgf' : (∫ ω, trExp (theta • finiteComplexCStarMatrix (∑ i, X i ω)) ∂μ) ≤
      (n : ℝ) * Real.exp (bernsteinG theta K *
        realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ)) := by
    have hmgfS : (∫ ω, trExp (theta • S ω) ∂μ) ≤
        (Fintype.card (Fin n) : ℝ) * Real.exp
          (bernsteinG theta K * ‖∑ i, ∫ ω, Y i ω * Y i ω ∂μ‖) := hmgf
    simpa only [hS, hV, norm_complexification_eq_real_operatorNorm,
      Fintype.card_fin] using hmgfS
  refine hp.trans ?_
  calc
    _ ≤ Real.exp (-theta * t) * ((n : ℝ) * Real.exp (bernsteinG theta K *
        realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ))) :=
      mul_le_mul_of_nonneg_left hmgf' (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_sub, neg_mul, Real.exp_neg]; ring


/-- Exact largest-eigenvalue tail of any actual a.e.-zero matrix realization. -/
lemma largest_tail_of_ae_zero {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → RealMatrix n) (hA : ∀ᵐ ω ∂μ, A ω = 0) (t : ℝ) :
    μ.real {ω | t ≤ largestEigenvalue (A ω)} = if t ≤ 0 then 1 else 0 := by
  have he : {ω | t ≤ largestEigenvalue (A ω)} =ᵐ[μ]
      (if t ≤ 0 then (Set.univ : Set Ω) else (∅ : Set Ω)) := by
    filter_upwards [hA] with ω hω
    rw [hω, largest_zero hn]
    by_cases ht : t ≤ 0 <;> simp [ht]
  rw [Measure.real_def, measure_congr he]
  by_cases ht : t ≤ 0 <;> simp [ht]

/-- Every real K is allowed, including negative vacuous bounds on empty families. -/
theorem real_largest_tail_chernoff {n : ℕ} (hn : 0 < n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → RealMatrix n) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω))
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    {theta K t : ℝ} (htheta : 0 ≤ theta) (ht : 0 ≤ t)
    (hwin : |theta| * K < 3)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    (hind : iIndepFun X μ) :
    μ.real {ω | t ≤ largestEigenvalue (∑ i, X i ω)} ≤
      (n : ℝ) * Real.exp (((theta ^ 2 / 2) / (1 - |theta| * K / 3)) *
        realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ) - theta * t) := by
  classical
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  by_cases hK : 0 ≤ K
  · simpa only [bernsteinG, abs_of_nonneg htheta] using
      real_largest_tail_chernoff_nonnegative_bound hn μ X hm hsym hmean
        htheta hK (by simpa only [abs_of_nonneg htheta] using hwin) hb hind
  · have hEmpty : IsEmpty κ := by
      refine ⟨fun i => ?_⟩
      obtain ⟨ω, hω⟩ := (hb i).exists
      exact hK ((norm_nonneg (realMatrixContinuousLinearMap (X i ω))).trans hω)
    let := hEmpty
    have hp := largest_tail_of_ae_zero hn μ (fun ω => ∑ i, X i ω)
      (Filter.Eventually.of_forall (fun ω => by simp)) t
    have hv : realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ) = 0 := by
      simp [realMatrixOperatorNorm, realMatrixContinuousLinearMap]
    rw [hv, mul_zero, zero_sub]
    rcases eq_or_lt_of_le ht with ht0 | htpos
    · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
      rw [← ht0] at hp ⊢
      have hp0 : μ.real {ω | 0 ≤ largestEigenvalue (∑ i, X i ω)} = 1 := by
        simpa using hp
      rw [hp0]
      simpa using hnR
    · rw [hp, ite_eq_right (not_le_of_gt htpos)]
      positivity


/-- Finite ordinary exponential moments and completion-measurable closed spectral events
are consequences of actual measurable bounded inputs, without independence. -/
lemma finite_sum_largest_exponential_inputs {n N : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → RealMatrix n) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω))
    {K : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    {theta : ℝ} (htheta : 0 ≤ theta) :
    AEMeasurable (fun ω => largestEigenvalue (∑ i, X i ω)) μ ∧
      (∀ t : ℝ, NullMeasurableSet {ω | t ≤ largestEigenvalue (∑ i, X i ω)} μ) ∧
      Integrable (fun ω => Real.exp (theta * largestEigenvalue (∑ i, X i ω))) μ := by
  have hcoords : ∀ i r s, Measurable (fun ω => X i ω r s) := by
    intro i r s
    exact (show Continuous (fun A : RealMatrix n => A r s) from
      (continuous_apply s).comp (continuous_apply r)).measurable.comp (hm i)
  obtain ⟨hy, hbound⟩ := finite_sum_largest_eigenvalue_inputs hn μ X hcoords hsym K hb
  refine ⟨hy, fun t => nullMeasurableSet_le aemeasurable_const hy, ?_⟩
  apply (integrable_const (Real.exp (theta * ((N : ℝ) * max K 0)))).mono'
    ((hy.const_mul theta).exp.aestronglyMeasurable)
  filter_upwards [hbound] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω htheta)


end NumStability.HDP.Matrix.RealSpectral
