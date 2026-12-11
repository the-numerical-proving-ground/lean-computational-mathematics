import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinParameterOperatorNorm.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.BernsteinReflection

/-!
# Proof of the matrix Bernstein parameter optimization

The Chernoff bounds for `λ_max(S)` and `λ_max(-S)` come from the general matrix Bernstein
estimates applied to the families `Xᵢ` and `-Xᵢ`. The identity `‖S‖ = max(λ_max(S), λ_max(-S))`
for symmetric `S` gives the union bound for the norm. The parameter `λ = t / D` is admissible
when `t, v, K > 0` (`parameter_interior`). If `v = 0` or `K = 0`, then `S = 0` almost surely
(`sum_ae_zero_of_variance_or_bound`) and the tail probabilities are computed directly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.MatrixBernsteinParameterOperatorNorm
open NumStability
open NumStability.HDP.Matrix.RealSpectral
open NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization
/-- Real `n × n` matrices as a normed real vector space (entrywise norm). -/
local instance realNS (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMS (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _
/-- Real `n × n` matrices with their Borel σ-algebra form a Borel space. -/
local instance realBS (n : ℕ) : BorelSpace (RealMatrix n) := ⟨rfl⟩

private theorem guarded_bounds {n N : ℕ} (hn : 0 < n)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → RealMatrix n) (K : ℝ)
    (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ o ∂μ, RawSymmetric (X i o))
    (hmean : ∀ i, (∫ o, X i o ∂μ) = 0)
    (hb : ∀ i, ∀ᵐ o ∂μ, realMatrixOperatorNorm (X i o) ≤ K)
    (hind : iIndepFun X μ) (t : ℝ) (ht : 0 ≤ t)
    (hD : realMatrixOperatorNorm (∑ i, ∫ o, (X i o)^2 ∂μ) + K*t/3 ≠ 0) :
    let rate := Real.exp (-(t^2/2)/(realMatrixOperatorNorm (∑ i, ∫ o, (X i o)^2 ∂μ) + K*t/3))
    μ.real {o | t ≤ largestEigenvalue (∑ i, X i o)} ≤ (n : ℝ)*rate ∧
    μ.real {o | t ≤ largestEigenvalue (-(∑ i, X i o))} ≤ (n : ℝ)*rate ∧
    μ.real {o | t ≤ realMatrixOperatorNorm (∑ i, X i o)} ≤ 2*(n : ℝ)*rate := by
  have hD' : realMatrixOperatorNorm (∑ i, ∫ o, X i o * X i o ∂μ) + K*t/3 ≠ 0 := by
    simpa only [pow_two] using hD
  have hp := real_largest_tail_bernstein_guarded hn μ X hm hsym hmean ht hb hind hD'
  have hm' := real_reflected_largest_tail_bernstein_guarded hn μ X hm hsym hmean ht hb hind hD'
  have hSumSym : ∀ᵐ o ∂μ, RawSymmetric (∑ i, X i o) := by
    filter_upwards [ae_all_iff.mpr hsym] with o ho
    intro r s
    simpa only [Matrix.sum_apply] using Finset.sum_congr rfl
      (fun i (_ : i ∈ Finset.univ) => ho i r s)
  have hUnion := real_norm_tail_le_largest_union hn μ (fun o => ∑ i, X i o) hSumSym t
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_two] using hp
  · simpa only [pow_two] using hm'
  · have h := hUnion.trans (add_le_add hp hm')
    convert h using 1
    simp only [pow_two]
    ring

private theorem zero_tails {n : ℕ} (hn : 0 < n)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → RealMatrix n) (hS0 : ∀ᵐ o ∂μ, S o = 0) (t : ℝ) :
    (t = 0 → μ.real {o | t ≤ largestEigenvalue (S o)} = 1 ∧
      μ.real {o | t ≤ largestEigenvalue (-S o)} = 1 ∧
      μ.real {o | t ≤ realMatrixOperatorNorm (S o)} = 1) ∧
    (0 < t → μ.real {o | t ≤ largestEigenvalue (S o)} = 0 ∧
      μ.real {o | t ≤ largestEigenvalue (-S o)} = 0 ∧
      μ.real {o | t ≤ realMatrixOperatorNorm (S o)} = 0) := by
  have hSneg0 : ∀ᵐ o ∂μ, -S o = 0 := hS0.mono (fun _ h => by rw [h, neg_zero])
  have hp := largest_tail_of_ae_zero hn μ S hS0 t
  have hm' := largest_tail_of_ae_zero hn μ (fun o => -S o) hSneg0 t
  constructor
  · intro ht0
    subst t
    refine ⟨by simpa using hp, by simpa using hm', ?_⟩
    rw [Measure.real_def, real_norm_tail_zero_eq_one μ S, ENNReal.toReal_one]
  · intro htpos
    have hp0 : μ.real {o | t ≤ largestEigenvalue (S o)} = 0 := by
      simpa only [ite_eq_right (not_le_of_gt htpos)] using hp
    have hm0 : μ.real {o | t ≤ largestEigenvalue (-S o)} = 0 := by
      simpa only [ite_eq_right (not_le_of_gt htpos)] using hm'
    have hSym : ∀ᵐ o ∂μ, RawSymmetric (S o) := by
      filter_upwards [hS0] with o ho
      rw [ho]
      intro r s
      rfl
    have hUnion := real_norm_tail_le_largest_union hn μ S hSym t
    refine ⟨hp0, hm0, le_antisymm ?_ ENNReal.toReal_nonneg⟩
    simpa only [hp0, hm0, zero_add] using hUnion

theorem contract : Statement.{u} := by
  intro n N hn
  dsimp only
  intro Ω _ μ _ X K hm hsym hind hmean hb
  classical
  let S : Ω → RealMatrix n := fun o => ∑ i, X i o
  let V : RealMatrix n := ∑ i, ∫ o, (X i o)^2 ∂μ
  let v : ℝ := realMatrixOperatorNorm V
  let Xneg : Fin N → Ω → RealMatrix n := fun i o => -X i o
  have hnegm (i : Fin N) : Measurable (Xneg i) := (hm i).neg
  have hnegsym (i : Fin N) : ∀ᵐ o ∂μ, RawSymmetric (Xneg i o) := by
    filter_upwards [hsym i] with o ho
    intro r s
    simpa only [Xneg, Matrix.neg_apply] using congrArg Neg.neg (ho r s)
  have hnegb (i : Fin N) : ∀ᵐ o ∂μ, realMatrixOperatorNorm (Xneg i o) ≤ K := by
    filter_upwards [hb i] with o ho
    change ‖NumStability.HDP.Matrix.realMatrixContinuousLinearMapLinear n n (-X i o)‖ ≤ K
    simpa only [map_neg, norm_neg] using! ho
  have hSsym : ∀ᵐ o ∂μ, RawSymmetric (S o) := by
    filter_upwards [ae_all_iff.mpr hsym] with o ho
    intro r s
    simpa only [S, Matrix.sum_apply] using Finset.sum_congr rfl
      (fun i (_ : i ∈ Finset.univ) => ho i r s)
  have hmom := actual_moments μ X hm hb
  have hY := finite_sum_largest_exponential_inputs hn μ X hm hsym hb (theta := 0) (by rfl)
  have hYneg := finite_sum_largest_exponential_inputs hn μ Xneg hnegm hnegsym hnegb (theta := 0) (by rfl)
  have hnegobs : (fun o => largestEigenvalue (∑ i, Xneg i o)) =
      (fun o => largestEigenvalue (-S o)) := by simp only [Xneg, S, Finset.sum_neg_distrib]
  have hNormZero : μ.real {o | 0 ≤ realMatrixOperatorNorm (S o)} = 1 := by
    rw [Measure.real_def, real_norm_tail_zero_eq_one μ S, ENNReal.toReal_one]
  refine ⟨fun i => (hmom i).1, fun i => (hmom i).2, hY.1, ?_, ?_, ?_, ?_⟩
  · simpa only [hnegobs] using hYneg.1
  · simp only [pow_two, neg_mul_neg]
  · filter_upwards [hSsym] with o ho
    obtain ⟨lam, U, hd⟩ := exists_raw_data (S o) ho
    exact (euclidean_operator_norm_eq_sup_abs hn hd).trans (sup_abs_eq_two_extrema hn hd)
  · intro t ht
    have hnullP : NullMeasurableSet {o | t ≤ largestEigenvalue (S o)} μ := hY.2.1 t
    have hnullM : NullMeasurableSet {o | t ≤ largestEigenvalue (-S o)} μ := by
      simpa only [Xneg, S, Finset.sum_neg_distrib] using hYneg.2.1 t
    have hUnion := real_norm_tail_le_largest_union hn μ S hSsym t
    refine ⟨hnullP, hnullM, hUnion, ?_, ?_, ?_, ?_, ?_⟩
    · intro lam hlam hwin
      have hInt := (finite_sum_largest_exponential_inputs hn μ X hm hsym hb hlam.le).2.2
      have hIntNeg := (finite_sum_largest_exponential_inputs hn μ Xneg hnegm hnegsym hnegb hlam.le).2.2
      refine ⟨hInt, ?_, ?_, ?_⟩
      · simpa only [Xneg, S, Finset.sum_neg_distrib] using hIntNeg
      · simpa only [V, v, S, pow_two, sub_eq_add_neg, neg_mul, add_comm] using
          real_largest_tail_chernoff hn μ X hm hsym hmean hlam.le ht hwin hb hind
      · simpa only [V, v, S, pow_two, sub_eq_add_neg, neg_mul, add_comm] using
          real_reflected_largest_tail_chernoff hn μ X hm hsym hmean hlam.le ht hwin hb hind
    · rintro ⟨htpos, hvpos, hKpos⟩
      exact parameter_interior hvpos hKpos htpos
    · intro hD
      exact guarded_bounds hn μ X K hm hsym hmean hb hind t ht hD
    · intro hz
      have hz' : realMatrixOperatorNorm (∑ i, ∫ o, X i o * X i o ∂μ) = 0 ∨ K = 0 := by
        simpa only [v, V, pow_two] using hz
      have heach := sum_ae_zero_of_variance_or_bound μ X hm hsym hb hz'
      have hS0 : ∀ᵐ o ∂μ, S o = 0 := heach.2
      have hzero := zero_tails hn μ S hS0 t
      exact ⟨hS0, hzero.1, hzero.2⟩
    · intro ht0
      subst t
      exact ⟨measureReal_le_one, measureReal_le_one, hNormZero⟩

end NumStability.HDP.Contract.MatrixBernsteinParameterOperatorNorm
