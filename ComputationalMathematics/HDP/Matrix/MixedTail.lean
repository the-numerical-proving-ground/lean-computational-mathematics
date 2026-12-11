import ComputationalMathematics.Analysis.MatrixBernstein.RealBernstein
import ComputationalMathematics.HDP.Matrix.OperatorNormIntegrability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Mixed-tail estimates for bounded independent real-symmetric matrix sums.
The variance is computed from actual matrix laws; no tail or variance oracle
is a data hypothesis. Empty finite families and zero variance are retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.MixedTail
open NumStability
open NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization

/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
/-- Real square matrices as a real normed space under the entrywise supremum norm. -/
local instance realMatrixNormedSpace {n : ℕ} : NormedSpace ℝ (Mat n) := Matrix.normedSpace
/-- The Borel measurable structure on real square matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

/-- Elementary inversion of the Bernstein denominator in the positive-variance branch. -/
lemma bernstein_root_threshold {v K s : ℝ} (hv : 0 < v) (hK : 0 ≤ K) (hs : 0 < s) :
    let t := Real.sqrt (2 * v * s) + (2 / 3 : ℝ) * K * s
    0 < t ∧ 0 < v + K * t / 3 ∧ s ≤ (t ^ 2 / 2) / (v + K * t / 3) := by
  let q := Real.sqrt (2 * v * s)
  let t := q + (2 / 3 : ℝ) * K * s
  have hvs : 0 < 2 * v * s := by positivity
  have hq : 0 < q := Real.sqrt_pos.2 hvs
  have hq2 : q ^ 2 = 2 * v * s := Real.sq_sqrt hvs.le
  have hb : 0 ≤ (2 / 3 : ℝ) * K * s := by positivity
  have ht : 0 < t := by dsimp only [t]; linarith
  have hD : 0 < v + K * t / 3 := by positivity
  have hprod : 0 ≤ q * K * s := mul_nonneg (mul_nonneg hq.le hK) hs.le
  refine ⟨ht, hD, ?_⟩
  apply (le_div_iff₀ hD).2
  dsimp only [t]
  nlinarith [hq2, hprod]

/-- Exact probability lower bound for the actual operator norm of an independent
bounded centered real-symmetric matrix sum, in every finite family including the empty family. -/
theorem real_symmetric_sum_mixed_tail {n : ℕ} (hn : 2 ≤ n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Mat n) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b = X i ω b a)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    (hind : iIndepFun X μ) (u : ℝ) (hu : 0 ≤ u) :
    let v := realMatrixOperatorNorm (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ)
    1 - 2 * Real.exp (-u) ≤ μ.real {ω |
      realMatrixOperatorNorm (∑ i, X i ω) ≤
        Real.sqrt (2 * v * (Real.log (n : ℝ) + u)) +
          (2 / 3 : ℝ) * K * (Real.log (n : ℝ) + u)} := by
  let v := realMatrixOperatorNorm (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ)
  let s := Real.log (n : ℝ) + u
  let t := Real.sqrt (2 * v * s) + (2 / 3 : ℝ) * K * s
  let Y : Ω → ℝ := fun ω => realMatrixOperatorNorm (∑ i, X i ω)
  let good : Set Ω := {ω | Y ω ≤ t}
  change 1 - 2 * Real.exp (-u) ≤ μ.real good
  have hn0 : 0 < n := by omega
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR : (1 : ℝ) < (n : ℝ) := by linarith
  have hnpos : 0 < (n : ℝ) := by linarith
  have hs : 0 < s := by
    have hlog := Real.log_pos hnR
    dsimp only [s]
    linarith
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have hv0 : 0 ≤ v := norm_nonneg (realMatrixContinuousLinearMap _)
  have hmSum : Measurable (fun ω => ∑ i, X i ω) :=
    Finset.measurable_sum Finset.univ (fun i _ => hm i)
  have hmNorm : Measurable (fun B : Mat n => realMatrixOperatorNorm B) :=
    (continuous_realMatrixOperatorNorm n n).borel_measurable
  have hmY : Measurable Y := hmNorm.comp hmSum
  have hgood : MeasurableSet good := measurableSet_le hmY measurable_const
  by_cases hv : v = 0
  · have hv' : realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ) = 0 := by
      simpa only [v, pow_two] using hv
    have hz := real_ae_zero_of_variance_zero μ X hm hsym hK hb hv'
    have hall := Filter.eventually_all.2 hz
    have hnorm0 : realMatrixOperatorNorm (0 : Mat n) = 0 := by
      have hc : finiteComplexCStarMatrix (0 : Mat n) = 0 := complexification_matrix_zero
      have hnc : ‖finiteComplexCStarMatrix (0 : Mat n)‖ = 0 := by
        rw [hc]
        exact norm_zero
      simpa only [norm_complexification_eq_real_operatorNorm] using hnc
    have hfull : ∀ᵐ ω ∂μ, ω ∈ good := by
      filter_upwards [hall] with ω hω
      have hsum : (∑ i, X i ω) = 0 := by
        simp only [Pi.zero_apply] at hω
        simp [hω]
      change realMatrixOperatorNorm (∑ i, X i ω) ≤ t
      rw [hsum, hnorm0]
      exact ht0
    have hp : μ good = 1 := (mem_ae_iff_prob_eq_one (μ := μ) hgood).1 hfull
    have hpReal : μ.real good = 1 := by
      rw [Measure.real_def, hp, ENNReal.toReal_one]
    rw [hpReal]
    linarith [Real.exp_pos (-u)]
  · have hvpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv)
    obtain ⟨ht, hD, hinvert⟩ := bernstein_root_threshold hvpos hK hs
    have ht' : 0 ≤ t := ht.le
    have hD' : 0 < realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ) + K * t / 3 := by
      simpa only [v, t, pow_two] using hD
    have hraw := real_symmetric_norm_tail_bernstein hn0 μ X hm hsym hmean hK ht' hb hind hD'
    have htail : μ.real {ω | t ≤ Y ω} ≤
        2 * (n : ℝ) * Real.exp (-((t ^ 2 / 2) / (v + K * t / 3))) := by
      simpa only [Y, v, pow_two] using hraw
    have hExp : Real.exp (-((t ^ 2 / 2) / (v + K * t / 3))) ≤ Real.exp (-s) :=
      Real.exp_le_exp.mpr (neg_le_neg hinvert)
    have hfactor : 0 ≤ 2 * (n : ℝ) := by positivity
    have hExpExact : Real.exp (-s) = (n : ℝ)⁻¹ * Real.exp (-u) := by
      dsimp only [s]
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hnpos]
    have hRateExact : 2 * (n : ℝ) * Real.exp (-s) = 2 * Real.exp (-u) := by
      rw [hExpExact]
      calc
        2 * (n : ℝ) * ((n : ℝ)⁻¹ * Real.exp (-u)) =
            2 * ((n : ℝ) * (n : ℝ)⁻¹) * Real.exp (-u) := by ring
        _ = 2 * Real.exp (-u) := by rw [mul_inv_cancel₀ hnpos.ne', mul_one]
    have htailFinal : μ.real {ω | t ≤ Y ω} ≤ 2 * Real.exp (-u) :=
      htail.trans ((mul_le_mul_of_nonneg_left hExp hfactor).trans_eq hRateExact)
    have hbadSubset : goodᶜ ⊆ {ω | t ≤ Y ω} := by
      intro ω hω
      change ¬ Y ω ≤ t at hω
      exact le_of_lt (lt_of_not_ge hω)
    have hbad : μ.real goodᶜ ≤ 2 * Real.exp (-u) :=
      (measureReal_mono (μ := μ) hbadSubset).trans htailFinal
    have htotal : μ.real good + μ.real goodᶜ = 1 := by
      simpa only [probReal_univ] using measureReal_add_measureReal_compl (μ := μ) hgood
    linarith

/-- Bounded actual laws also supply first and second matrix moments and sum-norm
integrability; the same exact mixed-tail estimate retains all zero endpoints. -/
theorem real_symmetric_sum_mixed_tail_with_moments {n : ℕ} (hn : 2 ≤ n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Mat n) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b = X i ω b a)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    (hind : iIndepFun X μ) :
    let v := realMatrixOperatorNorm (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ)
    (∀ i, Integrable (X i) μ) ∧
    (∀ i, Integrable (fun ω => (X i ω) ^ 2) μ) ∧
    Integrable (fun ω => realMatrixOperatorNorm (∑ i, X i ω)) μ ∧
    ∀ u : ℝ, 0 ≤ u → 1 - 2 * Real.exp (-u) ≤ μ.real {ω |
      realMatrixOperatorNorm (∑ i, X i ω) ≤
        Real.sqrt (2 * v * (Real.log (n : ℝ) + u)) +
          (2 / 3 : ℝ) * K * (Real.log (n : ℝ) + u)} := by
  have hXi (i : κ) : Integrable (X i) μ := (bounded_real_integrable μ (hm i) hK (hb i)).1
  have hX2i (i : κ) : Integrable (fun ω => (X i ω) ^ 2) μ := by
    simpa only [pow_two] using (bounded_real_integrable μ (hm i) hK (hb i)).2
  have hSum : Integrable (fun ω => ∑ i, X i ω) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hXi i)
  have hSumNorm : Integrable (fun ω => realMatrixOperatorNorm (∑ i, X i ω)) μ := by
    have hC := NumStability.MatrixBernsteinGeneralLaw.integrable_complexification hSum
    have hCN : Integrable (fun ω => ‖finiteComplexCStarMatrix (∑ i, X i ω)‖) μ := hC.norm
    simpa only [norm_complexification_eq_real_operatorNorm] using hCN
  refine ⟨hXi, hX2i, hSumNorm, ?_⟩
  intro u hu
  exact real_symmetric_sum_mixed_tail hn μ X hm hsym hmean hK hb hind u hu

end NumStability.HDP.Matrix.MixedTail
