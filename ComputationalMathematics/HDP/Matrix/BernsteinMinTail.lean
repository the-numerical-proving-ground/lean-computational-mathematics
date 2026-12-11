import ComputationalMathematics.Analysis.MatrixBernstein.RealBernstein
import Mathlib.Tactic

/-!
# Bernstein minimum-rate bounds

Compare the rational Bernstein rate with the minimum of quadratic and linear
rates. The matrix tail theorem handles zero variance or a zero common bound
through actual closed-tail probabilities, for every finite independent family.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
open NumStability NumStability.MatrixBernsteinGeneralLaw.Tail
namespace NumStability.HDP.Matrix.BernsteinMinTail

/-- Real `n × n` matrices form a real normed space for the elementwise norm. -/
local instance elementwiseNormedSpace {n : ℕ} : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance borelMeasurableSpace {n : ℕ} : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) := borel _
local instance {n : ℕ} : BorelSpace (Matrix (Fin n) (Fin n) ℝ) := ⟨rfl⟩

/-- A universal comparison of the minimum rate with the rational Bernstein rate. -/
lemma min_rate_le_bernstein {v K t : ℝ} (hv : 0 < v) (hK : 0 < K) (ht : 0 ≤ t) :
    (1 / 4 : ℝ) * min (t ^ 2 / v) (t / K) ≤ (t ^ 2 / 2) / (v + K*t/3) := by
  have hd : 0 < v + K*t/3 := by positivity
  have ha : min (t ^ 2 / v) (t / K) * v ≤ t ^ 2 :=
    (le_div_iff₀ hv).mp (min_le_left _ _)
  have hb : min (t ^ 2 / v) (t / K) * K ≤ t :=
    (le_div_iff₀ hK).mp (min_le_right _ _)
  have hc := mul_le_mul_of_nonneg_right hb ht
  apply (le_div_iff₀ hd).mpr
  nlinarith [sq_nonneg t]

/-- The mixed quadratic/linear bound, with exact tails when either denominator vanishes. -/
theorem min_tail_guarded {n : ℕ} (hn : 0 < n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ) (K : ℝ)
    (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b = X i ω b a)
    (hind : iIndepFun X μ)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    (t : ℝ) (ht : 0 ≤ t) :
    let v := realMatrixOperatorNorm (∑ i, ∫ ω, (X i ω)^2 ∂μ)
    let p := μ.real {ω | t ≤ realMatrixOperatorNorm (∑ i, X i ω)}
    ((v = 0 ∨ K = 0) → ((t = 0 → p = 1) ∧ (0 < t → p = 0))) ∧
      ((v ≠ 0 ∧ K ≠ 0) →
        p ≤ (2 : ℝ)*n*Real.exp (-((1/4 : ℝ)*min (t^2/v) (t/K)))) := by
  let v := realMatrixOperatorNorm (∑ i, ∫ ω, (X i ω)^2 ∂μ)
  let p := μ.real {ω | t ≤ realMatrixOperatorNorm (∑ i, X i ω)}
  change ((v = 0 ∨ K = 0) → ((t = 0 → p = 1) ∧ (0 < t → p = 0))) ∧
    ((v ≠ 0 ∧ K ≠ 0) → p ≤ (2 : ℝ)*n*Real.exp (-((1/4 : ℝ)*min (t^2/v) (t/K))))
  have hbmax : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ max K 0 := by
    intro i
    filter_upwards [hb i] with ω hω
    exact hω.trans (le_max_left _ _)
  constructor
  · intro hz
    constructor
    · intro ht0
      subst t
      simp only [p, Measure.real_def, RealSpecialization.real_norm_tail_zero_eq_one,
        ENNReal.toReal_one]
    · intro htpos
      have he : μ {ω | t ≤ realMatrixOperatorNorm (∑ i, X i ω)} = 0 := by
        rcases hz with hv | hK
        · apply RealSpecialization.real_norm_tail_eq_zero_of_variance_zero μ X hm hsym
            (le_max_right K 0) htpos hbmax
          simpa only [v, pow_two] using hv
        · apply RealSpecialization.real_norm_tail_eq_zero_of_bound_zero μ X _ htpos
          simpa only [hK] using hb
      simp only [p, Measure.real_def, he, ENNReal.toReal_zero]
  · rintro ⟨hv, hK⟩
    have hvpos : 0 < v := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    have hi : Nonempty κ := by
      by_contra hempty
      let : IsEmpty κ := not_nonempty_iff.mp hempty
      apply hv
      simp [v, realMatrixOperatorNorm, realMatrixContinuousLinearMap]
    let := hi
    obtain ⟨ω, hω⟩ := (hb (Classical.arbitrary κ)).exists
    have hKpos : 0 < K :=
      lt_of_le_of_ne ((norm_nonneg _).trans hω) (Ne.symm hK)
    have hd : 0 < v + K*t/3 := by positivity
    have hbase := (RealSpecialization.real_symmetric_norm_tail_bernstein_guarded
      hn μ X K hm hsym hind hmean hb t ht).2 (ne_of_gt hd)
    have hrate := min_rate_le_bernstein hvpos hKpos ht
    have he := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg hrate)) (show 0 ≤ (2 : ℝ)*n by positivity)
    exact hbase.trans (by simpa only [neg_div] using he)

end NumStability.HDP.Matrix.BernsteinMinTail
end
