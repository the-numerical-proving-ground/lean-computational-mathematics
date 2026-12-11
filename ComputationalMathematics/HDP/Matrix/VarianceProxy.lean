import ComputationalMathematics.Analysis.MatrixBernstein.RealBernstein
import ComputationalMathematics.HDP.Matrix.OperatorNorm
import Mathlib.Tactic

/-!
# Matrix Bernstein bounds from sums of second-moment norms

The triangle inequality compares the operator norm of the variance sum with
its sum of operator norms. Monotonicity then yields the exact Bernstein bound
with this larger variance proxy. Empty families and zero denominators retain
their actual tail probabilities.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ComplexOrder MatrixOrder Matrix.Norms.Elementwise
open NumStability NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.Tail
namespace NumStability.MatrixBernsteinGeneralLaw.Tail.VarianceProxy

/-- The real normed space structure on real `n × n` matrices given by `Matrix.normedSpace`. -/
local instance elementwiseNormedSpace {n : ℕ} : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance borelMeasurableSpace {n : ℕ} : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) := borel _
local instance {n : ℕ} : BorelSpace (Matrix (Fin n) (Fin n) ℝ) := ⟨rfl⟩

/-- Increasing a positive variance denominator weakens the exact Bernstein rate.
No matrix estimate or desired tail inequality is assumed. -/
lemma bernstein_rate_mono {v V K t : ℝ} (hproxy : v ≤ V)
    (hd : 0 < v + K*t/3) (n : ℕ) :
    (2:ℝ)*n*Real.exp (-((t^2/2)/(v+K*t/3))) ≤
      (2:ℝ)*n*Real.exp (-((t^2/2)/(V+K*t/3))) := by
  have hden : v+K*t/3 ≤ V+K*t/3 := by linarith
  have hdiv : (t^2/2)/(V+K*t/3) ≤ (t^2/2)/(v+K*t/3) :=
    div_le_div_of_nonneg_left (by positivity) hd hden
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hdiv)) (by positivity)

/-- Bernstein concentration with the sum of individual second-moment operator norms.
The finite family may be empty and the bound may be any real number; zero
denominators have exact closed-tail endpoint probabilities. -/
theorem sum_variance_norm_bernstein_guarded {n : ℕ} (hn : 0<n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ) (K : ℝ)
    (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b=X i ω b a)
    (hind : iIndepFun X μ)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ)=0)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω)≤K)
    (t : ℝ) (ht : 0≤t) :
    let V := ∑ i, realMatrixOperatorNorm (∫ ω, (X i ω)^2 ∂μ)
    let D := V+K*t/3
    let p := μ.real {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)}
    (D=0 → ((t=0 → p=1) ∧ (0<t → p=0))) ∧
      (D≠0 → p≤(2:ℝ)*(n:ℝ)*Real.exp (-((t^2/2)/D))) := by
  let v := realMatrixOperatorNorm (∑ i, ∫ ω, (X i ω)^2 ∂μ)
  let V := ∑ i, realMatrixOperatorNorm (∫ ω, (X i ω)^2 ∂μ)
  let d := v+K*t/3
  let D := V+K*t/3
  let p := μ.real {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)}
  change (D=0 → ((t=0 → p=1) ∧ (0<t → p=0))) ∧
    (D≠0 → p≤(2:ℝ)*(n:ℝ)*Real.exp (-((t^2/2)/D)))
  have hbase : (d=0 → ((t=0 → p=1) ∧ (0<t → p=0))) ∧
      (d≠0 → p≤(2:ℝ)*(n:ℝ)*Real.exp (-((t^2/2)/d))) := by
    simpa only [neg_div] using
      RealSpecialization.real_symmetric_norm_tail_bernstein_guarded hn μ X K hm hsym hind hmean hb t ht
  have hvV : v ≤ V := HDP.Matrix.realMatrixOperatorNorm_sum_le
    (fun i => ∫ ω, (X i ω)^2 ∂μ)
  have hdD : d ≤ D := by dsimp only [d,D]; linarith
  by_cases hi : Nonempty κ
  · let := hi
    obtain ⟨ω,hω⟩ := (hb (Classical.arbitrary κ)).exists
    have hK : 0≤K := (norm_nonneg (realMatrixContinuousLinearMap _)).trans hω
    have hvnonneg : 0≤v := norm_nonneg (realMatrixContinuousLinearMap _)
    have hdnonneg : 0≤d := by dsimp only [d]; positivity
    constructor
    · intro hD
      have hd : d=0 := by linarith
      exact hbase.1 hd
    · intro _
      by_cases hd : d=0
      · by_cases ht0 : t=0
        · have hp : p=1 := (hbase.1 hd).1 ht0
          rw [hp]
          have hnR : (1:ℝ)≤(n:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
          simp only [ht0, zero_pow (by decide : 2≠0), zero_div, neg_zero, Real.exp_zero, mul_one]
          linarith
        · have htpos : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
          rw [(hbase.1 hd).2 htpos]
          positivity
      · have hdpos : 0<d := lt_of_le_of_ne hdnonneg (Ne.symm hd)
        exact (hbase.2 hd).trans (bernstein_rate_mono hvV hdpos n)
  · let : IsEmpty κ := not_nonempty_iff.mp hi
    have hV : V=0 := by simp [V]
    have hp : p = if t≤0 then 1 else 0 := by
      dsimp only [p]
      rw [Measure.real_def, RealSpecialization.real_empty_family_tail μ X t]
      split_ifs <;> simp
    constructor
    · intro _
      constructor
      · intro ht0; rw [hp,ht0]; simp
      · intro htpos; rw [hp,ite_eq_right (not_le_of_gt htpos)]
    · intro hD
      by_cases ht0 : t=0
      · have : D=0 := by simp [D,hV,ht0]
        exact False.elim (hD this)
      · have htpos : 0<t := lt_of_le_of_ne ht (Ne.symm ht0)
        rw [hp,ite_eq_right (not_le_of_gt htpos)]
        positivity

end NumStability.MatrixBernsteinGeneralLaw.Tail.VarianceProxy

end
