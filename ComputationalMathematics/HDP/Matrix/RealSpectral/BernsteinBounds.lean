import ComputationalMathematics.HDP.Matrix.RealSpectral.Laplace

/-!
# BernsteinBounds

Derived moments, zero-variance cases and exact guarded one-sided Bernstein rates.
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

/-- Real `n × n` matrices form a real normed space for the elementwise norm. -/
local instance bernsteinBoundsRealNS {n : ℕ} : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance bernsteinBoundsRealMS {n : ℕ} : MeasurableSpace (RealMatrix n) := borel _
local instance bernsteinBoundsRealBS {n : ℕ} : BorelSpace (RealMatrix n) := ⟨rfl⟩
/-- The Borel σ-algebra on complex `n × n` C⋆-matrices. -/
local instance bernsteinBoundsComplexMS {n : ℕ} : MeasurableSpace (CStarMatrix (Fin n) (Fin n) ℂ) := borel _
local instance bernsteinBoundsComplexBS {n : ℕ} : BorelSpace (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
local instance bernsteinBoundsComplexFD {n : ℕ} : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ]
    CStarMatrix (Fin n) (Fin n) ℂ).toLinearEquiv.finiteDimensional
local instance bernsteinBoundsRealFD {n : ℕ} : FiniteDimensional ℝ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  FiniteDimensional.trans ℝ ℂ _
/-- Complex `n × n` C⋆-matrices as a normed algebra over `ℚ`, by restriction of scalars. -/
local instance bernsteinBoundsRatNA {n : ℕ} : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _


/-- All ordinary first and square moments follow from the actual bound, for arbitrary K. -/
@[nolint unusedArguments]
lemma actual_moments {n : ℕ} {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → RealMatrix n) (hm : ∀ i, Measurable (X i))
    {K : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K) :
    ∀ i, Integrable (X i) μ ∧ Integrable (fun ω => (X i ω)^2) μ := by
  intro i
  have hi := bounded_real_integrable μ (hm i) (le_max_right K 0)
    ((hb i).mono (fun _ h => h.trans (le_max_left K 0)))
  simpa only [pow_two] using hi

/-- Vanishing variance OR an actual zero bound forces every summand and its sum to vanish. -/
lemma sum_ae_zero_of_variance_or_bound {n : ℕ}
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → RealMatrix n) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω))
    {K : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    (hz : realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ) = 0 ∨ K = 0) :
    (∀ i, X i =ᵐ[μ] 0) ∧ (∀ᵐ ω ∂μ, ∑ i, X i ω = 0) := by
  have heach : ∀ i, X i =ᵐ[μ] 0 := by
    rcases hz with hv | hK
    · apply real_ae_zero_of_variance_zero μ X hm hsym (le_max_right K 0) _ hv
      intro i
      exact (hb i).mono (fun _ h => h.trans (le_max_left K 0))
    · intro i
      filter_upwards [hb i] with ω hω
      have hc : finiteComplexCStarMatrix (X i ω) = 0 := by
        apply norm_eq_zero.mp
        apply le_antisymm _ (norm_nonneg _)
        simpa only [norm_complexification_eq_real_operatorNorm, hK] using hω
      have hr := congrArg (realPartCLM (ι := Fin n)) hc
      simpa only [realPart_complexification, map_zero, Pi.zero_apply] using hr
  refine ⟨heach, ?_⟩
  have hall : ∀ᵐ ω ∂μ, ∀ i, X i ω = 0 := Filter.eventually_all.2 heach
  filter_upwards [hall] with ω hω
  simp only [hω, Finset.sum_const_zero]

/-- Every nonzero-denominator exact rational ONE-sided bound, with no K-sign restriction. -/
theorem real_largest_tail_bernstein_guarded {n : ℕ} (hn : 0 < n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → RealMatrix n) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, RawSymmetric (X i ω))
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    {K t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    (hind : iIndepFun X μ)
    (_hD : realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ) + K*t/3 ≠ 0) :
    μ.real {ω | t ≤ largestEigenvalue (∑ i, X i ω)} ≤
      (n : ℝ) * Real.exp (-(t^2/2) /
        (realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ) + K*t/3)) := by
  classical
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let v := realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ)
  by_cases hv : v = 0
  · have hz := (sum_ae_zero_of_variance_or_bound μ X hm hsym hb (Or.inl hv)).2
    have hp := largest_tail_of_ae_zero hn μ (fun ω => ∑ i, X i ω) hz t
    rcases eq_or_lt_of_le ht with ht0 | htpos
    · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
      rw [← ht0] at hp ⊢
      have hp0 : μ.real {ω | 0 ≤ largestEigenvalue (∑ i, X i ω)} = 1 := by
        simpa using hp
      rw [hp0]
      simpa using hnR
    · rw [hp, ite_eq_right (not_le_of_gt htpos)]
      positivity
  · have hvpos : 0 < v := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    have hi : Nonempty κ := by
      by_contra h
      let : IsEmpty κ := not_nonempty_iff.mp h
      apply hv
      simp [v, realMatrixOperatorNorm, realMatrixContinuousLinearMap]
    let := hi
    obtain ⟨ω, hω⟩ := (hb (Classical.arbitrary κ)).exists
    have hK : 0 ≤ K := (norm_nonneg (realMatrixContinuousLinearMap _)).trans hω
    obtain ⟨hl, hw, he⟩ := bernstein_optimizer hvpos hK ht
    have hp := real_largest_tail_chernoff_nonnegative_bound hn μ X hm hsym hmean
      hl hK hw hb hind (t := t)
    simpa only [v, he, neg_div] using hp


/-- The exact product window and exponent in the genuine strictly positive interior. -/
lemma parameter_interior {v K t : ℝ} (hv : 0 < v) (hK : 0 < K) (ht : 0 < t) :
    let D := v + K*t/3
    let lam := t / D
    0 < lam ∧ |lam| * K < 3 ∧
      -lam*t + ((lam^2/2)/(1-|lam| *K/3))*v = -(t^2/2)/D := by
  obtain ⟨hl, hw, he⟩ := bernstein_optimizer hv hK.le ht.le
  dsimp only
  refine ⟨div_pos ht (by positivity), ?_, ?_⟩
  · simpa only [abs_of_nonneg hl] using hw
  · rw [abs_of_nonneg hl]
    calc
      _ = bernsteinG (t / (v+K*t/3)) K * v - (t / (v+K*t/3)) * t := by
        unfold bernsteinG
        ring
      _ = _ := by simpa only [neg_div] using he


end NumStability.HDP.Matrix.RealSpectral
