import ComputationalMathematics.HDP.Matrix.BoundedIsotropicGram
import ComputationalMathematics.HDP.Matrix.IsotropicRows
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Singular-value bands for independent bounded isotropic rows

The actual Gram bound gives a singular-value band with coefficient eight and
failure probability `2 * exp (-(t² * log n))`. Every positive column dimension
and every finite row count are covered, including dimension one and no samples.
The final interface places one pair of positive constants before all data and
expresses the tail using a real power. No identical-distribution or row-mean-zero
assumption is required.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.BoundedIsotropicRows
open NumStability
open RankOneSamples RankOneMoments RealSpectral CenteredRankOneVariance
open BoundedSampleSecondMoment

/-- Real square matrices as a real normed space under the entrywise supremum norm. -/
local instance boundedRowsNormedSpace {n : ℕ} : NormedSpace ℝ (Mat n) := Matrix.normedSpace
/-- The Borel measurable structure on real square matrices. -/
local instance boundedRowsMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance boundedRowsBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

/-- Independent bounded isotropic row inputs give an explicit universal coefficient8
band. The predecessor notation represents every column dimension at least2. -/
theorem independent_bounded_isotropic_singular_band {k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xi : Fin m → Ω → Vec (k + 1)) (hXi : ∀ i, Measurable (Xi i))
    (hind : iIndepFun Xi μ) {K : ℝ}
    (hmean : ∀ i, meanOuter μ (Xi i) = 1)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Xi i ω‖ ≤ K * Real.sqrt (k + 1 : ℝ))
    (t : ℝ) (ht : 1 ≤ t) :
    let B := 8 * K * t * Real.sqrt ((k + 1 : ℝ) * Real.log (k + 1 : ℝ))
    1 - 2 * Real.exp (-(t ^ 2 * Real.log (k + 1 : ℝ))) ≤ μ.real {ω |
      Real.sqrt (m : ℝ) - B ≤ rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) (Fin.last k) ∧
      rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) (Fin.last k) ≤
        rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) 0 ∧
      rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) 0 ≤ Real.sqrt (m : ℝ) + B} := by
  have hn : 2 ≤ k + 1 := by omega
  have hbN : ∀ i, ∀ᵐ ω ∂μ, ‖Xi i ω‖ ≤ K * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hb
  have hK := (bound_parameter_and_square_data (by omega : 0 < k + 1) μ
    (Xi ⟨0, hm⟩) (hXi _) (hmean _) (hbN _)).1
  let x := K * t * Real.sqrt ((k + 1 : ℝ) * Real.log (k + 1 : ℝ) / (m : ℝ))
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnR : (1 : ℝ) < (k + 1 : ℝ) := by exact_mod_cast (by omega : 1 < k + 1)
  have hlog : 0 < Real.log (k + 1 : ℝ) := Real.log_pos hnR
  have hx : 0 < x := by dsimp [x]; positivity
  have hroot : Real.sqrt (m : ℝ) * Real.sqrt ((k + 1 : ℝ) * Real.log (k + 1 : ℝ) / (m : ℝ)) =
      Real.sqrt ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) := by
    rw [← Real.sqrt_mul hmR.le]
    congr 1
    field_simp [hmR.ne']
  have hscale : Real.sqrt (m : ℝ) * (8 * x) =
      8 * K * t * Real.sqrt ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) := by
    dsimp [x]
    calc
      _ = 8 * K * t * (Real.sqrt (m : ℝ) *
          Real.sqrt ((k + 1 : ℝ) * Real.log (k + 1 : ℝ) / (m : ℝ))) := by ring
      _ = _ := by rw [hroot]
  have hprob := independent_bounded_isotropic_gram_band hn hm μ Xi hXi hind hmean hbN t ht
  simp only [Nat.cast_add, Nat.cast_one] at hprob
  apply hprob.trans
  apply measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsing := extremeSingularValueBounds_of_normalizedGramDeviation hm
    (rowMatrix (fun i => Xi i ω)) (K := 1) (δ := 8 * x) (by norm_num) (by positivity)
    (by simpa only [one_pow, one_mul, x, mul_assoc] using hω)
  simpa only [one_pow, one_mul, hscale] using hsing


/-- Every actual right-Gram singular value of a zero-row matrix is zero. -/
lemma no_rows_singular_value {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin 0) (Fin n) ℝ) (i : Fin n) :
    rectCourantFischerSingularValue A i = 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  have hmap : realMatrixContinuousLinearMap A = 0 := by
    ext x j
    exact Fin.elim0 j
  have hnorm : realMatrixOperatorNorm A = 0 := by
    unfold realMatrixOperatorNorm
    rw [hmap, norm_zero]
  apply le_antisymm ?_ (rectCourantFischerSingularValue_nonneg A i)
  calc
    rectCourantFischerSingularValue A i ≤
        rectCourantFischerSingularValue A ⟨0, hn⟩ :=
      rectCourantFischerSingularValue_antitone A (Fin.zero_le i)
    _ = realMatrixOperatorNorm A := rectCourantFischerSingularValue_zero_eq_operatorNorm hn A
    _ = 0 := hnorm

/-- With no samples the nonnegative-width band holds at every outcome. -/
lemma no_rows_band_probability {k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Matrix (Fin 0) (Fin (k + 1)) ℝ) {B : ℝ} (hB : 0 ≤ B) :
    μ.real {ω |
      -B ≤ rectCourantFischerSingularValue (A ω) (Fin.last k) ∧
      rectCourantFischerSingularValue (A ω) (Fin.last k) ≤
        rectCourantFischerSingularValue (A ω) 0 ∧
      rectCourantFischerSingularValue (A ω) 0 ≤ B} = 1 := by
  have hevent : {ω |
      -B ≤ rectCourantFischerSingularValue (A ω) (Fin.last k) ∧
      rectCourantFischerSingularValue (A ω) (Fin.last k) ≤
        rectCourantFischerSingularValue (A ω) 0 ∧
      rectCourantFischerSingularValue (A ω) 0 ≤ B} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    simp only [Set.mem_ofPred_eq, no_rows_singular_value (by omega : 0 < k + 1)]
    exact ⟨by linarith, le_rfl, hB⟩
  rw [hevent, probReal_univ]

/-- Nonnegative K data retain zero samples and every positive
column dimension. Dimension one has probability lower bound -1; the zero-row
case has success probability one. No concentration claim is made at n=0. -/
theorem independent_bounded_isotropic_singular_band_all_samples {k m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xi : Fin m → Ω → Vec (k + 1)) (hXi : ∀ i, Measurable (Xi i))
    (hind : iIndepFun Xi μ) {K : ℝ} (hK : 0 ≤ K)
    (hmean : ∀ i, meanOuter μ (Xi i) = 1)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Xi i ω‖ ≤ K * Real.sqrt (k + 1 : ℝ))
    (t : ℝ) (ht : 1 ≤ t) :
    let B := 8 * K * t * Real.sqrt ((k + 1 : ℝ) * Real.log (k + 1 : ℝ))
    1 - 2 * Real.exp (-(t ^ 2 * Real.log (k + 1 : ℝ))) ≤ μ.real {ω |
      Real.sqrt (m : ℝ) - B ≤ rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) (Fin.last k) ∧
      rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) (Fin.last k) ≤
        rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) 0 ∧
      rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) 0 ≤ Real.sqrt (m : ℝ) + B} := by
  dsimp only
  by_cases hk : k = 0
  · subst k
    have hleft : 1 - 2 * Real.exp (-(t ^ 2 * Real.log (((0 : ℕ) : ℝ) + 1))) = (-1 : ℝ) := by
      norm_num
    rw [hleft]
    exact le_trans (by norm_num : (-1 : ℝ) ≤ 0) measureReal_nonneg
  · by_cases hm : m = 0
    · subst m
      have hB : 0 ≤ 8 * K * t * Real.sqrt ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) := by
        positivity
      have hevent := no_rows_band_probability μ
        (fun ω => rowMatrix (fun i => Xi i ω)) hB
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_sub, zero_add] at ⊢
      rw [hevent]
      exact sub_le_self _ (by positivity)
    · exact independent_bounded_isotropic_singular_band (by omega) (by omega)
        μ Xi hXi hind hmean hb t ht


/-- The exponential logarithmic tail is the real-power tail on every positive base. -/
lemma exp_neg_sq_mul_log_eq_rpow {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Real.exp (-(t ^ 2 * Real.log x)) = x ^ (-(t ^ 2)) := by
  rw [Real.rpow_def_of_pos hx]
  congr 1
  ring

/-- One pair of positive constants works before all dimensions, sample sizes,
laws and independent row data. The rows may have different distributions and
nonzero vector means. Ordinary finite moments are consequences of the bound. -/
theorem exists_independent_bounded_isotropic_singular_band :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {k m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Xi : Fin m → Ω → Vec (k + 1)) (_hXi : ∀ i, Measurable (Xi i))
        (_hind : iIndepFun Xi μ) {K : ℝ} (_hK : 0 ≤ K)
        (_hmean : ∀ i, meanOuter μ (Xi i) = 1)
        (_hb : ∀ i, ∀ᵐ ω ∂μ, ‖Xi i ω‖ ≤ K * Real.sqrt (k + 1 : ℝ))
        (t : ℝ) (_ht : 1 ≤ t),
        let B := C * K * t * Real.sqrt ((k + 1 : ℝ) * Real.log (k + 1 : ℝ))
        1 - 2 * (k + 1 : ℝ) ^ (-(c * t ^ 2)) ≤ μ.real {ω |
          Real.sqrt (m : ℝ) - B ≤
            rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) (Fin.last k) ∧
          rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) (Fin.last k) ≤
            rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) 0 ∧
          rectCourantFischerSingularValue (rowMatrix (fun i => Xi i ω)) 0 ≤
            Real.sqrt (m : ℝ) + B} := by
  refine ⟨8, 1, by norm_num, by norm_num, ?_⟩
  intro k m Ω _ μ _ Xi hXi hind K hK hmean hb t ht
  have h := independent_bounded_isotropic_singular_band_all_samples μ Xi hXi hind hK hmean hb t ht
  rw [exp_neg_sq_mul_log_eq_rpow (by positivity : 0 < (k + 1 : ℝ)) t] at h
  simpa only [one_mul] using h

end NumStability.HDP.Matrix.BoundedIsotropicRows
end
