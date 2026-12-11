import ComputationalMathematics.HDP.Matrix.BoundedSampleSecondMoment
import ComputationalMathematics.HDP.Matrix.CovarianceEstimation
import ComputationalMathematics.HDP.Matrix.CovarianceMixedTail
import Mathlib.Tactic

/-!
# Gram bounds for independent bounded isotropic rows

A common identity outer mean and an almost-sure Euclidean row bound supply all
ordinary second moments, force the bound parameter to be at least one for
nonempty samples, and give an explicit matrix Bernstein bound for the actual
normalized right Gram matrix. The rows need not have the same law or zero mean.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.BoundedIsotropicRows
open NumStability
open RankOneSamples RankOneMoments RealSpectral CenteredRankOneVariance
open BoundedSampleSecondMoment

/-- The real normed space structure on real square matrices for the entrywise sup norm. -/
local instance boundedGramNormedSpace {n : ℕ} : NormedSpace ℝ (Mat n) := Matrix.normedSpace
/-- The Borel σ-algebra on real square matrices. -/
local instance boundedGramMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance boundedGramBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

/-- The actual matrix whose rows are the given Euclidean vectors. -/
def rowMatrix {m n : ℕ} (X : Fin m → Vec n) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => X i j

/-- The right Gram matrix is the sum of the actual row outer products. -/
lemma gram_eq_sum_outer {m n : ℕ} (X : Fin m → Vec n) :
    (rowMatrix X).transpose * rowMatrix X = ∑ i : Fin m, outer (X i) := by
  ext j k
  simp only [rowMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
    outer, Matrix.vecMulVec_apply]

/-- Isotropy and the literal norm bound force K>=1; it is not an extra data assumption. -/
lemma bound_parameter_and_square_data {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Vec n) (hm : Measurable X) {K : ℝ}
    (hmean : meanOuter μ X = 1)
    (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ K * Real.sqrt (n : ℝ)) :
    1 ≤ K ∧ Integrable (fun ω => ‖X ω‖ ^ 2) μ ∧
      (∀ᵐ ω ∂μ, ‖X ω‖ ^ 2 ≤ K ^ 2 * (n : ℝ)) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hK0 : 0 ≤ K := by
    obtain ⟨ω, hω⟩ := hb.exists
    have hh : 0 * Real.sqrt (n : ℝ) ≤ K * Real.sqrt (n : ℝ) := by
      simpa only [zero_mul] using (norm_nonneg (X ω)).trans hω
    exact le_of_mul_le_mul_right hh hroot
  have hsquare : ∀ᵐ ω ∂μ, ‖X ω‖ ^ 2 ≤ K ^ 2 * (n : ℝ) := by
    filter_upwards [hb] with ω hω
    have h := pow_le_pow_left₀ (norm_nonneg (X ω)) hω 2
    simpa only [mul_pow, Real.sq_sqrt hnR.le] using h
  have h2 : Integrable (fun ω => ‖X ω‖ ^ 2) μ := by
    apply (integrable_const (K ^ 2 * (n : ℝ))).mono'
      (hm.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hsquare] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖X ω‖)] using hω
  have htrace := (CovarianceEstimation.population_moment_data μ X hm h2).2.2.1
  have hnmean : (∫ ω, ‖X ω‖ ^ 2 ∂μ) = (n : ℝ) := by
    rw [← htrace, hmean]
    simp
  have hnM : (n : ℝ) ≤ K ^ 2 * (n : ℝ) := by
    have h := integral_mono_ae h2 (integrable_const (K ^ 2 * (n : ℝ))) hsquare
    simpa only [hnmean, integral_const, probReal_univ, one_smul] using h
  have hKsq : 1 ≤ K ^ 2 := le_of_mul_le_mul_right (by simpa only [one_mul] using hnM) hnR
  exact ⟨by nlinarith, h2, hsquare⟩

/-- The scalar root and linear Bernstein terms are controlled uniformly in t>=1. -/
lemma normalized_rate_to_max_eight {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    {K t v : ℝ} (hK : 0 ≤ K) (ht : 1 ≤ t)
    (hv : v ≤ (m : ℝ) * K ^ 2 * (n : ℝ)) :
    let L := Real.log (n : ℝ)
    let s := L + t ^ 2 * L
    let x := K * t * Real.sqrt ((n : ℝ) * L / (m : ℝ))
    (m : ℝ)⁻¹ * (Real.sqrt (2 * v * s) +
      (2 / 3 : ℝ) * (2 * K ^ 2 * (n : ℝ)) * s) ≤ max (8 * x) ((8 * x) ^ 2) := by
  let L := Real.log (n : ℝ)
  let s := L + t ^ 2 * L
  let x := K * t * Real.sqrt ((n : ℝ) * L / (m : ℝ))
  let a := K ^ 2 * (n : ℝ) * s / (m : ℝ)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnR : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hL : 0 < L := Real.log_pos hnR
  have hbase : 0 ≤ (n : ℝ) * L / (m : ℝ) := by positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx2 : x ^ 2 = K ^ 2 * t ^ 2 * ((n : ℝ) * L / (m : ℝ)) := by
    dsimp [x]
    rw [mul_pow, mul_pow, Real.sq_sqrt hbase]
  have hsle : s ≤ 2 * t ^ 2 * L := by
    have htt : 1 ≤ t ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right htt hL.le
    dsimp [s]
    nlinarith
  have hale : a ≤ 2 * x ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hsle (by positivity : 0 ≤ K ^ 2 * (n : ℝ) / (m : ℝ))
    dsimp [a]
    rw [hx2]
    convert hh using 1 <;> ring
  have hroot : Real.sqrt a ≤ 2 * x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg x]⟩
  have hraw := CovarianceMixedTail.normalized_mixed_rate_le_two (K := K)
    (t := (n : ℝ)) (R := 1) (d := (n : ℝ)) (s := s) (v := v)
    hmR (by norm_num) (Nat.cast_nonneg n) hs (by ring) (by nlinarith [hv])
  change (m : ℝ)⁻¹ * (Real.sqrt (2 * v * s) +
    (2 / 3 : ℝ) * (2 * K ^ 2 * (n : ℝ)) * s) ≤ max (8 * x) ((8 * x) ^ 2)
  have hsmall : 2 * (Real.sqrt a + a) ≤ 4 * x + 4 * x ^ 2 := by nlinarith
  have hmax : 4 * x + 4 * x ^ 2 ≤ max (8 * x) ((8 * x) ^ 2) := by
    by_cases hx1 : x ≤ 1
    · apply (show 4 * x + 4 * x ^ 2 ≤ 8 * x by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]).trans
      exact le_max_left _ _
    · have hx1' : 1 ≤ x := (lt_of_not_ge hx1).le
      have hxx := mul_le_mul_of_nonneg_right hx1' hx
      apply (show 4 * x + 4 * x ^ 2 ≤ (8 * x) ^ 2 by nlinarith [sq_nonneg x]).trans
      exact le_max_right _ _
  simp only [mul_one] at hraw
  exact hraw.trans (hsmall.trans hmax)

/-- Full independent-row normalized Gram bound. No iid, vector mean-zero,
MGF, tail, moment-integrability or variance-bound oracle is an input. -/
theorem independent_bounded_isotropic_gram_band {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xi : Fin m → Ω → Vec n) (hXi : ∀ i, Measurable (Xi i))
    (hind : iIndepFun Xi μ) {K : ℝ}
    (hmean : ∀ i, meanOuter μ (Xi i) = 1)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Xi i ω‖ ≤ K * Real.sqrt (n : ℝ))
    (t : ℝ) (ht : 1 ≤ t) :
    let δ := 8 * K * t * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / (m : ℝ))
    1 - 2 * Real.exp (-(t ^ 2 * Real.log (n : ℝ))) ≤ μ.real {ω |
      realMatrixOperatorNorm ((m : ℝ)⁻¹ •
        ((rowMatrix (fun i => Xi i ω)).transpose * rowMatrix (fun i => Xi i ω)) - 1) ≤
          max δ (δ ^ 2)} := by
  let M := K ^ 2 * (n : ℝ)
  let Z : Fin m → Ω → Mat n := fun i ω => outer (Xi i ω) - 1
  let v := realMatrixOperatorNorm (∑ i : Fin m, ∫ ω, (Z i ω) ^ 2 ∂μ)
  have hn0 : 0 < n := by omega
  have hdata (i : Fin m) := bound_parameter_and_square_data hn0 μ (Xi i) (hXi i) (hmean i) (hb i)
  have hK : 1 ≤ K := (hdata ⟨0, hm⟩).1
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hM : 1 ≤ M := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hKsq : 1 ≤ K ^ 2 := by nlinarith
    dsimp [M]
    nlinarith
  have hnormI : realMatrixOperatorNorm (1 : Mat n) = 1 := realMatrixOperatorNorm_one n hn0
  have hc (i : Fin m) := centered_sample_data μ (Xi i) (hXi i) (hdata i).2.2
    (1 : Mat n) (hmean i)
  have hmZ : ∀ i, Measurable (Z i) := fun i => (hc i).1
  have hsymZ : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, Z i ω a b = Z i ω b a := by
    intro i
    exact Filter.Eventually.of_forall (hc i).2.2.2.1
  have hmeanZ : ∀ i, (∫ ω, Z i ω ∂μ) = 0 := fun i => (hc i).2.2.2.2.1
  have hbZ : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (Z i ω) ≤ 2 * M := by
    intro i
    filter_upwards [(hc i).2.2.2.2.2.1] with ω hω
    rw [hnormI] at hω
    nlinarith
  have hindZ : iIndepFun Z μ := by
    have hmap : Measurable (fun x : Vec n => outer x - (1 : Mat n)) := by
      unfold outer
      fun_prop
    simpa only [Z, Function.comp_def] using hind.comp (fun _ => fun x : Vec n => outer x - 1)
      (fun _ => hmap)
  have hv : v ≤ (m : ℝ) * K ^ 2 * (n : ℝ) := by
    calc
      v ≤ ∑ i : Fin m, realMatrixOperatorNorm (∫ ω, (Z i ω) ^ 2 ∂μ) := realMatrixOperatorNorm_sum_le _
      _ ≤ ∑ _ : Fin m, M := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [M, hnormI, mul_one, pow_two] using (hc i).2.2.2.2.2.2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [M]; ring
  have htail := MixedTail.real_symmetric_sum_mixed_tail hn μ Z hmZ hsymZ hmeanZ
    (by positivity : 0 ≤ 2 * M) hbZ hindZ (t ^ 2 * Real.log (n : ℝ)) (by positivity)
  have hscalar := normalized_rate_to_max_eight hm hn hK0 ht hv
  apply htail.trans
  apply measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hω
  have hmatrix : (m : ℝ)⁻¹ •
      ((rowMatrix (fun i => Xi i ω)).transpose * rowMatrix (fun i => Xi i ω)) - 1 =
      (m : ℝ)⁻¹ • (∑ i : Fin m, Z i ω) := by
    rw [gram_eq_sum_outer]
    exact sample_error_eq_scaled_centered_sum hm _ (1 : Mat n)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hmatrix, real_operatorNorm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  have hmono := mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr (Nat.cast_nonneg m))
  exact hmono.trans (by simpa only [M, mul_assoc] using hscalar)


end NumStability.HDP.Matrix.BoundedIsotropicRows
end
