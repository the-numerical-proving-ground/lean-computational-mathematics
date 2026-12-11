import ComputationalMathematics.HDP.Matrix.RankOneMoments
import ComputationalMathematics.Analysis.MatrixBernstein.RealBernstein
import ComputationalMathematics.HDP.Matrix.RealSpectral.LogOrder
import ComputationalMathematics.HDP.Vector.Covariance
import Mathlib.Tactic

/-!
# Centered covariance of bounded rank-one matrices

A measurable vector with squared norm at most M has positive population second
moment and centered outer-product variance bounded in PSD order by M times that
population matrix. The operator-norm bound has no dimension loss. Integrability,
the exact noncommutative centering identity and the zero-population case are
proved through genuine C-star integration and reflected to real matrices.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.CenteredRankOneVariance
open NumStability
open NumStability.HDP.Matrix.RankOneSamples
open NumStability.HDP.Matrix.RankOneMoments
open NumStability.HDP.Matrix.RealSpectral
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.CGF
open NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization

/-- Complex `n × n` matrices with their C⋆-algebra structure. -/
abbrev CMat (n : ℕ) := CStarMatrix (Fin n) (Fin n) ℂ
/-- The Borel measurable structure on real square matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩
/-- The Borel measurable structure on complex C⋆-matrices. -/
local instance cstarMeasurableSpace {n : ℕ} : MeasurableSpace (CMat n) := borel _
local instance cstarBorelSpace {n : ℕ} : BorelSpace (CMat n) := ⟨rfl⟩

lemma complex_injective {n : ℕ} :
    Function.Injective (finiteComplexCStarMatrix : Mat n → CMat n) := by
  intro A B h
  ext i j
  exact congrArg (fun T : CMat n => (T i j).re) h

lemma complex_mul {n : ℕ} (A B : Mat n) :
    finiteComplexCStarMatrix (A * B) = finiteComplexCStarMatrix A * finiteComplexCStarMatrix B :=
  finiteComplexCStarMatrix_mul A B

lemma complex_sub {n : ℕ} (A B : Mat n) :
    finiteComplexCStarMatrix (A - B) = finiteComplexCStarMatrix A - finiteComplexCStarMatrix B :=
  finiteComplexCStarMatrix_sub A B

lemma complex_smul {n : ℕ} (r : ℝ) (A : Mat n) :
    finiteComplexCStarMatrix (r • A) = r • finiteComplexCStarMatrix A := by
  change (LogOrder.complexHom n) (r • A) = r • (LogOrder.complexHom n) A
  exact map_smul _ r A

lemma rawPSD_add {n : ℕ} {A B : Mat n} (hA : RawPSD A) (hB : RawPSD B) :
    RawPSD (A + B) :=
  (rawPSD_iff_posSemidef _).2
    (((rawPSD_iff_posSemidef _).1 hA).add ((rawPSD_iff_posSemidef _).1 hB))

lemma rawPSD_smul {n : ℕ} {A : Mat n} (hA : RawPSD A) {r : ℝ} (hr : 0 ≤ r) :
    RawPSD (r • A) :=
  (rawPSD_iff_posSemidef _).2 (((rawPSD_iff_posSemidef _).1 hA).smul hr)

lemma rawPSD_square {n : ℕ} {A : Mat n} (hA : RawSymmetric A) : RawPSD (A * A) := by
  apply LogOrder.rawPSD_of_complex_nonneg
  rw [complex_mul]
  have hs := finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric A hA
  simpa only [hs.star_eq] using star_mul_self_nonneg (finiteComplexCStarMatrix A)

lemma rawPSD_integral {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Mat n} (hF : Integrable F μ) (hp : ∀ᵐ ω ∂μ, RawPSD (F ω)) :
    RawPSD (∫ ω, F ω ∂μ) := by
  have hc : (fun _ : Ω => (0 : CMat n)) ≤ᵐ[μ]
      (fun ω => finiteComplexCStarMatrix (F ω)) := by
    filter_upwards [hp] with ω hω
    exact LogOrder.complex_nonneg_of_rawPSD hω
  have h := cstar_integral_mono_ae (integrable_zero Ω (CMat n) μ)
    (integrable_complexification hF) hc
  simp only [Pi.zero_apply] at h
  rw [integral_zero, integral_complexification hF] at h
  exact LogOrder.rawPSD_of_complex_nonneg h

lemma real_operatorNorm_mono {n : ℕ} {A B : Mat n}
    (hA : RawPSD A) (hAB : RawLE A B) :
    realMatrixOperatorNorm A ≤ realMatrixOperatorNorm B := by
  have hp := LogOrder.complex_nonneg_of_rawPSD hAB
  change 0 ≤ finiteComplexCStarMatrix (B - A) at hp
  rw [complex_sub] at hp
  have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (sub_nonneg.mp hp) (LogOrder.complex_nonneg_of_rawPSD hA)
  simpa only [norm_complexification_eq_real_operatorNorm] using h

lemma real_operatorNorm_smul {n : ℕ} (r : ℝ) (A : Mat n) :
    realMatrixOperatorNorm (r • A) = |r| * realMatrixOperatorNorm A := by
  rw [← norm_complexification_eq_real_operatorNorm, complex_smul, norm_smul,
    Real.norm_eq_abs, norm_complexification_eq_real_operatorNorm]

/-- Constant multiplication is integrated in the genuine C-star normed ring. -/
lemma cstar_centered_square_identity {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → CMat n)
    (hF : Integrable F μ) (hF2 : Integrable (fun ω => F ω * F ω) μ) :
    Integrable (fun ω => (F ω - ∫ ω, F ω ∂μ) * (F ω - ∫ ω, F ω ∂μ)) μ ∧
      (∫ ω, (F ω - ∫ ω, F ω ∂μ) * (F ω - ∫ ω, F ω ∂μ) ∂μ) =
        (∫ ω, F ω * F ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ ω, F ω ∂μ) := by
  let S : CMat n := ∫ ω, F ω ∂μ
  change Integrable (fun ω => (F ω - S) * (F ω - S)) μ ∧
    (∫ ω, (F ω - S) * (F ω - S) ∂μ) = (∫ ω, F ω * F ω ∂μ) - S * S
  have hR : Integrable (fun ω => F ω * S) μ := hF.mul_const S
  have hL : Integrable (fun ω => S * F ω) μ := hF.const_mul S
  have hC : Integrable (fun _ : Ω => S * S) μ := integrable_const _
  have he : (fun ω => (F ω - S) * (F ω - S)) =
      (fun ω => F ω * F ω - F ω * S - S * F ω + S * S) := by
    funext ω
    noncomm_ring
  rw [he]
  refine ⟨((hF2.sub hR).sub hL).add hC, ?_⟩
  have hAdd := integral_add ((hF2.sub hR).sub hL) hC
  have hSub1 := integral_sub (hF2.sub hR) hL
  have hSub2 := integral_sub hF2 hR
  simp only [Pi.sub_apply] at hAdd hSub1 hSub2
  rw [hAdd, hSub1, hSub2,
    integral_mul_const_of_integrable hF, integral_const_mul_of_integrable hF]
  have hc : (∫ _ : Ω, S * S ∂μ) = S * S := by simp
  rw [hc]
  change (∫ ω, F ω * F ω ∂μ) - S * S - S * S + S * S =
    (∫ ω, F ω * F ω ∂μ) - S * S
  abel

/-- Exact real matrix identity, with actual integrability of the centered square. -/
lemma real_centered_square_identity {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Mat n)
    (hA : Integrable A μ) (hA2 : Integrable (fun ω => A ω * A ω) μ) :
    Integrable (fun ω => (A ω - ∫ ω, A ω ∂μ) * (A ω - ∫ ω, A ω ∂μ)) μ ∧
      (∫ ω, (A ω - ∫ ω, A ω ∂μ) * (A ω - ∫ ω, A ω ∂μ) ∂μ) =
        (∫ ω, A ω * A ω ∂μ) - (∫ ω, A ω ∂μ) * (∫ ω, A ω ∂μ) := by
  let F : Ω → CMat n := fun ω => finiteComplexCStarMatrix (A ω)
  have hF : Integrable F μ := integrable_complexification hA
  have hF2 : Integrable (fun ω => F ω * F ω) μ := by
    simpa only [F, ← complex_mul] using integrable_complexification hA2
  have hmean : (∫ ω, F ω ∂μ) = finiteComplexCStarMatrix (∫ ω, A ω ∂μ) :=
    integral_complexification hA
  have hc := cstar_centered_square_identity μ F hF hF2
  rw [hmean] at hc
  obtain ⟨hZC, he⟩ := hc
  have hZR : Integrable (fun ω => (A ω - ∫ ω, A ω ∂μ) * (A ω - ∫ ω, A ω ∂μ)) μ := by
    have h := realPartCLM.integrable_comp hZC
    simpa only [F, ← complex_sub, ← complex_mul,
      realPart_complexification] using h
  refine ⟨hZR, ?_⟩
  apply complex_injective
  rw [← integral_complexification hZR, complex_sub,
    complex_mul, ← integral_complexification hA2]
  simpa only [F, complex_sub, complex_mul] using he

/-- The actual uncentered population second moment, with Bochner integration. -/
def meanOuter {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Vec n) : Mat n :=
  ∫ ω, outer (X ω) ∂μ

/-- The matrix variance of the outer products `outer (X ω)`: the expectation of the square of
their deviation from `meanOuter μ X`. -/
def varianceOuter {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Vec n) : Mat n :=
  ∫ ω, (outer (X ω) - meanOuter μ X) * (outer (X ω) - meanOuter μ X) ∂μ

/-- The matrix integral is exactly the existing entrywise secondMomentMatrix. -/
lemma meanOuter_eq_secondMomentMatrix {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Vec n) (hA : Integrable (fun ω => outer (X ω)) μ) :
    meanOuter μ X = NumStability.HDP.Vector.Covariance.secondMomentMatrix μ (fun i ω => X ω i) := by
  ext i j
  simpa only [meanOuter, NumStability.HDP.Vector.Covariance.secondMomentMatrix,
    outer, Matrix.vecMulVec_apply] using integral_real_matrix_apply hA i j

/-- Exact dimension-free single-sample covariance variance bound.
Finite L2 is derived, and all ordinary expectations are genuinely integrable. -/
theorem centered_outer_variance_of_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Vec n) (hm : Measurable X)
    {M : ℝ} (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ^ 2 ≤ M) :
    0 ≤ M ∧
    Integrable (fun ω => outer (X ω)) μ ∧
    Integrable (fun ω => outer (X ω) * outer (X ω)) μ ∧
    Integrable (fun ω => (outer (X ω) - meanOuter μ X) * (outer (X ω) - meanOuter μ X)) μ ∧
    Integrable (fun ω => ‖X ω‖ ^ 2) μ ∧
    RawPSD (meanOuter μ X) ∧
    varianceOuter μ X = (∫ ω, outer (X ω) * outer (X ω) ∂μ) - meanOuter μ X * meanOuter μ X ∧
    RawPSD (varianceOuter μ X) ∧
    RawLE (varianceOuter μ X) (M • meanOuter μ X) ∧
    realMatrixOperatorNorm (varianceOuter μ X) ≤ M * realMatrixOperatorNorm (meanOuter μ X) := by
  let A : Ω → Mat n := fun ω => outer (X ω)
  let S : Mat n := meanOuter μ X
  let V : Mat n := varianceOuter μ X
  have hM : 0 ≤ M := by
    obtain ⟨ω, hω⟩ := hb.exists
    exact (sq_nonneg ‖X ω‖).trans hω
  have hmA : Measurable A := by
    dsimp [A, outer]
    fun_prop
  have hbA : ∀ᵐ ω ∂μ, realMatrixOperatorNorm (A ω) ≤ M := by
    simpa only [A, norm_outer] using hb
  have hi := bounded_real_integrable μ hmA hM hbA
  have hL2 : Integrable (fun ω => ‖X ω‖ ^ 2) μ := by
    have h := (integrable_complexification hi.1).norm
    simpa only [norm_complexification_eq_real_operatorNorm, A, norm_outer] using h
  have hS : RawPSD S := by
    apply rawPSD_integral hi.1
    exact Filter.Eventually.of_forall fun ω => rawPSD_outer (X ω)
  obtain ⟨hZ, hidentity⟩ := real_centered_square_identity μ A hi.1 hi.2
  have hV : RawPSD V := by
    apply rawPSD_integral hZ
    exact Filter.Eventually.of_forall fun ω => rawPSD_square (by
      intro i j
      change outer (X ω) i j - S i j = outer (X ω) j i - S j i
      rw [(rawPSD_outer (X ω)).1 i j, hS.1 i j])
  have hS2 : RawPSD (S * S) := rawPSD_square hS.1
  have hD : RawPSD (M • S - ∫ ω, A ω * A ω ∂μ) := by
    have hp : ∀ᵐ ω ∂μ, RawPSD (M • A ω - A ω * A ω) := by
      filter_upwards [hb] with ω hω
      have he : M • A ω - A ω * A ω = (M - ‖X ω‖ ^ 2) • A ω := by
        rw [show A ω * A ω = ‖X ω‖ ^ 2 • A ω by
          simpa only [A, pow_two] using square_outer (X ω), sub_smul]
      rw [he]
      exact rawPSD_smul (rawPSD_outer (X ω)) (sub_nonneg.mpr hω)
    have h := rawPSD_integral ((hi.1.smul M).sub hi.2) hp
    simp only [Pi.sub_apply, Pi.smul_apply] at h
    have hsub := integral_sub (hi.1.smul M) hi.2
    simp only [Pi.smul_apply] at hsub
    rw [hsub, integral_smul] at h
    exact h
  have horder : RawLE V (M • S) := by
    have h := rawPSD_add hD hS2
    change RawPSD (M • S - V)
    have he : M • S - V = (M • S - ∫ ω, A ω * A ω ∂μ) + S * S := by
      change V = (∫ ω, A ω * A ω ∂μ) - S * S at hidentity
      rw [hidentity]
      abel
    rw [he]
    exact h
  have hnorm : realMatrixOperatorNorm V ≤ M * realMatrixOperatorNorm S := by
    have h := real_operatorNorm_mono hV horder
    rw [real_operatorNorm_smul, abs_of_nonneg hM] at h
    exact h
  exact ⟨hM, hi.1, hi.2, hZ, hL2, hS, hidentity, hV, horder, hnorm⟩

/-- Source variance factor M=K^2 tr Sigma. No K-sign/invertibility/centering
premise is needed for this single-sample implication. -/
theorem centered_outer_variance_norm_le_Ksq_trace {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Vec n) (hm : Measurable X)
    (K : ℝ) (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ^ 2 ≤ K ^ 2 * Matrix.trace (meanOuter μ X)) :
    realMatrixOperatorNorm (varianceOuter μ X) ≤
      (K ^ 2 * Matrix.trace (meanOuter μ X)) * realMatrixOperatorNorm (meanOuter μ X) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := centered_outer_variance_of_bound μ X hm hb
  exact h

/-- The degenerate zero-population endpoint gives a zero variance matrix. -/
theorem varianceOuter_eq_zero_of_population_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Vec n) (hm : Measurable X)
    {M : ℝ} (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ^ 2 ≤ M) (hS : meanOuter μ X = 0) :
    varianceOuter μ X = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := centered_outer_variance_of_bound μ X hm hb
  have hz : ‖finiteComplexCStarMatrix (varianceOuter μ X)‖ = 0 := by
    apply le_antisymm
    · simpa only [hS, ← norm_complexification_eq_real_operatorNorm,
        complexification_matrix_zero, norm_zero, mul_zero] using h
    · exact norm_nonneg _
  apply complex_injective
  rw [complexification_matrix_zero]
  exact norm_eq_zero.mp hz

end NumStability.HDP.Matrix.CenteredRankOneVariance
