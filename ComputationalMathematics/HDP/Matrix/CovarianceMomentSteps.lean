import ComputationalMathematics.HDP.Matrix.CovarianceEstimation
import ComputationalMathematics.HDP.Matrix.CenteredRankOneVariance
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic

/-!
# Rank-one moment order and exact sample variance scaling

Actual vector bounds give raw-square and centered-square matrix comparisons.
Equality of full vector laws transports moments to another probability space
and gives exact finite-cardinality scaling of the matrix variance proxy.
All helpers preserve zero dimension, empty finite families and singular means.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.CovarianceMomentSteps
open NumStability
open RankOneSamples RankOneMoments RealSpectral CenteredRankOneVariance

/-- The Borel measurable structure on real square matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

/-- Actual rank-one square order; no invertibility or centering of the vector. -/
lemma outer_square_order {n : ℕ} (x : Vec n) {M : ℝ} (hb : ‖x‖ ^ 2 ≤ M) :
    RawLE (‖x‖ ^ 2 • outer x) (M • outer x) ∧
    RawLE (outer x * outer x) (M • outer x) := by
  have h : RawLE (‖x‖ ^ 2 • outer x) (M • outer x) := by
    change RawPSD (M • outer x - ‖x‖ ^ 2 • outer x)
    rw [← sub_smul]
    exact rawPSD_smul (rawPSD_outer x) (sub_nonneg.mpr hb)
  refine ⟨h, ?_⟩
  rw [← pow_two, square_outer]
  exact h

/-- The uncentered second square is below M times the genuine mean outer.
Integrability is derived from the actual almost-everywhere vector bound. -/
theorem outer_square_integral_order_of_bound {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Vec n) (hm : Measurable X) {M : ℝ}
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ^ 2 ≤ M) :
    Integrable (fun ω => outer (X ω)) P ∧
    Integrable (fun ω => outer (X ω) * outer (X ω)) P ∧
    RawLE (∫ ω, outer (X ω) * outer (X ω) ∂P) (M • meanOuter P X) := by
  obtain ⟨_, hAi, hA2i, _, _, _, _, _, _, _⟩ :=
    centered_outer_variance_of_bound P X hm hb
  refine ⟨hAi, hA2i, ?_⟩
  have hp : ∀ᵐ ω ∂P, RawPSD
      (M • outer (X ω) - outer (X ω) * outer (X ω)) := by
    filter_upwards [hb] with ω hω
    exact (outer_square_order (X ω) hω).2
  have h := rawPSD_integral ((hAi.smul M).sub hA2i) hp
  simp only [Pi.sub_apply, Pi.smul_apply] at h
  have hsub := integral_sub (hAi.smul M) hA2i
  simp only [Pi.smul_apply] at hsub
  rw [hsub, integral_smul] at h
  exact h

/-- Exact centering and both forms of the order preceding the variance proxy. -/
theorem centered_square_identity_and_order_of_bound {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Vec n) (hm : Measurable X) {M : ℝ}
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ^ 2 ≤ M) :
    Integrable (fun ω => (outer (X ω) - meanOuter P X) *
      (outer (X ω) - meanOuter P X)) P ∧
    varianceOuter P X = (∫ ω, outer (X ω) * outer (X ω) ∂P) -
      meanOuter P X * meanOuter P X ∧
    RawLE ((∫ ω, outer (X ω) * outer (X ω) ∂P) - meanOuter P X * meanOuter P X)
      (∫ ω, outer (X ω) * outer (X ω) ∂P) ∧
    RawLE (varianceOuter P X) (∫ ω, outer (X ω) * outer (X ω) ∂P) := by
  obtain ⟨_, _, _, hZi, _, hS, hid, _, _, _⟩ :=
    centered_outer_variance_of_bound P X hm hb
  have hord : RawLE
      ((∫ ω, outer (X ω) * outer (X ω) ∂P) - meanOuter P X * meanOuter P X)
      (∫ ω, outer (X ω) * outer (X ω) ∂P) := by
    change RawPSD _
    have he : (∫ ω, outer (X ω) * outer (X ω) ∂P) -
        ((∫ ω, outer (X ω) * outer (X ω) ∂P) - meanOuter P X * meanOuter P X) =
        meanOuter P X * meanOuter P X := by abel
    rw [he]
    exact rawPSD_square hS.1
  exact ⟨hZi, hid, hord, by rw [hid]; exact hord⟩

/-- Equality of full vector laws transports the actual centered-square moment.
The population integrability hypothesis is an ordinary moment, not a variance bound.
No independence, positivity of card κ, or probability assumption on Q is needed. -/
theorem centered_square_moment_of_identDistrib {n : ℕ} {κ Ω Ωs : Type*}
    [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) (Q : Measure Ωs) (X : Ω → Vec n) (Xi : κ → Ωs → Vec n)
    (hid : ∀ i, IdentDistrib (Xi i) X Q P)
    (hZi : Integrable (fun ω => (outer (X ω) - meanOuter P X) *
      (outer (X ω) - meanOuter P X)) P) :
    (∀ i, Integrable (fun ω => (outer (Xi i ω) - meanOuter P X) *
      (outer (Xi i ω) - meanOuter P X)) Q) ∧
    (∀ i, (∫ ω, (outer (Xi i ω) - meanOuter P X) *
      (outer (Xi i ω) - meanOuter P X) ∂Q) = varianceOuter P X) ∧
    realMatrixOperatorNorm (∑ i : κ, ∫ ω,
      (outer (Xi i ω) - meanOuter P X) * (outer (Xi i ω) - meanOuter P X) ∂Q) =
      (Fintype.card κ : ℝ) * realMatrixOperatorNorm (varianceOuter P X) := by
  classical
  have hF : Measurable (fun x : Vec n =>
      (outer x - meanOuter P X) * (outer x - meanOuter P X)) := by
    unfold outer
    fun_prop
  have hlaw (i : κ) : IdentDistrib
      (fun ω => (outer (Xi i ω) - meanOuter P X) * (outer (Xi i ω) - meanOuter P X))
      (fun ω => (outer (X ω) - meanOuter P X) * (outer (X ω) - meanOuter P X)) Q P :=
    (hid i).comp hF
  have hint (i : κ) : Integrable (fun ω => (outer (Xi i ω) - meanOuter P X) *
      (outer (Xi i ω) - meanOuter P X)) Q := (hlaw i).symm.integrable_snd hZi
  have heq (i : κ) : (∫ ω, (outer (Xi i ω) - meanOuter P X) *
      (outer (Xi i ω) - meanOuter P X) ∂Q) = varianceOuter P X :=
    (hlaw i).integral_eq
  refine ⟨hint, heq, ?_⟩
  have hsum : (∑ i : κ, ∫ ω, (outer (Xi i ω) - meanOuter P X) *
      (outer (Xi i ω) - meanOuter P X) ∂Q) =
      (Fintype.card κ : ℝ) • varianceOuter P X := by
    simp_rw [heq]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, real_operatorNorm_smul, abs_of_nonneg (Nat.cast_nonneg _)]

/-- A genuine bounded population and full vector laws imply exact and bounded
sample variance proxies without losing a dimension factor. Empty samples are allowed. -/
theorem variance_proxy_of_bound_and_identDistrib {n : ℕ} {κ Ω Ωs : Type*}
    [Fintype κ] [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ωs)
    (X : Ω → Vec n) (Xi : κ → Ωs → Vec n) (hm : Measurable X)
    (hid : ∀ i, IdentDistrib (Xi i) X Q P) {M : ℝ}
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ^ 2 ≤ M) :
    RawLE (∫ ω, outer (X ω) * outer (X ω) ∂P) (M • meanOuter P X) ∧
    realMatrixOperatorNorm (varianceOuter P X) ≤ M * realMatrixOperatorNorm (meanOuter P X) ∧
    (∀ i, Integrable (fun ω => (outer (Xi i ω) - meanOuter P X) *
      (outer (Xi i ω) - meanOuter P X)) Q) ∧
    realMatrixOperatorNorm (∑ i : κ, ∫ ω,
      (outer (Xi i ω) - meanOuter P X) * (outer (Xi i ω) - meanOuter P X) ∂Q) =
      (Fintype.card κ : ℝ) * realMatrixOperatorNorm (varianceOuter P X) ∧
    realMatrixOperatorNorm (∑ i : κ, ∫ ω,
      (outer (Xi i ω) - meanOuter P X) * (outer (Xi i ω) - meanOuter P X) ∂Q) ≤
      (Fintype.card κ : ℝ) * M * realMatrixOperatorNorm (meanOuter P X) := by
  obtain ⟨_, _, _, hZi, _, _, _, _, _, hnorm⟩ :=
    centered_outer_variance_of_bound P X hm hb
  obtain ⟨_, _, horder⟩ := outer_square_integral_order_of_bound P X hm hb
  obtain ⟨hinti, _, heq⟩ := centered_square_moment_of_identDistrib P Q X Xi hid hZi
  refine ⟨horder, hnorm, hinti, heq, ?_⟩
  rw [heq]
  calc
    (Fintype.card κ : ℝ) * realMatrixOperatorNorm (varianceOuter P X) ≤
        (Fintype.card κ : ℝ) * (M * realMatrixOperatorNorm (meanOuter P X)) :=
      mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
    _ = (Fintype.card κ : ℝ) * M * realMatrixOperatorNorm (meanOuter P X) := by ring

/-- Assembly from the original RMS population assumption and full vector laws.
No sample independence or positivity of m is needed for the moment identity alone. -/
theorem variance_proxy_of_population_bound {n m : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ωs)
    (X : Ω → Vec n) (Xi : Fin m → Ωs → Vec n) (hm : Measurable X)
    (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (hid : ∀ i, IdentDistrib (Xi i) X Q P) (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)) :
    RawLE (∫ ω, outer (X ω) * outer (X ω) ∂P)
      ((K ^ 2 * Matrix.trace (meanOuter P X)) • meanOuter P X) ∧
    realMatrixOperatorNorm (varianceOuter P X) ≤
      (K ^ 2 * Matrix.trace (meanOuter P X)) * realMatrixOperatorNorm (meanOuter P X) ∧
    (∀ i, Integrable (fun ω => (outer (Xi i ω) - meanOuter P X) *
      (outer (Xi i ω) - meanOuter P X)) Q) ∧
    realMatrixOperatorNorm (∑ i : Fin m, ∫ ω,
      (outer (Xi i ω) - meanOuter P X) * (outer (Xi i ω) - meanOuter P X) ∂Q) =
      (m : ℝ) * realMatrixOperatorNorm (varianceOuter P X) ∧
    realMatrixOperatorNorm (∑ i : Fin m, ∫ ω,
      (outer (Xi i ω) - meanOuter P X) * (outer (Xi i ω) - meanOuter P X) ∂Q) ≤
      K ^ 2 * (m : ℝ) * Matrix.trace (meanOuter P X) * realMatrixOperatorNorm (meanOuter P X) := by
  have hbsq := CovarianceEstimation.population_bound_to_trace_square P X hm h2 K hK hb
  obtain ⟨hord, hn, hi, heq, hle⟩ :=
    variance_proxy_of_bound_and_identDistrib P Q X Xi hm hid hbsq
  refine ⟨hord, hn, hi, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using heq
  · simpa only [Fintype.card_fin, mul_assoc, mul_left_comm, mul_comm] using hle

end NumStability.HDP.Matrix.CovarianceMomentSteps
