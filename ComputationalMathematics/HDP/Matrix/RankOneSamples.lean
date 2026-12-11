import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic

/-!
# Rank-one vector samples and their second-moment errors

Vectors on one coordinate axis turn uncentered sample second-moment errors
into absolute scalar-mean errors. All matrix norms are the induced Euclidean
operator norm; population expectations are entrywise with explicit integrability.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace NumStability.HDP.Matrix.RankOneSamples

/-- Real `n`-dimensional Euclidean space. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The rank-one outer product `x xᵀ` of a vector with itself. -/
def outer {n : ℕ} (x : Vec n) : Mat n := Matrix.vecMulVec x x

/-- The `i`-th standard basis vector. -/
def axis {n : ℕ} (i : Fin n) : Vec n := EuclideanSpace.single i 1

/-- The matrix `a • outer (axis i)`, with `a` in the `(i, i)` entry and zeros elsewhere. -/
def axisMatrix {n : ℕ} (i : Fin n) (a : ℝ) : Mat n := a • outer (axis i)

/-- The vector `√a • axis i` on the `i`-th coordinate axis. -/
def axisVector {n : ℕ} (i : Fin n) (a : ℝ) : Vec n := Real.sqrt a • axis i

lemma clm_outer {n : ℕ} (x : Vec n) :
    NumStability.realMatrixContinuousLinearMap (outer x) =
      InnerProductSpace.rankOne ℝ x x := by
  have h := InnerProductSpace.symm_toEuclideanLin_rankOne x x
  have h' := congrArg Matrix.toEuclideanLin h
  have hl : Matrix.toEuclideanLin (outer x) =
      (InnerProductSpace.rankOne ℝ x x).toLinearMap := by
    simpa [outer] using h'.symm
  apply ContinuousLinearMap.ext
  intro z
  exact LinearMap.congr_fun hl z

lemma clm_axisMatrix {n : ℕ} (i : Fin n) (a : ℝ) :
    NumStability.realMatrixContinuousLinearMap (axisMatrix i a) =
      a • NumStability.realMatrixContinuousLinearMap (outer (axis i)) := by
  have hl : Matrix.toEuclideanLin (a • outer (axis i)) =
      a • Matrix.toEuclideanLin (outer (axis i)) :=
    Matrix.toEuclideanLin.map_smul a (outer (axis i))
  apply ContinuousLinearMap.ext
  intro z
  exact LinearMap.congr_fun hl z

lemma norm_axisMatrix {n : ℕ} (i : Fin n) (a : ℝ) :
    ‖NumStability.realMatrixContinuousLinearMap (axisMatrix i a)‖ = |a| := by
  rw [clm_axisMatrix, clm_outer, norm_smul, InnerProductSpace.norm_rankOne]
  simp [axis, Real.norm_eq_abs]

lemma outer_axisVector {n : ℕ} (i : Fin n) {a : ℝ} (ha : 0 ≤ a) :
    outer (axisVector i a) = axisMatrix i a := by
  ext r c
  change (Real.sqrt a * axis i r) * (Real.sqrt a * axis i c) =
    a * (axis i r * axis i c)
  calc
    _ = (Real.sqrt a) ^ 2 * (axis i r * axis i c) := by ring
    _ = _ := by rw [Real.sq_sqrt ha]

lemma norm_axisVector_sq {n : ℕ} (i : Fin n) {a : ℝ} (ha : 0 ≤ a) :
    ‖axisVector i a‖ ^ 2 = a := by
  simp only [axisVector, norm_smul, axis, PiLp.norm_single,
    norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg a)]
  exact Real.sq_sqrt ha

lemma axisMatrix_sub {n : ℕ} (i : Fin n) (a b : ℝ) :
    axisMatrix i a - axisMatrix i b = axisMatrix i (a - b) := by
  ext r c
  change a * outer (axis i) r c - b * outer (axis i) r c =
    (a - b) * outer (axis i) r c
  ring

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
variable {n : ℕ} (i : Fin n) (Y : Ω → ℝ)

/-- Finite-dimensional expectation is explicitly coordinatewise.  Every entry
has its own genuine integrability proof; no matrix norm instance is needed. -/
def populationSecondMoment : Mat n :=
  fun r c => ∫ ω, outer (axisVector i (Y ω)) r c ∂P

lemma integrable_outer_axisVector_entry (hY : Integrable Y P)
    (hY0 : ∀ ω, 0 ≤ Y ω) (r c : Fin n) :
    Integrable (fun ω => outer (axisVector i (Y ω)) r c) P := by
  simp_rw [outer_axisVector i (hY0 _)]
  change Integrable (fun ω => Y ω * outer (axis i) r c) P
  exact hY.mul_const _

lemma populationSecondMoment_eq (hY0 : ∀ ω, 0 ≤ Y ω) :
    populationSecondMoment P i Y = axisMatrix i (∫ ω, Y ω ∂P) := by
  ext r c
  unfold populationSecondMoment
  simp_rw [outer_axisVector i (hY0 _)]
  change (∫ ω, Y ω * outer (axis i) r c ∂P) =
    (∫ ω, Y ω ∂P) * outer (axis i) r c
  exact integral_mul_const _ _

lemma integrable_vector_secondMoment (hY : Integrable Y P) (hY0 : ∀ ω, 0 ≤ Y ω) :
    Integrable (fun ω => ‖axisVector i (Y ω)‖ ^ 2) P := by
  simpa only [norm_axisVector_sq i (hY0 _)] using hY

lemma integral_vector_secondMoment (hY0 : ∀ ω, 0 ≤ Y ω) :
    ∫ ω, ‖axisVector i (Y ω)‖ ^ 2 ∂P = ∫ ω, Y ω ∂P := by
  simp_rw [norm_axisVector_sq i (hY0 _)]
end Moments

section Samples
variable {α : Type*} [MeasurableSpace α]
variable (ν : Measure α) [IsProbabilityMeasure ν]
variable {n : ℕ} (i : Fin n) (Y : α → ℝ)

/-- The sample mean of `Y` over the `m` sample points `x k`. -/
def scalarAverage (m : ℕ) (x : Fin m → α) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k, Y (x k)

/-- The sample second-moment matrix: the average of the outer products of the axis vectors
`axisVector i (Y (x k))` over the `m` sample points. -/
def sampleSecondMoment (m : ℕ) (x : Fin m → α) : Mat n :=
  (m : ℝ)⁻¹ • ∑ k, outer (axisVector i (Y (x k)))

omit [MeasurableSpace α] in
lemma sampleSecondMoment_eq (hY0 : ∀ z, 0 ≤ Y z) (m : ℕ) (x : Fin m → α) :
    sampleSecondMoment i Y m x = axisMatrix i (scalarAverage Y m x) := by
  simp_rw [sampleSecondMoment, outer_axisVector i (hY0 _)]
  simp only [axisMatrix, ← Finset.sum_smul, smul_smul, scalarAverage]

omit [IsProbabilityMeasure ν] in
lemma sample_error_eq (_hY : Integrable Y ν) (hY0 : ∀ z, 0 ≤ Y z)
    (m : ℕ) (x : Fin m → α) :
    ‖NumStability.realMatrixContinuousLinearMap
      (sampleSecondMoment i Y m x - populationSecondMoment ν i Y)‖ =
      |scalarAverage Y m x - ∫ z, Y z ∂ν| := by
  rw [sampleSecondMoment_eq i Y hY0,
    populationSecondMoment_eq ν i Y hY0, axisMatrix_sub, norm_axisMatrix]

omit [IsProbabilityMeasure ν] in
lemma expected_matrix_error_eq (hY : Integrable Y ν) (hY0 : ∀ z, 0 ≤ Y z) (m : ℕ) :
    ∫ x : Fin m → α, ‖NumStability.realMatrixContinuousLinearMap
      (sampleSecondMoment i Y m x - populationSecondMoment ν i Y)‖
      ∂Measure.pi (fun _ => ν) =
    ∫ x : Fin m → α, |scalarAverage Y m x - ∫ z, Y z ∂ν|
      ∂Measure.pi (fun _ => ν) := by
  apply integral_congr_ae
  filter_upwards [] with x
  exact sample_error_eq ν i Y hY hY0 m x

lemma integrable_matrix_error (hY : Integrable Y ν) (hY0 : ∀ z, 0 ≤ Y z) (m : ℕ) :
    Integrable (fun x : Fin m → α => ‖NumStability.realMatrixContinuousLinearMap
      (sampleSecondMoment i Y m x - populationSecondMoment ν i Y)‖)
      (Measure.pi (fun _ => ν)) := by
  have hAvg : Integrable (scalarAverage Y m) (Measure.pi (fun _ : Fin m => ν)) :=
    (integrable_finsetSum _ (fun k _ =>
      integrable_comp_eval (μ := fun _ : Fin m => ν) hY)).const_mul _
  have hErr := (hAvg.sub (integrable_const (∫ z, Y z ∂ν))).abs
  simpa only [sample_error_eq ν i Y hY hY0] using! hErr

lemma iid_axisVectors (hY : Measurable Y) (m : ℕ) :
    iIndepFun (fun k : Fin m => fun x : Fin m → α => axisVector i (Y (x k)))
      (Measure.pi (fun _ => ν)) := by
  exact iIndepFun_pi (fun _ => (by unfold axisVector; fun_prop : Measurable (fun z => axisVector i (Y z))).aemeasurable)
end Samples

end NumStability.HDP.Matrix.RankOneSamples
