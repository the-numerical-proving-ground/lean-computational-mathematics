import ComputationalMathematics.HDP.Graph.IndependentBernoulliAdjacency
import ComputationalMathematics.HDP.Matrix.BernsteinExpectation
import ComputationalMathematics.HDP.Matrix.CenteredRankOneVariance
import ComputationalMathematics.Analysis.OperatorNorms.RealComplexification
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-!
# Expected operator norm of loop-inclusive community noise

Independent Bernoulli adjacency with diagonal coordinates has exact centered
edge moments and a diagonal matrix variance proxy. This module derives those
quantities from the actual finite product law and applies matrix Bernstein's
expectation theorem.

For balanced positive even dimension and `0 ≤ q < p ≤ 1`, the population matrix
has within-community entries `p`, across-community entries `q`, diagonal `p`,
and row sum `d = (p + q)n / 2`. One universal constant gives
`E ‖A - E A‖op ≤ C (√(d log n) + log n)` on every realization of the complete
joint law. The proof supplies constant144 and includes degenerate variance.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.Graph.CommunityNoiseExpectation
open NumStability
open NumStability.HDP.Graph.IndependentBernoulliAdjacency
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.HDP.Matrix.CenteredRankOneVariance
open scoped Matrix.Norms.Elementwise
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance matrixBorelMeasurableSpace {n : ℕ} :
    MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) := borel _
local instance matrixBorelSpace {n : ℕ} :
    BorelSpace (Matrix (Fin n) (Fin n) ℝ) := ⟨rfl⟩

/-- The literal mean matrix, including its diagonal coordinates. -/
def meanMatrix {n : ℕ} (ρ : UpperPair n → ℝ≥0) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (ρ (upperIndex i j) : ℝ)

/-- The literal unit contribution of one upper coordinate. -/
def basisEdge {n : ℕ} (e : UpperPair n) : Matrix (Fin n) (Fin n) ℝ := edgeMatrix e true

/-- The actual centered contribution of one Bernoulli edge coordinate. -/
def centeredEdge {n : ℕ} (ρ : UpperPair n → ℝ≥0) (e : UpperPair n) (b : Bool) :
    Matrix (Fin n) (Fin n) ℝ := (cond b (1 : ℝ) 0 - (ρ e : ℝ)) • basisEdge e

/-- The scalar Bernoulli variance from the supplied actual coordinate probability. -/
def edgeVariance {n : ℕ} (ρ : UpperPair n → ℝ≥0) (e : UpperPair n) : ℝ :=
  (ρ e : ℝ) * (1 - (ρ e : ℝ))

/-- A fixed vertex has one distinct canonical edge index for each neighbor. -/
lemma upperIndex_fixed_injective {n : ℕ} (i : Fin n) :
    Function.Injective (fun j => upperIndex i j) := by
  intro j k h
  change upperIndex i j = upperIndex i k at h
  by_cases hij : i ≤ j
  · by_cases hik : i ≤ k
    · have hv := congrArg (fun e : UpperPair n => e.1.2) h
      simpa [upperIndex, hij, hik] using hv
    · have ha := congrArg (fun e : UpperPair n => e.1.1) h
      have hb := congrArg (fun e : UpperPair n => e.1.2) h
      simp only [upperIndex, hij, hik, dite_true, dite_false] at ha hb
      exact hb.trans ha
  · by_cases hik : i ≤ k
    · have ha := congrArg (fun e : UpperPair n => e.1.1) h
      have hb := congrArg (fun e : UpperPair n => e.1.2) h
      simp only [upperIndex, hij, hik, dite_true, dite_false] at ha hb
      exact ha.trans hb
    · have hv := congrArg (fun e : UpperPair n => e.1.1) h
      simpa [upperIndex, hij, hik] using hv

private lemma upperIndex_eq_iff {n : ℕ} (i j : Fin n) (e : UpperPair n) :
    upperIndex i j = e ↔
      (i = e.1.1 ∧ j = e.1.2) ∨ (i = e.1.2 ∧ j = e.1.1) := by
  rcases e with ⟨⟨a,b⟩,hab⟩
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    unfold upperIndex at hv
    split_ifs at hv with hij
    · exact Or.inl (Prod.mk.inj hv)
    · obtain ⟨hja, hib⟩ := Prod.mk.inj hv
      exact Or.inr ⟨hib, hja⟩
  · rintro (⟨hi,hj⟩ | ⟨hi,hj⟩)
    · subst i
      subst j
      exact upperIndex_of_le _ _ hab
    · subst i
      subst j
      rw [upperIndex_swap]
      exact upperIndex_of_le _ _ hab

private lemma basisEdge_as_single {n : ℕ} (e : UpperPair n) :
    basisEdge e = if e.1.1 = e.1.2 then Matrix.single e.1.1 e.1.1 1 else
      Matrix.single e.1.1 e.1.2 1 + Matrix.single e.1.2 e.1.1 1 := by
  ext i j
  by_cases hab : e.1.1 = e.1.2
  · rw [ite_eq_left hab]
    simp only [basisEdge, edgeMatrix, Bool.cond_true, upperIndex_eq_iff,
      Matrix.single_apply]
    by_cases hi : i = e.1.1 <;> by_cases hj : j = e.1.1 <;> simp_all [eq_comm]
  · rw [ite_eq_right hab]
    simp only [basisEdge, edgeMatrix, Bool.cond_true, upperIndex_eq_iff,
      Matrix.add_apply, Matrix.single_apply]
    by_cases hia : i = e.1.1 <;> by_cases hib : i = e.1.2 <;>
      by_cases hja : j = e.1.1 <;> by_cases hjb : j = e.1.2 <;> simp_all [eq_comm]

private lemma single_frobenius {n : ℕ} (a b : Fin n) :
    frobNormRect (Matrix.single a b (1 : ℝ)) = 1 := by
  simp [frobNormRect, frobNormSqRect, Matrix.single_apply, ite_and]

/-- The one/two-entry unit edge matrix has Euclidean operator norm at most two. -/
lemma basisEdge_operatorNorm_le_two {n : ℕ} (e : UpperPair n) :
    realMatrixOperatorNorm (basisEdge e) ≤ 2 := by
  apply (realMatrixOperatorNorm_le_frobNormRect (basisEdge e)).trans
  rw [basisEdge_as_single]
  split_ifs
  · rw [single_frobenius]
    norm_num
  · have h := frobNormRect_add_le
      (Matrix.single e.1.1 e.1.2 (1 : ℝ)) (Matrix.single e.1.2 e.1.1 (1 : ℝ))
    have he : (Matrix.single e.1.1 e.1.2 (1 : ℝ) + Matrix.single e.1.2 e.1.1 (1 : ℝ)) =
        (fun i j => Matrix.single e.1.1 e.1.2 (1 : ℝ) i j +
          Matrix.single e.1.2 e.1.1 (1 : ℝ) i j) := by
      ext i j
      rfl
    rw [he]
    simpa only [single_frobenius, show (1 : ℝ) + 1 = 2 by norm_num] using h

/-- Every actual centered Bernoulli edge contribution is bounded by two. -/
lemma centeredEdge_operatorNorm_le_two {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) (e : UpperPair n) (b : Bool) :
    realMatrixOperatorNorm (centeredEdge ρ e b) ≤ 2 := by
  have hr0 : (0 : ℝ) ≤ ρ e := (ρ e).coe_nonneg
  have hr1 : (ρ e : ℝ) ≤ 1 := by exact_mod_cast hρ e
  have hc : |cond b (1 : ℝ) 0 - (ρ e : ℝ)| ≤ 1 := by
    cases b <;> simp only [Bool.cond_false, Bool.cond_true] <;>
      rw [abs_le] <;> constructor <;> linarith
  rw [centeredEdge, real_operatorNorm_smul]
  calc
    _ ≤ 1 * 2 := mul_le_mul hc (basisEdge_operatorNorm_le_two e)
      (norm_nonneg (realMatrixContinuousLinearMap (basisEdge e))) (by norm_num)
    _ = 2 := by ring

private lemma edgeMatrix_eq_smul {n : ℕ} (e : UpperPair n) (b : Bool) :
    edgeMatrix e b = cond b (1 : ℝ) 0 • basisEdge e := by
  cases b <;> ext i j <;> simp [edgeMatrix, basisEdge]

private lemma meanMatrix_eq_sum {n : ℕ} (ρ : UpperPair n → ℝ≥0) :
    meanMatrix ρ = ∑ e, (ρ e : ℝ) • basisEdge e := by
  ext i j
  simp [meanMatrix, basisEdge, edgeMatrix, Matrix.sum_apply, Matrix.smul_apply]

/-- The sum of actual centered edge contributions is the adjacency minus its literal mean. -/
lemma centeredEdge_sum {n : ℕ} (ρ : UpperPair n → ℝ≥0) (x : Configuration n) :
    ∑ e, centeredEdge ρ e (x e) = adjacency x - meanMatrix ρ := by
  rw [adjacency_eq_sum, meanMatrix_eq_sum]
  simp_rw [centeredEdge, sub_smul, ← edgeMatrix_eq_smul]
  rw [Finset.sum_sub_distrib]

private lemma integral_adjacency_matrix {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) : (∫ x, adjacency x ∂law ρ hρ) = meanMatrix ρ := by
  ext i j
  rw [integral_real_matrix_apply (show Integrable (adjacency (n := n)) (law ρ hρ) from
    Integrable.of_finite)]
  exact adjacency_expectation ρ hρ i j

private lemma coefficient_mean_zero {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) (e : UpperPair n) :
    (∫ x, cond (x e) (1 : ℝ) 0 - (ρ e : ℝ) ∂law ρ hρ) = 0 := by
  rw [integral_sub (show Integrable (fun x : Configuration n => cond (x e) (1 : ℝ) 0)
    (law ρ hρ) from Integrable.of_finite) (integrable_const _), coordinate_expectation]
  simp

/-- The centered Boolean coordinate has its exact Bernoulli second moment. -/
lemma coefficient_second_moment {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) (e : UpperPair n) :
    (∫ x, (cond (x e) (1 : ℝ) 0 - (ρ e : ℝ)) ^ 2 ∂law ρ hρ) = edgeVariance ρ e := by
  have hp (x : Configuration n) : (cond (x e) (1 : ℝ) 0) ^ 2 = cond (x e) (1 : ℝ) 0 := by
    cases x e <;> norm_num
  have he : (fun x : Configuration n => (cond (x e) (1 : ℝ) 0 - (ρ e : ℝ)) ^ 2) =
      fun x => cond (x e) (1 : ℝ) 0 - 2 * (ρ e : ℝ) * cond (x e) (1 : ℝ) 0 + (ρ e : ℝ) ^ 2 := by
    funext x
    nlinarith [hp x]
  rw [he, integral_add (show Integrable (fun x : Configuration n =>
    cond (x e) (1 : ℝ) 0 - 2 * (ρ e : ℝ) * cond (x e) (1 : ℝ) 0) (law ρ hρ) from
    Integrable.of_finite) (integrable_const _)]
  rw [integral_sub (show Integrable (fun x : Configuration n => cond (x e) (1 : ℝ) 0)
    (law ρ hρ) from Integrable.of_finite) (show Integrable (fun x : Configuration n =>
      2 * (ρ e : ℝ) * cond (x e) (1 : ℝ) 0) (law ρ hρ) from Integrable.of_finite)]
  rw [integral_const_mul, coordinate_expectation]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  dsimp [edgeVariance]
  ring

private lemma integral_centeredEdge {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) (e : UpperPair n) :
    (∫ x, centeredEdge ρ e (x e) ∂law ρ hρ) = 0 := by
  change (∫ x, (cond (x e) (1 : ℝ) 0 - (ρ e : ℝ)) • basisEdge e ∂law ρ hρ) = 0
  rw [integral_smul_const, coefficient_mean_zero, zero_smul]

/-- The actual matrix square mean is the scalar Bernoulli variance times the unit edge square. -/
lemma integral_centeredEdge_square {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) (e : UpperPair n) :
    (∫ x, centeredEdge ρ e (x e) * centeredEdge ρ e (x e) ∂law ρ hρ) =
      edgeVariance ρ e • (basisEdge e * basisEdge e) := by
  have he (x : Configuration n) : centeredEdge ρ e (x e) * centeredEdge ρ e (x e) =
      (cond (x e) (1 : ℝ) 0 - (ρ e : ℝ)) ^ 2 • (basisEdge e * basisEdge e) := by
    simp [centeredEdge, smul_smul, pow_two]
  simp_rw [he]
  rw [integral_smul_const, coefficient_second_moment]

/-- The finite neighbor sum counts a loop once, rather than charging every
edge to every matrix coordinate. -/
lemma weighted_edge_square_sum {n : ℕ} (w : UpperPair n → ℝ) :
    (∑ e, w e • (basisEdge e * basisEdge e)) =
      Matrix.diagonal (fun i => ∑ j : Fin n, w (upperIndex i j)) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  by_cases hij : i = j
  · subst j
    simp [basisEdge, edgeMatrix, upperIndex_swap]
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro e _
    have hne : upperIndex i k ≠ upperIndex k j := by
      rw [upperIndex_swap i k]
      intro he
      exact hij (upperIndex_fixed_injective k he)
    by_cases h1 : upperIndex i k = e <;> by_cases h2 : upperIndex k j = e <;>
      simp_all [basisEdge, edgeMatrix]

private lemma edgeVariance_bounds {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) (e : UpperPair n) :
    0 ≤ edgeVariance ρ e ∧ edgeVariance ρ e ≤ (ρ e : ℝ) := by
  have h0 : (0 : ℝ) ≤ ρ e := (ρ e).coe_nonneg
  have h1 : (ρ e : ℝ) ≤ 1 := by exact_mod_cast hρ e
  dsimp [edgeVariance]
  constructor <;> nlinarith [sq_nonneg (ρ e : ℝ)]

section DiagonalNorm
open scoped Matrix.Norms.L2Operator
private lemma operatorNorm_diagonal {n : ℕ} (d : Fin n → ℝ) :
    realMatrixOperatorNorm (Matrix.diagonal d) = ‖d‖ := by
  change ‖(Matrix.diagonal d : Matrix (Fin n) (Fin n) ℝ)‖ = ‖d‖
  exact Matrix.l2_opNorm_diagonal d
end DiagonalNorm

/-- The full actual matrix variance is bounded by n times a common coordinate probability upper bound. -/
lemma actual_variance_le_np {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) (p : ℝ≥0) (hp : ∀ e, ρ e ≤ p) :
    realMatrixOperatorNorm (∑ e,
      ∫ x, centeredEdge ρ e (x e) * centeredEdge ρ e (x e) ∂law ρ hρ) ≤
      (n : ℝ) * (p : ℝ) := by
  simp_rw [integral_centeredEdge_square]
  rw [weighted_edge_square_sum, operatorNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (n : ℝ) * (p : ℝ))).2
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun j _ =>
    (edgeVariance_bounds ρ hρ (upperIndex i j)).1))]
  calc
    _ ≤ ∑ _j : Fin n, (p : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact (edgeVariance_bounds ρ hρ _).2.trans (by exact_mod_cast hp (upperIndex i j))
    _ = (n : ℝ) * (p : ℝ) := by simp

/-- The actual product Bernoulli model satisfies the matrix Bernstein expectation estimate. -/
lemma canonical_expected_noise_bound {n : ℕ} (hn : 0 < n)
    (ρ : UpperPair n → ℝ≥0) (hρ : ∀ e, ρ e ≤ 1)
    (p : ℝ≥0) (hp : ∀ e, ρ e ≤ p) :
    Integrable (fun x => realMatrixOperatorNorm (adjacency x - meanMatrix ρ)) (law ρ hρ) ∧
      (∫ x, realMatrixOperatorNorm (adjacency x - meanMatrix ρ) ∂law ρ hρ) ≤
        24 * (Real.sqrt ((n : ℝ) * (p : ℝ)) * Real.sqrt (1 + Real.log (n : ℝ)) +
          2 * (1 + Real.log (n : ℝ))) := by
  have hm : ∀ e : UpperPair n, Measurable (fun x : Configuration n => centeredEdge ρ e (x e)) :=
    fun _ => measurable_of_finite _
  have hsym : ∀ e : UpperPair n, ∀ᵐ x ∂law ρ hρ,
      ∀ i j, centeredEdge ρ e (x e) i j = centeredEdge ρ e (x e) j i := by
    intro e
    filter_upwards [] with x
    intro i j
    simp only [centeredEdge, Matrix.smul_apply, smul_eq_mul, basisEdge,
      edgeMatrix_symmetric e true i j]
  have hbound := NumStability.HDP.Matrix.BernsteinExpectation.expected_real_symmetric_sum_norm_le
    hn (law ρ hρ) (fun e x => centeredEdge ρ e (x e)) hm hsym
    (fun e => integral_centeredEdge ρ hρ e) (by norm_num : (0 : ℝ) ≤ 2)
    (fun e => Filter.Eventually.of_forall fun x => centeredEdge_operatorNorm_le_two ρ hρ e (x e))
    (iIndepFun_pi (fun e => (measurable_of_finite (centeredEdge ρ e)).aemeasurable))
  have hv := actual_variance_le_np ρ hρ p hp
  have hlog : 0 ≤ 1 + Real.log (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.log_nonneg hn1]
  constructor
  · simpa only [centeredEdge_sum] using hbound.1
  · have hmono := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv)
      (Real.sqrt_nonneg (1 + Real.log (n : ℝ)))
    have hh := hbound.2
    simp_rw [centeredEdge_sum] at hh
    nlinarith

/-- Actual binary labels whose within/across classes both have size n/2. -/
def Balanced {n : ℕ} (σ : Fin n → Fin 2) : Prop :=
  ∀ i, (Finset.univ.filter (fun j => σ i = σ j)).card = n / 2 ∧
    (Finset.univ.filter (fun j => σ i ≠ σ j)).card = n / 2

/-- The actual upper-coordinate probability for within/across binary communities. -/
def communityRate {n : ℕ} (σ : Fin n → Fin 2) (p q : ℝ≥0) (e : UpperPair n) : ℝ≥0 :=
  if σ e.1.1 = σ e.1.2 then p else q

/-- The population adjacency with within-community p, across-community q and diagonal p. -/
def communityMean {n : ℕ} (σ : Fin n → Fin 2) (p q : ℝ≥0) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if σ i = σ j then (p : ℝ) else (q : ℝ)

/-- The loop-inclusive expected degree scale of a balanced two-community model. -/
def degreeScale (n : ℕ) (p q : ℝ≥0) : ℝ := ((p : ℝ) + (q : ℝ)) * (n : ℝ) / 2

/-- The within/across coordinate rates are admissible Bernoulli probabilities. -/
lemma communityRate_le_one {n : ℕ} (σ : Fin n → Fin 2) (p q : ℝ≥0)
    (hqp : q ≤ p) (hp1 : p ≤ 1) : ∀ e, communityRate σ p q e ≤ 1 := by
  intro e
  unfold communityRate
  split_ifs
  · exact hp1
  · exact hqp.trans hp1

/-- Every coordinate rate is bounded by the within-community rate. -/
lemma communityRate_le_p {n : ℕ} (σ : Fin n → Fin 2) (p q : ℝ≥0)
    (hqp : q ≤ p) : ∀ e, communityRate σ p q e ≤ p := by
  intro e
  unfold communityRate
  split_ifs
  · exact le_rfl
  · exact hqp

/-- The explicit within/across population matrix equals the generic coordinate-law mean. -/
lemma communityMean_eq_meanMatrix {n : ℕ} (σ : Fin n → Fin 2) (p q : ℝ≥0) :
    communityMean σ p q = meanMatrix (communityRate σ p q) := by
  ext i j
  unfold communityMean meanMatrix communityRate upperIndex
  split_ifs <;> simp_all [eq_comm]

/-- A diagonal coordinate of the actual population adjacency has value p. -/
lemma communityMean_diagonal {n : ℕ} (σ : Fin n → Fin 2) (p q : ℝ≥0) (i : Fin n) :
    communityMean σ p q i i = (p : ℝ) := by simp [communityMean]

/-- Balanced equal communities give the exact loop-inclusive population row degree. -/
lemma communityMean_row_sum {n : ℕ} (heven : Even n) (σ : Fin n → Fin 2)
    (hbal : Balanced σ) (p q : ℝ≥0) (i : Fin n) :
    (∑ j, communityMean σ p q i j) = degreeScale n p q := by
  have hnat : 2 * (n / 2) = n := by rcases heven with ⟨k,hk⟩; omega
  have hcast : 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hnat
  simp only [communityMean, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  rw [(hbal i).1, (hbal i).2]
  dsimp [degreeScale]
  nlinarith

/-- A universal scalar comparison converts the positive-even-dimensional Bernstein scale to the degree/logarithm scale. -/
lemma universal_log_scale_bound {n : ℕ} (hn : 2 ≤ n) {p q v : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (_hv : 0 ≤ v) (hvar : v ≤ (n : ℝ) * p) :
    24 * (Real.sqrt v * Real.sqrt (1 + Real.log (n : ℝ)) +
      2 * (1 + Real.log (n : ℝ))) ≤
        144 * (Real.sqrt (((p + q) * (n : ℝ) / 2) * Real.log (n : ℝ)) + Real.log (n : ℝ)) := by
  let d := (p + q) * (n : ℝ) / 2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hln : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hln0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hvd : v ≤ 2 * d := by dsimp [d]; nlinarith [mul_nonneg (Nat.cast_nonneg n) hq]
  have hsv : Real.sqrt v ≤ 2 * Real.sqrt d := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hd0]
  have hsl : Real.sqrt (1 + Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hln0]
  have hprod := mul_le_mul hsv hsl (Real.sqrt_nonneg (1 + Real.log (n : ℝ)))
    (by positivity : 0 ≤ 2 * Real.sqrt d)
  have hsqrt : Real.sqrt (d * Real.log (n : ℝ)) = Real.sqrt d * Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_mul hd0 _
  change _ ≤ 144 * (Real.sqrt (d * Real.log (n : ℝ)) + Real.log (n : ℝ))
  rw [hsqrt]
  nlinarith [Real.sqrt_nonneg d, Real.sqrt_nonneg (Real.log (n : ℝ))]

/-- The actual matrix expectation agrees with the coordinate-law mean under every full-law realization. -/
lemma realization_mean_matrix {n : ℕ} (ρ : UpperPair n → ℝ≥0) (hρ : ∀ e, ρ e ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Configuration n}
    (hX : HasLaw X (law ρ hρ) μ) :
    (∫ ω, adjacency (X ω) ∂μ) = meanMatrix ρ :=
  (hX.integral_comp (f := adjacency) (measurable_of_finite _).aestronglyMeasurable).trans
    (integral_adjacency_matrix ρ hρ)

/-- One universal constant bounds the genuine expected Euclidean operator norm
of balanced loop-inclusive adjacency noise for every realization of its full
joint Bernoulli law. -/
theorem exists_community_noise_expectation_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 0 < n → Even n →
    ∀ (σ : Fin n → Fin 2), Balanced σ →
    ∀ (p q : ℝ≥0) (hqp : q < p) (hp1 : p ≤ 1),
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → Configuration n)
      (_hX : HasLaw X (law (communityRate σ p q)
        (communityRate_le_one σ p q hqp.le hp1)) μ),
    Integrable (fun ω => realMatrixOperatorNorm
      (adjacency (X ω) - ∫ z, adjacency (X z) ∂μ)) μ ∧
      (∫ ω, realMatrixOperatorNorm (adjacency (X ω) - ∫ z, adjacency (X z) ∂μ) ∂μ) ≤
        C * (Real.sqrt (degreeScale n p q * Real.log (n : ℝ)) + Real.log (n : ℝ)) := by
  refine ⟨144, by norm_num, ?_⟩
  intro n hn heven σ _hbal p q hqp hp1 Ω _ μ _ X hX
  let ρ := communityRate σ p q
  let hρ := communityRate_le_one σ p q hqp.le hp1
  have hn2 : 2 ≤ n := by rcases heven with ⟨k,hk⟩; omega
  have hmean := realization_mean_matrix ρ hρ hX
  let f : Configuration n → ℝ := fun x => realMatrixOperatorNorm (adjacency x - meanMatrix ρ)
  have hf : Integrable f (law ρ hρ) := Integrable.of_finite
  have hfmap : Integrable f (μ.map X) := hX.map_eq.symm ▸ hf
  have hfi : Integrable (f ∘ X) μ := hfmap.comp_aemeasurable hX.aemeasurable
  refine ⟨?_, ?_⟩
  · simpa only [hmean, Function.comp_def, f] using hfi
  · rw [hmean]
    have htransport := hX.integral_comp (f := f) (measurable_of_finite _).aestronglyMeasurable
    change (∫ ω, f (X ω) ∂μ) ≤ _
    have htransport' : (∫ ω, f (X ω) ∂μ) = ∫ x, f x ∂law ρ hρ := by
      simpa only [Function.comp_def] using htransport
    rw [htransport']
    have hbase := (canonical_expected_noise_bound hn ρ hρ p (communityRate_le_p σ p q hqp.le)).2
    have hv : 0 ≤ (n : ℝ) * (p : ℝ) := by positivity
    exact hbase.trans (by simpa only [degreeScale] using
      universal_log_scale_bound hn2 p.coe_nonneg q.coe_nonneg hv le_rfl)

end NumStability.HDP.Graph.CommunityNoiseExpectation
end
