import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.NormalEquations
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.MinimumNorm
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Normwise
import ComputationalMathematics.Source.LeastSquares.WeightedProblems.WeightedLimit

namespace NumStability

/-!
# MinimumNormBackwardError


-/

/-- Full column rank makes every least-squares minimizer the unique, hence
    minimum-Euclidean-norm, least-squares minimizer. -/
theorem IsMinimumNormLeastSquaresMinimizer.of_rectMatMulVec_injective
    {m n : ℕ} {A : Fin m → Fin n → ℝ} {b : Fin m → ℝ}
    {y : Fin n → ℝ} (hA : Function.Injective (rectMatMulVec A))
    (hy : IsLeastSquaresMinimizer A b y) :
    IsMinimumNormLeastSquaresMinimizer A b y := by
  refine ⟨hy, ?_⟩
  intro z hz
  have hzy : z = y :=
    IsLeastSquaresMinimizer.eq_of_rectMatMulVec_injective hA hz hy
  subst z
  exact le_rfl
/-- The minimum-norm condition is automatic when the perturbed matrix
    has full column rank. -/
theorem LSMinimumNormBackwardErrorFeasible.of_normwise_of_injective
    {m n : ℕ} {A : Fin m → Fin n → ℝ} {b : Fin m → ℝ}
    {y : Fin n → ℝ} {DeltaA : Fin m → Fin n → ℝ}
    {Deltab : Fin m → ℝ}
    (hfeas : LSNormwiseBackwardErrorFeasible A b y DeltaA Deltab)
    (hinj : Function.Injective
      (rectMatMulVec (fun i j => A i j + DeltaA i j))) :
    LSMinimumNormBackwardErrorFeasible A b y DeltaA Deltab :=
  IsMinimumNormLeastSquaresMinimizer.of_rectMatMulVec_injective hinj hfeas
/-- the immediate full-rank-at-the-minimum
    subcase of the minimum-norm backward-error invariance remark.

    If an ordinary cost-minimizing perturbation for the relation has injective
    perturbed matrix action, its least-squares minimizer is unique. Therefore
    the same perturbation attains the strengthened minimum-norm problem, and
    the two backward-error infima are equal. This theorem deliberately does
    not claim the deeper cited result for rank-deficient minimizing data. -/
theorem lsMinimumNormBackwardErrorEtaF_eq_normwise_of_attained_injective
    {m n : ℕ} (theta : ℝ)
    (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (y : Fin n → ℝ)
    (DeltaA : Fin m → Fin n → ℝ) (Deltab : Fin m → ℝ)
    (hfeas : LSNormwiseBackwardErrorFeasible A b y DeltaA Deltab)
    (hmin : ∀ (DeltaA' : Fin m → Fin n → ℝ)
        (Deltab' : Fin m → ℝ),
      LSNormwiseBackwardErrorFeasible A b y DeltaA' Deltab' →
        lsNormwiseBackwardErrorCostF theta DeltaA Deltab ≤
          lsNormwiseBackwardErrorCostF theta DeltaA' Deltab')
    (hinj : Function.Injective
      (rectMatMulVec (fun i j => A i j + DeltaA i j))) :
    lsMinimumNormBackwardErrorEtaF theta A b y =
      lsNormwiseBackwardErrorEtaF theta A b y := by
  have hstrong :
      LSMinimumNormBackwardErrorFeasible A b y DeltaA Deltab :=
    LSMinimumNormBackwardErrorFeasible.of_normwise_of_injective hfeas hinj
  have hord_eq :
      lsNormwiseBackwardErrorEtaF theta A b y =
        lsNormwiseBackwardErrorCostF theta DeltaA Deltab :=
    lsNormwiseBackwardErrorEtaF_eq_costF_of_feasible_minimizer
      theta A b y DeltaA Deltab hfeas hmin
  apply le_antisymm
  · rw [hord_eq]
    exact lsMinimumNormBackwardErrorEtaF_le_costF_of_feasible
      theta A b y DeltaA Deltab hstrong
  · unfold lsMinimumNormBackwardErrorEtaF
    apply le_csInf
    · exact ⟨lsNormwiseBackwardErrorCostF theta DeltaA Deltab,
        lsMinimumNormBackwardErrorValuesF.mem_of_feasible
          theta A b y DeltaA Deltab hstrong⟩
    · intro eta heta
      rcases heta with ⟨DeltaA', Deltab', hstrong', rfl⟩
      exact lsNormwiseBackwardErrorEtaF_le_costF_of_feasible
        theta A b y DeltaA' Deltab' hstrong'.to_normwise

/-! ## The square-domain discrepancy in the prose claim

The cited Sun result is stated for a strictly tall matrix and matrix-only
perturbations. Read literally over 's square-or-tall domain, the
 sentence about is false. The scalar instance below proves the
discrepancy without relying on numerical evaluation.
-/
/-- Scalar source matrix in the square counterexample to the unqualified
     minimum-norm backward-error invariance claim. -/
def P404SquareA : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
/-- Scalar right-hand side in the square counterexample. -/
def P404SquareB : Fin 1 → ℝ := fun _ => 3
/-- Nonzero candidate solution in the square counterexample. -/
def P404SquareY : Fin 1 → ℝ := fun _ => 1
private def P404SquareDeltaA (a : ℝ) : Fin 1 → Fin 1 → ℝ :=
  fun _ _ => a
private def P404SquareDeltaB (d : ℝ) : Fin 1 → ℝ :=
  fun _ => d
private theorem p404_square_cost (a d : ℝ) :
    lsNormwiseBackwardErrorCostF 1 (P404SquareDeltaA a)
        (P404SquareDeltaB d) =
      Real.sqrt (a ^ 2 + d ^ 2) := by
  simp [lsNormwiseBackwardErrorCostF,
    lsNormwiseBackwardErrorWeightedMatrix, frobNormRect, frobNormSqRect,
    P404SquareDeltaB, Fin.append]
  norm_num [Fin.addCases, P404SquareDeltaA]
private theorem p404_square_ordinary_feasible_at_zero :
    LSNormwiseBackwardErrorFeasible P404SquareA P404SquareB
      P404SquareY (P404SquareDeltaA (-1))
      (P404SquareDeltaB 0) := by
  intro z
  simp [lsObjective, lsResidual, rectMatMulVec, vecNorm2Sq,
    P404SquareA, P404SquareB, P404SquareY,
    P404SquareDeltaA, P404SquareDeltaB]
private theorem p404_square_strong_feasible_at_two :
    LSMinimumNormBackwardErrorFeasible P404SquareA
      P404SquareB P404SquareY
      (P404SquareDeltaA 1) (P404SquareDeltaB (-1)) := by
  apply LSMinimumNormBackwardErrorFeasible.of_normwise_of_injective
  · intro z
    simp [lsObjective, lsResidual, rectMatMulVec, vecNorm2Sq,
      P404SquareA, P404SquareB, P404SquareY,
      P404SquareDeltaA, P404SquareDeltaB]
    nlinarith [sq_nonneg (z 0 - 1)]
  · intro x z hxz
    funext i
    have h := congrFun hxz 0
    simp [rectMatMulVec, P404SquareA,
      P404SquareDeltaA] at h
    simpa [Subsingleton.elim i 0] using h
private theorem p404_square_strong_implies_relation (a d : ℝ)
    (h : LSMinimumNormBackwardErrorFeasible P404SquareA
      P404SquareB P404SquareY
      (P404SquareDeltaA a) (P404SquareDeltaB d)) :
    d = a - 2 := by
  have hB : 1 + a ≠ 0 := by
    intro hzero
    have hzmin : IsLeastSquaresMinimizer
        (fun i j => P404SquareA i j +
          P404SquareDeltaA a i j)
        (fun i => P404SquareB i + P404SquareDeltaB d i)
        (fun _ => 0) := by
      intro z
      simp [lsObjective, lsResidual, rectMatMulVec, vecNorm2Sq,
        P404SquareA, P404SquareB,
        P404SquareDeltaA, P404SquareDeltaB, hzero]
    have hnorm := h.2 (fun _ => 0) hzmin
    norm_num [vecNorm2, vecNorm2Sq, P404SquareY] at hnorm
  have horth :=
    (IsLeastSquaresMinimizer.rectLSNormalEquations h.1).residual_orthogonal 0
  simp [lsResidual, rectMatMulVec, P404SquareA,
    P404SquareB, P404SquareY,
    P404SquareDeltaA, P404SquareDeltaB] at horth
  rcases horth with hzero | hrel
  · exact (hB hzero).elim
  · linarith
private theorem p404_sqrt_two_le_square_strong_cost (a d : ℝ)
    (h : LSMinimumNormBackwardErrorFeasible P404SquareA
      P404SquareB P404SquareY
      (P404SquareDeltaA a) (P404SquareDeltaB d)) :
    Real.sqrt 2 ≤ lsNormwiseBackwardErrorCostF 1
      (P404SquareDeltaA a) (P404SquareDeltaB d) := by
  rw [p404_square_cost]
  have hd := p404_square_strong_implies_relation a d h
  rw [hd]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (a - 1)]
/-- exact square-domain source
    discrepancy for the unqualified minimum-norm backward-error claim.

    For `A = [1]`, `b = [3]`, `y = [1]`, and finite weight `theta = 1`, the
    ordinary backward error is at most `1`, while the strengthened
    minimum-norm backward error is at least `sqrt 2`.  Both `b` and `y` are
    nonzero.  Hence the two infima cannot be equal on the full square-or-tall
     domain; the cited strict-tall result must not be silently
    generalized to `m = n`. -/
theorem p404_square_source_discrepancy :
    P404SquareB ≠ 0 ∧
    P404SquareY ≠ 0 ∧
    lsNormwiseBackwardErrorEtaF 1 P404SquareA P404SquareB
        P404SquareY ≤ 1 ∧
    Real.sqrt 2 ≤
      lsMinimumNormBackwardErrorEtaF 1 P404SquareA
        P404SquareB P404SquareY ∧
    lsMinimumNormBackwardErrorEtaF 1 P404SquareA
        P404SquareB P404SquareY ≠
      lsNormwiseBackwardErrorEtaF 1 P404SquareA
        P404SquareB P404SquareY := by
  have hb : P404SquareB ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [P404SquareB] at h0
  have hy : P404SquareY ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [P404SquareY] at h0
  have hord :
      lsNormwiseBackwardErrorEtaF 1 P404SquareA
          P404SquareB P404SquareY ≤ 1 := by
    have hcost : lsNormwiseBackwardErrorCostF 1
        (P404SquareDeltaA (-1))
        (P404SquareDeltaB 0) = 1 := by
      rw [p404_square_cost]
      norm_num
    calc
      lsNormwiseBackwardErrorEtaF 1 P404SquareA
          P404SquareB P404SquareY ≤
          lsNormwiseBackwardErrorCostF 1
            (P404SquareDeltaA (-1))
            (P404SquareDeltaB 0) :=
        lsNormwiseBackwardErrorEtaF_le_costF_of_feasible
          1 P404SquareA P404SquareB P404SquareY
          (P404SquareDeltaA (-1))
          (P404SquareDeltaB 0)
          p404_square_ordinary_feasible_at_zero
      _ = 1 := hcost
  have hstrong : Real.sqrt 2 ≤
      lsMinimumNormBackwardErrorEtaF 1 P404SquareA
        P404SquareB P404SquareY := by
    unfold lsMinimumNormBackwardErrorEtaF
    apply le_csInf
    · exact ⟨lsNormwiseBackwardErrorCostF 1
          (P404SquareDeltaA 1) (P404SquareDeltaB (-1)),
        lsMinimumNormBackwardErrorValuesF.mem_of_feasible
          1 P404SquareA P404SquareB P404SquareY
          (P404SquareDeltaA 1) (P404SquareDeltaB (-1))
          p404_square_strong_feasible_at_two⟩
    · intro eta heta
      rcases heta with ⟨aM, dbv, hfeas, rfl⟩
      let a : ℝ := aM 0 0
      let d : ℝ := dbv 0
      have haM : aM = P404SquareDeltaA a := by
        funext i j
        simp [a, P404SquareDeltaA, Subsingleton.elim i 0,
          Subsingleton.elim j 0]
      have hdbv : dbv = P404SquareDeltaB d := by
        funext i
        simp [d, P404SquareDeltaB, Subsingleton.elim i 0]
      rw [haM, hdbv]
      exact p404_sqrt_two_le_square_strong_cost a d
        (by simpa [haM, hdbv] using hfeas)
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hb, hy, hord, hstrong, ?_⟩
  intro heq
  rw [heq] at hstrong
  linarith

end NumStability
