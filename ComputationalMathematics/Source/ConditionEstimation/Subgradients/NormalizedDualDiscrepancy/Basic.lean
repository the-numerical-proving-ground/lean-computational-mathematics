import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.NormEstimation.PNorm.Duality.PNormPowerMethod
import ComputationalMathematics.Algorithms.NormEstimation.PNorm.PowerMethod.PNormPowerMethod
import ComputationalMathematics.Analysis.MatrixAlgebra

/-!
# NormalizedDualDiscrepancy Basic

Canonical destination for material split out of
`NumStability.Algorithms.PNormPowerMethod` by wave W10 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

namespace NumStability

namespace NormEstimation

open scoped BigOperators

/-- The one-dimensional matrix `[2]` used to audit the literal coefficient in
-/
noncomputable def counterexampleA : Fin 1 → Fin 1 → ℝ := fun _ _ => 2

/-- The unit vector `[1]` in the equation audit. -/
noncomputable def counterexampleX : Fin 1 → ℝ := fun _ => 1

lemma counterexampleX_norm : vecNorm2 counterexampleX = 1 := by
  simp [counterexampleX, vecNorm2, vecNorm2Sq]

lemma counterexample_y :
    (pNormPair_two (by omega : 0 < 1) counterexampleA).yof
      counterexampleX = (fun _ : Fin 1 => 2) := by
  funext i
  change (∑ j : Fin 1, counterexampleA i j * counterexampleX j) = 2
  simp [counterexampleA, counterexampleX]

lemma normalize2_two :
    normalize2 (by omega : 0 < 1) (fun _ : Fin 1 => (2 : ℝ)) =
      (fun _ => 1) := by
  have hne : (fun _ : Fin 1 => (2 : ℝ)) ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 1)
    norm_num at hh
  rw [normalize2, ite_eq_right hne]
  funext i
  simp [vecNorm2, vecNorm2Sq]

lemma counterexample_z :
    (pNormPair_two (by omega : 0 < 1) counterexampleA).zof
      counterexampleX = (fun _ : Fin 1 => 2) := by
  have hdp : (pNormPair_two (by omega : 0 < 1) counterexampleA).dp
      ((pNormPair_two (by omega : 0 < 1) counterexampleA).yof
        counterexampleX) = (fun _ : Fin 1 => 1) := by
    change normalize2 (by omega : 0 < 1)
      ((pNormPair_two (by omega : 0 < 1) counterexampleA).yof
        counterexampleX) = _
    rw [counterexample_y]
    exact normalize2_two
  funext j
  change (∑ i : Fin 1, counterexampleA i j *
    (pNormPair_two (by omega : 0 < 1) counterexampleA).dp
      ((pNormPair_two (by omega : 0 < 1) counterexampleA).yof
        counterexampleX) i) = 2
  rw [hdp]
  simp [counterexampleA]

lemma normalize2_one :
    normalize2 (by omega : 0 < 1) (fun _ : Fin 1 => (1 : ℝ)) =
      (fun _ => 1) := by
  have hne : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 1)
    norm_num at hh
  rw [normalize2, ite_eq_right hne]
  funext i
  simp [vecNorm2, vecNorm2Sq]

lemma counterexample_y_norm :
    (pNormPair_two (by omega : 0 < 1) counterexampleA).pN
      ((pNormPair_two (by omega : 0 < 1) counterexampleA).yof
        counterexampleX) = 2 := by
  change vecNorm2
    ((pNormPair_two (by omega : 0 < 1) counterexampleA).yof
      counterexampleX) = 2
  rw [counterexample_y]
  simp [vecNorm2, vecNorm2Sq]

lemma counterexample_dp_x :
    (pNormPair_two (by omega : 0 < 1) counterexampleA).dp
      counterexampleX = (fun _ : Fin 1 => 1) := by
  change normalize2 (by omega : 0 < 1) counterexampleX = _
  change normalize2 (by omega : 0 < 1) (fun _ : Fin 1 => (1 : ℝ)) = _
  exact normalize2_one

lemma counterexample_dq_z :
    (pNormPair_two (by omega : 0 < 1) counterexampleA).dq
      ((pNormPair_two (by omega : 0 < 1) counterexampleA).zof
        counterexampleX) = (fun _ : Fin 1 => 1) := by
  change normalize2 (by omega : 0 < 1)
    ((pNormPair_two (by omega : 0 < 1) counterexampleA).zof
      counterexampleX) = _
  rw [counterexample_z]
  exact normalize2_two

/-- The displayed Kuhn--Tucker equation preceding holds exactly for
`A=[2]`, `x=[1]` in the concrete `p=2` power-method model. -/
theorem counterexample_satisfies_KKT :
    (pNormPair_two (by omega : 0 < 1) counterexampleA).zof
      counterexampleX =
      fun i =>
        ((pNormPair_two (by omega : 0 < 1) counterexampleA).pN
          ((pNormPair_two (by omega : 0 < 1) counterexampleA).yof
            counterexampleX) /
        (pNormPair_two (by omega : 0 < 1) counterexampleA).pN
          counterexampleX) *
        (pNormPair_two (by omega : 0 < 1) counterexampleA).dp
          counterexampleX i := by
  rw [counterexample_z, counterexample_y_norm]
  change (fun _ : Fin 1 => (2 : ℝ)) = fun i =>
    (2 / vecNorm2 counterexampleX) *
      (pNormPair_two (by omega : 0 < 1) counterexampleA).dp
        counterexampleX i
  rw [counterexampleX_norm, counterexample_dp_x]
  norm_num

/-- **Literal is false for normalized dual maps.** For the
same stationary `p=2` example, its printed right-hand side is `[1/2]`, not
`x=[1]`.  Thus the coefficient `‖x‖ₚ²/‖Ax‖ₚ` cannot be an equality with the
unit-norm `dualq` used by. The scale-invariant normalized-dual
relation is instead `x = ‖x‖ₚ dualq(Aᵀ dualp(Ax))`. -/
theorem lapackNormEstimateLiteral_counterexample :
    counterexampleX ≠ fun i =>
      ((pNormPair_two (by omega : 0 < 1) counterexampleA).pN
          counterexampleX ^ 2 /
        (pNormPair_two (by omega : 0 < 1) counterexampleA).pN
          ((pNormPair_two (by omega : 0 < 1) counterexampleA).yof
            counterexampleX)) *
        (pNormPair_two (by omega : 0 < 1) counterexampleA).dq
          ((pNormPair_two (by omega : 0 < 1) counterexampleA).zof
            counterexampleX) i := by
  intro heq
  have h0 := congrFun heq (0 : Fin 1)
  rw [counterexample_y_norm, counterexample_dq_z] at h0
  change (1 : ℝ) = (vecNorm2 counterexampleX ^ 2 / 2) * 1 at h0
  rw [counterexampleX_norm] at h0
  norm_num at h0

end NormEstimation
end NumStability
