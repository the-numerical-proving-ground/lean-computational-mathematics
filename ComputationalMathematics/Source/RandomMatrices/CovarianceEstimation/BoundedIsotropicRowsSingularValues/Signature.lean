import ComputationalMathematics.HDP.Matrix.CenteredRankOneVariance
import ComputationalMathematics.Analysis.SingularValues.CourantFischer
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extreme singular values of matrices with bounded isotropic rows

There are absolute constants `C, c > 0`, chosen before all data, with the following property.
Let `A` be an `m × (k + 1)` random matrix whose rows `Xᵢ` are independent isotropic random
vectors in `ℝ^(k+1)` (that is, `E[Xᵢ Xᵢᵀ] = I`) with `‖Xᵢ‖ ≤ K √(k + 1)` almost surely for some
`K ≥ 0`. The rows need not be identically distributed or have mean zero; every column dimension
`k + 1 ≥ 1` and every row count `m ≥ 0` is allowed. Then every row and its rank-one matrix
`Xᵢ Xᵢᵀ` are integrable, and for every `t ≥ 1`, with `B = C K t √((k + 1) log (k + 1))`, the
event `√m - B ≤ s_min(A) ≤ s_max(A) ≤ √m + B` has probability at least `1 - 2 (k + 1)^(-c t²)`.

The singular values are the square roots of the decreasingly ordered eigenvalues of `AᵀA`, so
`s_max(A)` is the first and `s_min(A)` the `(k + 1)`-st of them; all `k + 1` positions are
counted, so `s_min(A) = 0` when `m < k + 1`. The logarithm is the natural one, and the bound `B`
is linear in `K`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.BoundedIsotropicRowsSingularValues
open NumStability
open NumStability.HDP.Matrix.RankOneSamples
open NumStability.HDP.Matrix.CenteredRankOneVariance

/-- Real square matrices as a normed space with the entrywise norm, used for Bochner
integrals of matrices. -/
local instance squareMatrixNormedSpace {n : ℕ} : NormedSpace ℝ (Mat n) :=
  Matrix.normedSpace
/-- The Borel σ-algebra on real square matrices. -/
local instance squareMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) :=
  borel _
/-- The σ-algebra on real square matrices is the Borel σ-algebra of their topology. -/
local instance squareMatrixBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

/-- Absolute constants `C, c > 0` such that, for independent isotropic rows bounded by
`K √(k + 1)`, the rows are integrable and the extreme singular values lie in
`[√m - B, √m + B]` with `B = C K t √((k + 1) log (k + 1))`, with probability at least
`1 - 2 (k + 1)^(-c t²)` for every `t ≥ 1`. -/
def Statement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {k m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (Xi : Fin m → Ω → Vec (k + 1))
      (_hXi : ∀ i, Measurable (Xi i))
      (_hind : iIndepFun Xi P) {K : ℝ} (_hK : 0 ≤ K)
      (_hiso : ∀ i, meanOuter P (Xi i) = 1)
      (_hb : ∀ i, ∀ᵐ ω ∂P, ‖Xi i ω‖ ≤ K * Real.sqrt (k + 1 : ℝ)),
      (∀ i, Integrable (Xi i) P ∧ Integrable (fun ω => outer (Xi i ω)) P) ∧
      ∀ (t : ℝ), 1 ≤ t →
        let B := C * K * t * Real.sqrt ((k + 1 : ℝ) * Real.log (k + 1 : ℝ))
        1 - 2 * (k + 1 : ℝ) ^ (-(c * t ^ 2)) ≤
          P.real {ω |
            Real.sqrt (m : ℝ) - B ≤
              rectCourantFischerSingularValue (fun i j => Xi i ω j) (Fin.last k) ∧
            rectCourantFischerSingularValue (fun i j => Xi i ω j) (Fin.last k) ≤
              rectCourantFischerSingularValue (fun i j => Xi i ω j) 0 ∧
            rectCourantFischerSingularValue (fun i j => Xi i ω j) 0 ≤
              Real.sqrt (m : ℝ) + B}

end NumStability.HDP.Contract.BoundedIsotropicRowsSingularValues
