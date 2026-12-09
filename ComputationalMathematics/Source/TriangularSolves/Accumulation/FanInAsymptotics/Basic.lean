import ComputationalMathematics.Algorithms.Summation.Compensated.FiniteFormat
import ComputationalMathematics.Analysis.FirstOrder.AsymptoticFamilies
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.DoolittleResiduals
import ComputationalMathematics.Source.OrthogonalFactorizations.Householder.BackwardError.ColumnPivot

/-!
# FanInAsymptotics Basic

Canonical destination for material split out of
the related development by wave W12 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open Filter Asymptotics
open scoped BigOperators
open scoped Topology
open scoped Matrix.Norms.Operator

namespace NumStability

/-- The bounded coefficient in the identity
`gamma_n(u) = u * triangularGammaUnitCoefficient n u`. -/
noncomputable def triangularGammaUnitCoefficient (n : ℕ) (u : ℝ) : ℝ :=
  (n : ℝ) / (1 - (n : ℝ) * u)

theorem gamma_eq_unit_mul_coefficient (fp : FPModel) (n : ℕ) :
    gamma fp n = fp.u * triangularGammaUnitCoefficient n fp.u := by
  unfold gamma triangularGammaUnitCoefficient
  ring

theorem gammaUnitCoefficient_continuousAt_zero (n : ℕ) :
    ContinuousAt (triangularGammaUnitCoefficient n) 0 := by
  unfold triangularGammaUnitCoefficient
  exact continuousAt_const.div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
    (by
      change 1 - (n : ℝ) * 0 ≠ 0
      norm_num)

/-- With the operation count fixed, `gamma_n` is uniformly `O(u)` along a
vanishing-roundoff family. -/
theorem gamma_family_isBigO_unit
    {ι : Type*} {l : Filter ι} (fp : ι → FPModel) (n : ℕ)
    (hu : Tendsto (fun t => (fp t).u) l (𝓝 0)) :
    (fun t => gamma (fp t) n) =O[l] (fun t => (fp t).u) := by
  have hu_refl := Asymptotics.isBigO_refl (fun t => (fp t).u) l
  have hcoeff :
      (fun t => triangularGammaUnitCoefficient n (fp t).u) =O[l]
        (fun _ : ι => (1 : ℝ)) := by
    simpa only [Function.comp_apply] using!
      (gammaUnitCoefficient_continuousAt_zero n).tendsto.isBigO_one
        ℝ |>.comp_tendsto hu
  simpa only [gamma_eq_unit_mul_coefficient, mul_one] using
    hu_refl.mul hcoeff

/-- Entrywise asymptotic comparison for a family of fixed-size matrices. -/
def MatrixFamilyAsymptotics {ι : Type*} {n : ℕ} (l : Filter ι)
    (scale : ι → ℝ) (X : ι → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, (fun t => X t i j) =O[l] scale

end NumStability
