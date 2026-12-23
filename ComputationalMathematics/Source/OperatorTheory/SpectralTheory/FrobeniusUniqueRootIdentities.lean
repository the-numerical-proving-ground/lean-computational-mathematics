/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.FrobeniusUniqueRoot
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.FrobeniusUniqueRootIdentitiesSpec
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.TraceCoordinates

/-! # Frobenius Unique Root Identities -/

set_option autoImplicit false
open scoped BigOperators
universe u

namespace NumStability.OperatorTheory

theorem frobeniusTraceAndEveryBasisEntriesUniqueRoot :
    Specifications.frobeniusTraceAndEveryBasisEntriesUniqueRoot.{u} := by
  intro H _ _ _ A
  obtain ⟨_, _, _, htrace⟩ := frobeniusNormAndTraceUniqueRoot.{u} H
  obtain ⟨him, hre, hsq, hnorm⟩ := htrace A
  refine ⟨him, hre, hsq, hnorm, ?_⟩
  intro E
  have hentries : LinearMap.trace ℂ H ((LinearMap.adjoint A).comp A) =
      (((∑ i, ∑ j, ‖LinearMap.toMatrix E.toBasis E.toBasis A i j‖ ^ 2) : ℝ) : ℂ) :=
    trace_adjoint_comp_self_eq_sum_matrix_norm_sq A E
  refine ⟨?_, hentries, ?_⟩
  · intro i j
    rw [LinearMap.toMatrix_apply, E.coe_toBasis_repr_apply]
    exact E.repr_apply_apply (A (E j)) i
  · refine hnorm.trans ?_
    rw [hentries, Complex.ofReal_re]

end NumStability.OperatorTheory
