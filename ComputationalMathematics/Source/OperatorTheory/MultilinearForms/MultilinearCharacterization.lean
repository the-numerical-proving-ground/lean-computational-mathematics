/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.Multilinear.LinearCombination
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorFormsSpec

/-! # Multilinear Characterization -/

set_option autoImplicit false

noncomputable section

universe u v w

namespace NumStability.OperatorTheory

theorem multilinearBundledCharacterization :
    Specifications.multilinearBundledCharacterization.{u, v, w} := by
  refine ⟨?_, ?_, ?_⟩
  · intro k V W _ _ _ _ _ _ F
    exact MultilinearForms.exists_multilinearMap_iff F
  · intro k V _ _ _ F
    simpa only [smul_eq_mul] using! MultilinearForms.exists_multilinearMap_iff F
  · intro V W Z _ _ _ _ _ _ _ _ _ F
    simpa only [RingHom.id_apply, and_comm] using
      MultilinearForms.exists_semilinearLinearMap_iff (RingHom.id ℂ) F

end NumStability.OperatorTheory
