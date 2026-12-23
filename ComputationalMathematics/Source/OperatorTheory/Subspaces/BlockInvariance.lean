/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.Subspaces.Blocks
import ComputationalMathematics.Analysis.InnerProductSpace.Submodule.InvariantCompressions

/-! # Block Invariance -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem blockInvariance : Specifications.blockInvariance.{u} := by
  intro H _ _ _ M A
  dsimp only
  have hM := (NumStability.orthogonal_compression_eq_zero_iff_invariant M A).symm
  have hN := (NumStability.orthogonal_compression_eq_zero_iff_invariant Mᗮ A).symm
  rw [Submodule.orthogonal_orthogonal] at hN
  refine ⟨hM, ?_, ?_⟩
  · exact ⟨fun h => ⟨hN.mp h.2, hM.mp h.1⟩,
      fun h => ⟨hM.mpr h.2, hN.mpr h.1⟩⟩
  · rintro ⟨hC, hD⟩ x y
    have h := NumStability.orthogonal_blocks_reconstruct M A x y
    simpa only [hC, hD, LinearMap.zero_apply, add_zero, zero_add] using! h

theorem invariantReducing : Specifications.invariantReducing.{u} := by
  intro H _ _ _ M A
  dsimp only
  have hM : M ∈ Module.End.invtSubmodule A ↔ ∀ x : H, x ∈ M → A x ∈ M :=
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem A
  have hN : Mᗮ ∈ Module.End.invtSubmodule A ↔ ∀ x : H, x ∈ Mᗮ → A x ∈ Mᗮ :=
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem A
  refine ⟨hM, and_congr hM hN, ?_⟩
  intro h
  obtain ⟨_, hequiv, hdiag⟩ := blockInvariance H M A
  obtain ⟨hC, hD⟩ := hequiv.mp ⟨hM.mp h.1, hN.mp h.2⟩
  refine ⟨hC, hD, ?_⟩
  apply LinearMap.ext
  intro p
  exact hdiag ⟨hC, hD⟩ (WithLp.ofLp p).1 (WithLp.ofLp p).2

end NumStability.OperatorTheory
