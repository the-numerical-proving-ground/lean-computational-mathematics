/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.ExteriorPowerTraceRootsSpec
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetryPowerTrace
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerTraceSpec
import Mathlib.Data.Finset.Sort

/-! # Exterior Power Trace Roots -/

set_option autoImplicit false
noncomputable section
universe u
open scoped BigOperators

namespace NumStability.OperatorTheory

private theorem esymm_eq_sum_strict {R : Type*} [CommSemiring R] {n : ℕ}
    (k : ℕ) (a : Fin n → R) :
    (Finset.univ.val.map a).esymm k =
      ∑ I : {f : Fin k → Fin n // StrictMono f}, ∏ j, a (I.val j) := by
  classical
  rw [Finset.esymm_map_val]
  symm
  let embedding (I : {f : Fin k → Fin n // StrictMono f}) : Fin k ↪ Fin n :=
    ⟨I.val, I.property.injective⟩
  apply Finset.sum_bij (fun I _ => Finset.univ.map (embedding I))
  · intro I _
    apply Finset.mem_powersetCard.2
    exact ⟨Finset.subset_univ _, by simp⟩
  · intro I _ J _ heq
    apply Subtype.ext
    apply I.property.range_inj_of_wellFoundedLT J.property |>.mp
    have same := congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) heq
    simpa [embedding, Finset.coe_map] using same
  · intro s hs
    have hcard := (Finset.mem_powersetCard.1 hs).2
    refine ⟨⟨s.orderEmbOfFin hcard, (s.orderEmbOfFin hcard).strictMono⟩, Finset.mem_univ _, ?_⟩
    exact s.map_orderEmbOfFin_univ hcard
  · intro I _
    simp [embedding,Finset.prod_map]

private theorem characteristicRootElementary_eq_sum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (A : H →ₗ[ℂ] H) :
    Specifications.characteristicRootElementary k A =
      ∑ I : {f : Fin k → Fin (Module.finrank ℂ H) // StrictMono f},
        ∏ j, complexEigenvalues A (I.val j) := by
  rw [Specifications.characteristicRootElementary, ← complexEigenvalues_multiset]
  exact esymm_eq_sum_strict k (complexEigenvalues A)

theorem exteriorPowerTraceRoots_iff_trace :
    Specifications.exteriorPowerTraceRoots.{u} ↔ Specifications.exteriorPowerTrace.{u} := by
  constructor
  · intro h H _ _ _ k hk A
    exact (h H k hk A).trans (characteristicRootElementary_eq_sum k A)
  · intro h H _ _ _ k hk A
    exact (h H k hk A).trans (characteristicRootElementary_eq_sum k A).symm

theorem exteriorPowerTraceRoots : Specifications.exteriorPowerTraceRoots.{u} :=
  exteriorPowerTraceRoots_iff_trace.2 (by
    intro H _ _ _ k _ A
    exact PiTensorProduct.trace_exteriorTensorMap_eq_sum_eigenvalue_products k A)

end NumStability.OperatorTheory
