/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pi

/-!
# Strictly increasing tuples and finite subsets

A strictly increasing tuple is the ordered listing of its finite range. The
explicit equivalence with fixed-size subsets preserves every entry and gives
the binomial count for all tuple lengths and finite label sets, including the
empty tuple and lengths exceeding the number of labels.
-/

set_option autoImplicit false
noncomputable section
namespace Tuple

/-- A strict tuple and its sorted finite range are the same indexing data. -/
def strictMonoEquivPowersetCard (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) :
    {f : Fin k → α // StrictMono f} ≃ ↥((Finset.univ : Finset α).powersetCard k) := by
  classical
  refine
    { toFun := fun f => ⟨Finset.univ.image f.1,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ f.2.injective, Finset.card_fin]⟩⟩
      invFun := fun s => ⟨s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2,
        (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2).strictMono⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    exact (Finset.orderEmbOfFin_unique
      (by rw [Finset.card_image_of_injective _ f.2.injective, Finset.card_fin])
      (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩) f.2).symm
  · intro s
    apply Subtype.ext
    exact Finset.image_orderEmbOfFin_univ s.1 (Finset.mem_powersetCard.mp s.2).2

/-- The binomial coefficient counts strictly increasing tuples, with no dimension restrictions. -/
theorem card_strictMono_tuples (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) :
    Fintype.card {f : Fin k → α // StrictMono f} = (Fintype.card α).choose k := by
  rw [Fintype.card_congr (strictMonoEquivPowersetCard α k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]
end Tuple
