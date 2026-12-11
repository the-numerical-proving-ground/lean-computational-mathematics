import ComputationalMathematics.HDP.Metric.RoundedSparseEncoder
import Mathlib.Data.Fintype.Powerset

/-!
# Actual canonical sparse families and the finite encoding count

The source point set is the actual finite union of zero, coordinate anchors
and the ordered sparse-vector data. Repetition is allowed in the labels and
the actual set has cardinality at most 1+Delta+Q. An arbitrary distortion map
on that set yields the actual code constructed by RoundedSparseEncoder.

If every support tuple embeds, choosing those genuine codes gives an injection
and a binomial cardinal inequality. Its contrapositive produces a genuinely
nonembeddable canonical finite family from an explicit scalar count gap.
Exact-N padding, one hard set before all target dimensions, ambient reduction
and the full scalar JL estimate are separate obligations.
-/

noncomputable section
set_option autoImplicit false

namespace NumStability.HDP.Metric.CanonicalSparseFamily

open FloorSignalDecode SparseVectorSignal RoundedCodeSpace RoundedSparseEncoder

/-- The actual finite source set; ordered data labels may repeat. -/
def canonicalPoints {Δ Q : ℕ} (S : Fin Q → Finset (Fin Δ)) :
    Finset (EuclideanSpace ℝ (Fin Δ)) := by
  classical
  exact ({0} ∪ Finset.univ.image (fun j : Fin Δ => EuclideanSpace.single j (1 : ℝ))) ∪
    Finset.univ.image (fun i => sparseVector (S i))

/-- Repeated sparse points are counted as actual distinct points only once. -/
theorem canonicalPoints_card_le {Δ Q : ℕ} (S : Fin Q → Finset (Fin Δ)) :
    (canonicalPoints S).card ≤ 1 + Δ + Q := by
  classical
  have hx : (Finset.univ.image (fun j : Fin Δ => EuclideanSpace.single j (1 : ℝ))).card ≤ Δ := by
    exact (Finset.card_image_le).trans_eq (Finset.card_univ.trans (Fintype.card_fin Δ))
  have hy : (Finset.univ.image (fun i : Fin Q => sparseVector (S i))).card ≤ Q := by
    exact (Finset.card_image_le).trans_eq (Finset.card_univ.trans (Fintype.card_fin Q))
  calc
    (canonicalPoints S).card ≤
        ({0} ∪ Finset.univ.image (fun j : Fin Δ => EuclideanSpace.single j (1 : ℝ))).card +
          (Finset.univ.image (fun i : Fin Q => sparseVector (S i))).card := Finset.card_union_le _ _
    _ ≤ (({0} : Finset (EuclideanSpace ℝ (Fin Δ))).card +
        (Finset.univ.image (fun j : Fin Δ => EuclideanSpace.single j (1 : ℝ))).card) +
          (Finset.univ.image (fun i : Fin Q => sparseVector (S i))).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + Δ + Q := by
      simpa only [Finset.card_singleton] using (Nat.add_le_add (Nat.add_le_add_left hx 1) hy)

/-- No geometric source-profile hypothesis remains: the actual zero,
coordinate and sparse points supply all witnesses for the genuine encoder. -/
theorem exists_code_for_canonical_points {m Δ Q : ℕ}
    (η : ℝ) (hη : 0 < η) (hη32 : η ≤ 1 / 32)
    (S : Fin Q → Finset (Fin Δ)) (hcard : ∀ i, (S i).card = sparseSize η)
    (f : canonicalPoints S → EuclideanSpace ℝ (Fin m))
    (hDist : ∀ p q : canonicalPoints S,
      (1 - η) * ‖(p : EuclideanSpace ℝ (Fin Δ)) - (q : EuclideanSpace ℝ (Fin Δ))‖ ^ 2 ≤
        ‖f p - f q‖ ^ 2 ∧
      ‖f p - f q‖ ^ 2 ≤ (1 + η) *
        ‖(p : EuclideanSpace ℝ (Fin Δ)) - (q : EuclideanSpace ℝ (Fin Δ))‖ ^ 2) :
    ∃ c : CodeSpace m Δ Q η hη, decodeCode hη c = S := by
  classical
  let b : canonicalPoints S := ⟨0, by simp [canonicalPoints]⟩
  let x (j : Fin Δ) : canonicalPoints S := ⟨EuclideanSpace.single j 1, by
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  let y (i : Fin Q) : canonicalPoints S := ⟨sparseVector (S i), by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  exact exists_code_decoding_canonical_sparse η hη hη32 S hcard (canonicalPoints S) f hDist
    b x y rfl (fun _ => rfl) (fun _ => rfl)

/-- The actual finite type of ordered floored-size supports. -/
abbrev SupportTuples (Δ Q : ℕ) (η : ℝ) :=
  Fin Q → {S : Finset (Fin Δ) // S.card = sparseSize η}

/-- Embeddability of every actual canonical family forces the quantitative
binomial count through a constructed injection, not a supplied encoder. -/
theorem canonical_support_count_le (m Δ Q : ℕ)
    (η : ℝ) (hη : 0 < η) (hη32 : η ≤ 1 / 32)
    (hAllEmbeddings : ∀ S : SupportTuples Δ Q η,
      ∃ f : canonicalPoints (fun i => (S i).val) → EuclideanSpace ℝ (Fin m),
        ∀ p q : canonicalPoints (fun i => (S i).val),
          (1 - η) * ‖(p : EuclideanSpace ℝ (Fin Δ)) - (q : EuclideanSpace ℝ (Fin Δ))‖ ^ 2 ≤
            ‖f p - f q‖ ^ 2 ∧
          ‖f p - f q‖ ^ 2 ≤ (1 + η) *
            ‖(p : EuclideanSpace ℝ (Fin Δ)) - (q : EuclideanSpace ℝ (Fin Δ))‖ ^ 2) :
    ((Δ.choose (sparseSize η)) ^ Q : ℝ) ≤
      (1 + 4 / η) ^ (m * Δ) * (65 : ℝ) ^ (m * Q) := by
  classical
  have hCodes (S : SupportTuples Δ Q η) :
      ∃ c : CodeSpace m Δ Q η hη, decodeCode hη c = fun i => (S i).val := by
    obtain ⟨f, hf⟩ := hAllEmbeddings S
    exact exists_code_for_canonical_points η hη hη32 (fun i => (S i).val)
      (fun i => (S i).property) f hf
  choose C hC using hCodes
  have hinj : Function.Injective C := by
    intro S R hcode
    have hvalues : (fun i => (S i).val) = fun i => (R i).val :=
      (hC S).symm.trans ((congrArg (decodeCode hη) hcode).trans (hC R))
    funext i
    apply Subtype.ext
    exact congrFun hvalues i
  have hCard := Fintype.card_le_of_injective C hinj
  have hDomain : Fintype.card (SupportTuples Δ Q η) = (Δ.choose (sparseSize η)) ^ Q := by
    simp only [SupportTuples, Fintype.card_fun, Fintype.card_finset_len, Fintype.card_fin]
  have hReal : ((Δ.choose (sparseSize η)) ^ Q : ℝ) ≤
      (Fintype.card (CodeSpace m Δ Q η hη) : ℝ) := by
    rw [hDomain] at hCard
    exact_mod_cast hCard
  exact hReal.trans (card_CodeSpace_le m Δ Q η hη)

/-- An explicit scalar gap supplies an actual nonembeddable canonical
family. No embeddability, encoder or decoder profile is a premise. -/
theorem exists_nonembeddable_canonical_family (m Δ Q : ℕ)
    (η : ℝ) (hη : 0 < η) (hη32 : η ≤ 1 / 32)
    (hCount : (1 + 4 / η) ^ (m * Δ) * (65 : ℝ) ^ (m * Q) <
      ((Δ.choose (sparseSize η)) ^ Q : ℝ)) :
    ∃ S : SupportTuples Δ Q η,
      ∀ f : canonicalPoints (fun i => (S i).val) → EuclideanSpace ℝ (Fin m),
        ¬ (∀ p q : canonicalPoints (fun i => (S i).val),
          (1 - η) * ‖(p : EuclideanSpace ℝ (Fin Δ)) - (q : EuclideanSpace ℝ (Fin Δ))‖ ^ 2 ≤
            ‖f p - f q‖ ^ 2 ∧
          ‖f p - f q‖ ^ 2 ≤ (1 + η) *
            ‖(p : EuclideanSpace ℝ (Fin Δ)) - (q : EuclideanSpace ℝ (Fin Δ))‖ ^ 2) := by
  classical
  by_contra h
  push Not at h
  exact (not_le_of_gt hCount) (canonical_support_count_le m Δ Q η hη hη32 h)

end NumStability.HDP.Metric.CanonicalSparseFamily
