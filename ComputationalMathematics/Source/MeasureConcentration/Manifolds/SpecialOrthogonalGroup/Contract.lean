import ComputationalMathematics.Source.MeasureConcentration.Manifolds.SpecialOrthogonalGroup.Signature
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.HaarProbability

/-!
# The special orthogonal group and its Haar probability: proof

The matrix description, the Frobenius distance formula, measurability of left translates and
the unique left-invariant probability all come from
`NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius`, for every `n ≥ 1`.
-/

noncomputable section
namespace NumStability.HDP.Contract.SpecialOrthogonalGroup
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius

/-- The special orthogonal group and its Haar probability in every positive dimension. -/
theorem special_orthogonal_group : specialOrthogonalGroupStatement := by
  intro n _hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    exact Matrix.mem_specialOrthogonalGroup_iff.trans
      (and_congr_left fun _ => Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ)
  · intro A B
    rfl
  · rfl
  · intro A
    exact inverse_val n A
  · intro A B
    exact frobeniusDistance_eq n A B
  · intro E hE T
    simpa only [leftTranslate] using left_image_measurable n E hE T
  · simpa only [leftTranslate] using existsUnique_invariant_probability n

end NumStability.HDP.Contract.SpecialOrthogonalGroup
