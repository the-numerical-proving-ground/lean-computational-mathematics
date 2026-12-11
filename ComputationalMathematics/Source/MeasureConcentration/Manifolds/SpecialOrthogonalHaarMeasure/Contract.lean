import ComputationalMathematics.Source.MeasureConcentration.Manifolds.SpecialOrthogonalHaarMeasure.Signature
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.HaarProbability

/-!
# Haar probability on `SO(n)`: proof

This is `NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius.existsUnique_invariant_probability`,
with the quantifiers over sets and translations exchanged, in every dimension `n ≥ 1`.
-/

noncomputable section
namespace NumStability.HDP.Contract.SpecialOrthogonalHaarMeasure

/-- The unique left-invariant probability on `SO(n)`, for every `n ≥ 1`. -/
theorem special_orthogonal_haar_measure : Statement := by
  intro n _
  obtain ⟨P, hP, hUnique⟩ :=
    NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius.existsUnique_invariant_probability n
  refine ⟨P, ⟨hP.1, ?_⟩, ?_⟩
  · intro T E hE
    exact hP.2 E hE T
  · intro Q hQ
    exact hUnique Q ⟨hQ.1, fun E hE T => hQ.2 T E hE⟩

end NumStability.HDP.Contract.SpecialOrthogonalHaarMeasure
