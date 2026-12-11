import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianGramSchmidtCoordinateSampler.Signature
import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianGramSchmidtAnalyticForm.Contract

/-!
# Proof of the coordinate form of the Gaussian Gram–Schmidt sampler

The coordinate sampler agrees with the matrix-level Gram–Schmidt sampler and the coordinate
Gram–Schmidt factor agrees with the normalized one, so the statement is equivalent to
`GaussianGramSchmidtAnalyticForm.Statement`. The event probabilities equal Haar measures
because the output has the Haar law, and they are invariant under left translation because
the Haar measure is.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

universe u

namespace NumStability.HDP.Contract.GaussianGramSchmidtCoordinateSampler

open NumStability.HDP.Geometry.SpecialOrthogonal
open GaussianQR (coordinateFactor_eq_Q coordinateSample_eq_sample rawQ_eq_normalized
  residual_sum_sq_pos_of_independentColumns)

attribute [local instance] squareMatrixMeasurableSpace specialOrthogonalMeasurableSpace specialOrthogonalBorelSpace

/-- The coordinate statement is equivalent to `GaussianGramSchmidtAnalyticForm.Statement`;
the clauses on event probabilities follow from equality of the output law with the Haar
measure. -/
theorem statement_equivalence : Statement.{u} ↔ GaussianGramSchmidtAnalyticForm.Statement.{u} := by
  unfold Statement GaussianGramSchmidtAnalyticForm.Statement
    GaussianGramSchmidtOrientation.Statement
  simp only [coordinateSample_eq_sample, coordinateFactor_eq_Q, ← rawQ_eq_normalized]
  constructor
  · intro h n hn
    obtain ⟨hM, hSO, hFallback, hRaw, hDetOne, hDetOther, hProb, hInvariant, hMap, hLaw⟩ := h n hn
    refine ⟨hM, hSO, hFallback, fun A hA => (hRaw A hA).1, hDetOne, hDetOther,
      hProb, hInvariant, hMap, ?_⟩
    intro Ω _ P _ G hG hInput
    exact (hLaw P G hG hInput).1
  · intro h n hn
    obtain ⟨hM, hSO, hFallback, hRaw, hDetOne, hDetOther, hProb, hInvariant, hMap, hLaw⟩ := h n hn
    refine ⟨hM, hSO, hFallback,
      fun A hA => ⟨hRaw A hA, residual_sum_sq_pos_of_independentColumns hA⟩, hDetOne, hDetOther,
      hProb, hInvariant, hMap, ?_⟩
    intro Ω _ P _ G hG hInput
    have hOutput := hLaw P G hG hInput
    refine ⟨hOutput, ?_⟩
    have hEvent (B : Set (Frobenius.SpecialOrthogonal n)) (hB : MeasurableSet B) :
        P ((fun ω => GaussianQR.sample n hn (G ω)) ⁻¹' B) = Frobenius.probabilityHaar n B := by
      rw [← Measure.map_apply_of_aemeasurable hOutput.aemeasurable hB, hOutput.map_eq]
    intro B hB
    refine ⟨hEvent B hB, ?_⟩
    intro S
    rw [hEvent _ (Frobenius.left_image_measurable n B hB S), hEvent B hB]
    let := hInvariant
    rw [Set.image_mul_left]
    exact measure_preimage_mul (Frobenius.probabilityHaar n) S⁻¹ B

/-- The coordinate Gram–Schmidt sampler sends the standard Gaussian matrix law to the
normalized Haar probability on `SO(n)`. -/
theorem contract : Statement.{u} :=
  statement_equivalence.mpr GaussianGramSchmidtAnalyticForm.contract

end NumStability.HDP.Contract.GaussianGramSchmidtCoordinateSampler
