import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianGramSchmidtOrientation.Signature

/-!
# Proof for the Gaussian Gram–Schmidt sampler with orientation fix

Each clause is a property of `GaussianQR.sample`: measurability, orthogonality and unit
determinant of its values, the identity on matrices with dependent columns, agreement of the
orthogonal factor with normalized Gram–Schmidt, the two determinant cases, and the Haar law
of the image of the Gaussian matrix law, which transfers to every Gaussian random matrix.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.GaussianGramSchmidtOrientation
open NumStability.HDP.Geometry.SpecialOrthogonal
attribute [local instance] squareMatrixMeasurableSpace specialOrthogonalMeasurableSpace specialOrthogonalBorelSpace

theorem contract : Statement := by
  intro n hn
  refine ⟨GaussianQR.sample_measurable n hn, ?_, ?_, ?_, ?_, ?_,
    Frobenius.probabilityHaar_isProbability n, Frobenius.probabilityHaar_leftInvariant n,
    GaussianQR.map_sample_eq_probabilityHaar n hn, ?_⟩
  · intro A
    exact ⟨GaussianQR.sample_orthogonal n hn A, GaussianQR.sample_det_one n hn A⟩
  · intro A hA
    exact GaussianQR.sample_of_dependentColumns n hn hA
  · intro A hA
    exact NumStability.HDP.Matrix.GaussianQR.Q_coe_of_independentColumns hA
  · intro A hdet
    simp only [GaussianQR.sample, Frobenius.orientationRepair_val, hdet, ite_true]
  · intro A hdet
    simp only [GaussianQR.sample, Frobenius.orientationRepair_val, hdet, ite_false]
    rfl
  · intro Ω _ P _ G _ hG
    exact GaussianQR.hasLaw_sample n hn hG

end NumStability.HDP.Contract.GaussianGramSchmidtOrientation
