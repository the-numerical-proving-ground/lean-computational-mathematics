import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.GaussianQRCoordinates

/-!
# Gaussian Gram–Schmidt sampler of `SO(n)` in coordinates

The sampler `coordinateSample n hn` sends a real `n × n` matrix to `SO(n)`. If the columns are
linearly independent, it applies the Gram–Schmidt residual recurrence to the matrix entries
and normalizes the residuals, whose squared norms are then positive; if the columns are
dependent, it returns the identity; if the resulting orthogonal matrix has determinant
different from one, it is multiplied on the right by a fixed reflection of the first
coordinate.

For every positive dimension the sampler is measurable, takes values in `SO(n)`, and sends the
standard Gaussian matrix law to the normalized Haar probability on `SO(n)`, where `SO(n)`
carries the Borel structure of the Frobenius norm. For every measurable Gaussian random matrix
on any probability space, the output has this Haar law, the probability that it lies in a
Borel set equals the Haar measure of that set, and these probabilities are unchanged when the
set is translated on the left by an element of `SO(n)`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

universe u

namespace NumStability.HDP.Contract.GaussianGramSchmidtCoordinateSampler

open NumStability.GramSchmidtCoordinates (normalized residual)
open NumStability.HDP.Matrix.GaussianQR (Mat IndependentColumns)
open NumStability.HDP.Geometry.SpecialOrthogonal
open GaussianQR (coordinateFactor coordinateSample)

/-- The product σ-algebra on real `n × n` matrices. -/
local instance squareMatrixMeasurableSpace (n : ℕ) : MeasurableSpace (Mat n) :=
  MeasurableSpace.pi
/-- The Borel σ-algebra of the Frobenius norm on `SO(n)`. -/
local instance specialOrthogonalMeasurableSpace (n : ℕ) :
    MeasurableSpace (Frobenius.SpecialOrthogonal n) := Frobenius.frobeniusBorel n
/-- `SO(n)` with the Frobenius-norm σ-algebra is a Borel space. -/
local instance specialOrthogonalBorelSpace (n : ℕ) : BorelSpace (Frobenius.SpecialOrthogonal n) :=
  ⟨Frobenius.frobeniusBorel_eq n⟩

/-- Measurability of the coordinate Gram–Schmidt sampler, values in `SO(n)`, its explicit form
on dependent and independent inputs (with positive residual norms) and in the two determinant
cases, the Haar law of the image of the Gaussian matrix law, and, for every Gaussian random
matrix, the Haar law of the output and left invariance of its event probabilities. -/
def Statement : Prop :=
  ∀ (n : ℕ) (hn : 0 < n),
    Measurable (coordinateSample n hn) ∧
    (∀ A : Mat n,
      (coordinateSample n hn A).val ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (coordinateSample n hn A).val.det = 1) ∧
    (∀ A : Mat n, ¬IndependentColumns A → coordinateSample n hn A = 1) ∧
    (∀ A : Mat n, IndependentColumns A →
      coordinateFactor A = normalized A ∧ ∀ j, 0 < ∑ i, residual A j i ^ 2) ∧
    (∀ A : Mat n, (coordinateFactor A).det = 1 →
      (coordinateSample n hn A).val = coordinateFactor A) ∧
    (∀ A : Mat n, (coordinateFactor A).det ≠ 1 →
      (coordinateSample n hn A).val = coordinateFactor A * Frobenius.reflectionMatrix n hn) ∧
    IsProbabilityMeasure (Frobenius.probabilityHaar n) ∧
    Measure.IsMulLeftInvariant (Frobenius.probabilityHaar n) ∧
    (NumStability.HDP.Matrix.Gaussian.law n n).map (coordinateSample n hn) =
      Frobenius.probabilityHaar n ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : Ω → Mat n), Measurable G →
      HasLaw G (NumStability.HDP.Matrix.Gaussian.law n n) P →
      let output := fun ω => coordinateSample n hn (G ω)
      HasLaw output (Frobenius.probabilityHaar n) P ∧
        ∀ (B : Set (Frobenius.SpecialOrthogonal n)), MeasurableSet B →
          P (output ⁻¹' B) = Frobenius.probabilityHaar n B ∧
          ∀ S : Frobenius.SpecialOrthogonal n,
            P (output ⁻¹' ((fun U => S * U) '' B)) = P (output ⁻¹' B)

end NumStability.HDP.Contract.GaussianGramSchmidtCoordinateSampler
