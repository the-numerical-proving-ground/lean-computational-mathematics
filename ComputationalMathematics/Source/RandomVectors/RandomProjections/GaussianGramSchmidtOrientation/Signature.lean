import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.GaussianQR

/-!
# Gaussian Gram–Schmidt sampler of `SO(n)` with orientation fix

The map `GaussianQR.sample n hn` orthonormalizes the columns of a real `n × n` matrix by
Gram–Schmidt, returns the identity when the columns are linearly dependent, and multiplies on
the right by a fixed reflection of the first coordinate when the orthonormalized matrix has
determinant different from one.

For every positive dimension, including `n = 1`, this map is measurable with values in
`SO(n)`; on matrices with independent columns its orthogonal factor is the normalized
Gram–Schmidt matrix; it sends the standard Gaussian matrix law to the normalized Haar
probability on `SO(n)`, a left-invariant probability measure; and it sends every measurable
Gaussian random matrix on any probability space to a random element with this Haar law.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.GaussianGramSchmidtOrientation
open NumStability.HDP.Geometry.SpecialOrthogonal

/-- The product σ-algebra on real `n × n` matrices. -/
local instance squareMatrixMeasurableSpace (n : ℕ) :
    MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) := MeasurableSpace.pi
/-- The Borel σ-algebra of the Frobenius norm on `SO(n)`. -/
local instance specialOrthogonalMeasurableSpace (n : ℕ) :
    MeasurableSpace (Frobenius.SpecialOrthogonal n) := Frobenius.frobeniusBorel n
/-- `SO(n)` with the Frobenius-norm σ-algebra is a Borel space. -/
local instance specialOrthogonalBorelSpace (n : ℕ) : BorelSpace (Frobenius.SpecialOrthogonal n) :=
  ⟨Frobenius.frobeniusBorel_eq n⟩

/-- Normalized Gram–Schmidt followed by the fixed reflection when the determinant is not one,
with the identity on matrices with dependent columns, is a measurable map into `SO(n)` that
sends the standard Gaussian matrix law, and every Gaussian random matrix, to the normalized
Haar law. -/
def Statement : Prop :=
  ∀ (n : ℕ) (hn : 0 < n),
    Measurable (GaussianQR.sample n hn) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ,
      (GaussianQR.sample n hn A).val ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (GaussianQR.sample n hn A).val.det = 1) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ,
      ¬NumStability.HDP.Matrix.GaussianQR.IndependentColumns A →
        GaussianQR.sample n hn A = 1) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ,
      NumStability.HDP.Matrix.GaussianQR.IndependentColumns A →
        (NumStability.HDP.Matrix.GaussianQR.Q A : Matrix (Fin n) (Fin n) ℝ) =
          NumStability.HDP.Matrix.GaussianQR.rawQ A) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ,
      (NumStability.HDP.Matrix.GaussianQR.Q A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
        (GaussianQR.sample n hn A).val =
          (NumStability.HDP.Matrix.GaussianQR.Q A : Matrix (Fin n) (Fin n) ℝ)) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ,
      (NumStability.HDP.Matrix.GaussianQR.Q A : Matrix (Fin n) (Fin n) ℝ).det ≠ 1 →
        (GaussianQR.sample n hn A).val =
          (NumStability.HDP.Matrix.GaussianQR.Q A : Matrix (Fin n) (Fin n) ℝ) *
            Frobenius.reflectionMatrix n hn) ∧
    IsProbabilityMeasure (Frobenius.probabilityHaar n) ∧
    Measure.IsMulLeftInvariant (Frobenius.probabilityHaar n) ∧
    (NumStability.HDP.Matrix.Gaussian.law n n).map (GaussianQR.sample n hn) =
      Frobenius.probabilityHaar n ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : Ω → Matrix (Fin n) (Fin n) ℝ), Measurable G →
      HasLaw G (NumStability.HDP.Matrix.Gaussian.law n n) P →
      HasLaw (fun ω => GaussianQR.sample n hn (G ω)) (Frobenius.probabilityHaar n) P

end NumStability.HDP.Contract.GaussianGramSchmidtOrientation
