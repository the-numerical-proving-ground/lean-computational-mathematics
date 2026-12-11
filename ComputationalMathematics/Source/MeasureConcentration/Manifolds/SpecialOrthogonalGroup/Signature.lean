import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusDefs
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The special orthogonal group and its Haar probability

For every `n ≥ 1`, including `n = 1`: a real matrix lies in `SO(n)` exactly when `AᵀA = 1` and
`det A = 1`; the group operations of `SO(n)` are matrix multiplication, the identity matrix
and transposition; the Frobenius distance is `(∑ᵢⱼ (Aᵢⱼ - Bᵢⱼ)²)^{1/2}`; left translates of
Borel sets are Borel; and there is a unique probability measure on `SO(n)` invariant under
every left translation. No sampling construction is involved.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace NumStability.HDP.Contract.SpecialOrthogonalGroup
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius

/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n

/-- The left translate `T E = {T A | A ∈ E}` of a set `E`. -/
def leftTranslate {n : ℕ} (T : SpecialOrthogonal n)
    (E : Set (SpecialOrthogonal n)) : Set (SpecialOrthogonal n) :=
  (fun A : SpecialOrthogonal n => T * A) '' E

/-- For every `n ≥ 1`: the matrix description of `SO(n)` and its group operations, the
formula for the Frobenius distance, measurability of left translates, and existence and
uniqueness of a left-invariant probability. -/
def specialOrthogonalGroupStatement : Prop :=
  ∀ (n : ℕ), 0 < n →
    (∀ A : Matrix (Fin n) (Fin n) ℝ,
      A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ↔
        A.transpose * A = 1 ∧ A.det = 1) ∧
    (∀ A B : SpecialOrthogonal n, (A * B).val = A.val * B.val) ∧
    (1 : SpecialOrthogonal n).val = (1 : Matrix (Fin n) (Fin n) ℝ) ∧
    (∀ A : SpecialOrthogonal n, (A⁻¹ : SpecialOrthogonal n).val = A.val.transpose) ∧
    (∀ A B : SpecialOrthogonal n,
      frobeniusDistance n A B =
        Real.sqrt (∑ ij : Fin n × Fin n, (A.val ij.1 ij.2 - B.val ij.1 ij.2) ^ 2)) ∧
    (∀ E : Set (SpecialOrthogonal n), MeasurableSet E →
      ∀ T : SpecialOrthogonal n, MeasurableSet (leftTranslate T E)) ∧
    ∃! P : Measure (SpecialOrthogonal n),
      IsProbabilityMeasure P ∧
        ∀ E : Set (SpecialOrthogonal n), MeasurableSet E →
          ∀ T : SpecialOrthogonal n, P (leftTranslate T E) = P E

end NumStability.HDP.Contract.SpecialOrthogonalGroup
