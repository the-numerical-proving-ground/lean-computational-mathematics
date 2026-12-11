import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.HaarProbability
import Mathlib.MeasureTheory.Group.Integral

/-!
# Translation invariance of the actual normalized Haar law

Right invariance follows from compact Haar uniqueness and probability
normalization. Both left and right group actions consequently preserve the
existing Frobenius Borel Haar measure and its real integral in every
natural dimension, including zero.
-/
noncomputable section
namespace NumStability.HDP.Geometry.SpecialOrthogonal.HaarTranslations
open MeasureTheory
open Frobenius
/-- The Borel σ-algebra of the Frobenius metric on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩

/-- Compact Haar probability is right invariant as well as left invariant. -/
theorem probabilityHaar_rightInvariant (n : ℕ) :
    Measure.IsMulRightInvariant (probabilityHaar n) := by
  let P := probabilityHaar n
  have : IsProbabilityMeasure P := probabilityHaar_isProbability n
  have : Measure.IsMulLeftInvariant P := probabilityHaar_leftInvariant n
  have : Measure.IsHaarMeasure P := by unfold P probabilityHaar; infer_instance
  constructor
  intro T
  let Q := Measure.map (fun A : SpecialOrthogonal n => A * T) P
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have : Measure.IsMulLeftInvariant Q := by unfold Q; infer_instance
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace Q P
  have hmass := congrArg (fun μ : Measure (SpecialOrthogonal n) => μ Set.univ) h
  simp only [smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hmass
  change Q = P
  ext E _
  have hE := congrArg (fun μ : Measure (SpecialOrthogonal n) => μ E) h
  simpa only [smul_apply, ENNReal.smul_def, smul_eq_mul, ← hmass, one_mul] using hE

theorem probabilityHaar_measurePreserving_left (n : ℕ) (T : SpecialOrthogonal n) :
    MeasurePreserving (fun A : SpecialOrthogonal n => T * A) (probabilityHaar n) (probabilityHaar n) := by
  have := probabilityHaar_leftInvariant n
  exact measurePreserving_mul_left (probabilityHaar n) T

theorem probabilityHaar_measurePreserving_right (n : ℕ) (T : SpecialOrthogonal n) :
    MeasurePreserving (fun A : SpecialOrthogonal n => A * T) (probabilityHaar n) (probabilityHaar n) := by
  have := probabilityHaar_rightInvariant n
  exact measurePreserving_mul_right (probabilityHaar n) T

theorem integral_left_translate (n : ℕ) (T : SpecialOrthogonal n) (f : SpecialOrthogonal n → ℝ) :
    (∫ A, f (T * A) ∂probabilityHaar n) = ∫ A, f A ∂probabilityHaar n := by
  have := probabilityHaar_leftInvariant n
  exact integral_mul_left_eq_self f T

theorem integral_right_translate (n : ℕ) (T : SpecialOrthogonal n) (f : SpecialOrthogonal n → ℝ) :
    (∫ A, f (A * T) ∂probabilityHaar n) = ∫ A, f A ∂probabilityHaar n := by
  have := probabilityHaar_rightInvariant n
  exact integral_mul_right_eq_self f T

end NumStability.HDP.Geometry.SpecialOrthogonal.HaarTranslations
