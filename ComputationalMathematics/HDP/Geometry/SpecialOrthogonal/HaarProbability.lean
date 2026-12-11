import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusGeometry
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar probability on special orthogonal groups

Use the named Frobenius Borel sigma-algebra. Compactness gives an actual Haar
probability, normalized on the whole group. Every Borel probability invariant
under all left translations equals this law, including in dimensions zero and
one. No sampling recipe or concentration hypothesis enters the construction.
-/

noncomputable section
namespace NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius

/-- The Borel σ-algebra of the Frobenius metric on special orthogonal matrices. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n

local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩

/-- The whole compact group, with nonempty interior, as a Haar normalizing set. -/
def fullGroupCompact (n : ℕ) : TopologicalSpace.PositiveCompacts (SpecialOrthogonal n) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Haar probability normalized on the whole special orthogonal group. -/
def probabilityHaar (n : ℕ) : MeasureTheory.Measure (SpecialOrthogonal n) :=
  MeasureTheory.Measure.haarMeasure (fullGroupCompact n)

/-- Normalization assigns total mass one. -/
theorem probabilityHaar_isProbability (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (probabilityHaar n) := by
  constructor
  exact MeasureTheory.Measure.haarMeasure_self (K₀ := fullGroupCompact n)

/-- The normalized Haar law is left invariant. -/
theorem probabilityHaar_leftInvariant (n : ℕ) :
    MeasureTheory.Measure.IsMulLeftInvariant (probabilityHaar n) := by
  unfold probabilityHaar
  infer_instance

open MeasureTheory

/-- Left translation preserves the named Frobenius Borel sigma-algebra. -/
theorem left_image_measurable (n : ℕ) (E : Set (SpecialOrthogonal n))
    (hE : MeasurableSet E) (T : SpecialOrthogonal n) :
    MeasurableSet ((fun A : SpecialOrthogonal n => T * A) '' E) := by
  rw [Set.image_mul_left]
  exact hE.preimage (measurable_const_mul T⁻¹)

/-- There is exactly one Borel probability invariant under every left translation. -/
theorem existsUnique_invariant_probability (n : ℕ) :
    ∃! P : Measure (SpecialOrthogonal n), IsProbabilityMeasure P ∧
      ∀ E : Set (SpecialOrthogonal n), MeasurableSet E →
        ∀ T : SpecialOrthogonal n, P ((fun A => T * A) '' E) = P E := by
  let P := probabilityHaar n
  have : IsProbabilityMeasure P := probabilityHaar_isProbability n
  have : Measure.IsMulLeftInvariant P := probabilityHaar_leftInvariant n
  have : Measure.IsHaarMeasure P := by unfold P probabilityHaar; infer_instance
  refine ⟨P, ⟨inferInstance, ?_⟩, ?_⟩
  · intro E _ T
    rw [Set.image_mul_left]
    exact measure_preimage_mul P T⁻¹ E
  · intro Q hQ
    have : IsProbabilityMeasure Q := hQ.1
    have : Measure.IsMulLeftInvariant Q := by
      apply (forall_measure_preimage_mul_iff Q).mp
      intro T E hE
      simpa only [Set.image_mul_left, inv_inv] using hQ.2 E hE T⁻¹
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace Q P
    have hmass := congrArg (fun μ : Measure (SpecialOrthogonal n) => μ Set.univ) h
    simp only [smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hmass
    ext E _
    have hE := congrArg (fun μ : Measure (SpecialOrthogonal n) => μ E) h
    simpa only [smul_apply, ENNReal.smul_def, smul_eq_mul, ← hmass, one_mul] using hE

end NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
