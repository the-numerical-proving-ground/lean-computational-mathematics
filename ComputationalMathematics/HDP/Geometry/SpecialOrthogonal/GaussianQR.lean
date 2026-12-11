import ComputationalMathematics.HDP.Matrix.GaussianQR
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrientationRepair

/-!
# Gaussian Gram–Schmidt sampling of special-orthogonal Haar probability

Compose the actual total orthogonal Gaussian factor with the fixed measurable
orientation repair. The output is special orthogonal at every matrix, including
dependent inputs, where it is the identity. In every positive dimension,
including one, its complete iid Gaussian pushforward is the existing Borel
special-orthogonal Haar probability. The same full-law statement covers every
Gaussian realization on an arbitrary measurable space.

This module specifies this Gram–Schmidt-and-orientation construction. Its
mathematics does not assert a law for a different matrix sampling algorithm.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory NumStability
namespace NumStability.HDP.Geometry.SpecialOrthogonal.GaussianQR

/-- The product σ-algebra on real square matrices, viewed as functions of their entries. -/
local instance matrixMeasurableSpace (n : ℕ) :
    MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) := MeasurableSpace.pi
/-- The Borel σ-algebra of the Frobenius metric on special orthogonal matrices. -/
local instance soMeasurable (n : ℕ) : MeasurableSpace (Frobenius.SpecialOrthogonal n) :=
  Frobenius.frobeniusBorel n
local instance soBorel (n : ℕ) : BorelSpace (Frobenius.SpecialOrthogonal n) :=
  ⟨Frobenius.frobeniusBorel_eq n⟩

/-- Actual normalized Gram–Schmidt followed by a fixed determinant repair.
The map is defined and special orthogonal for every matrix input. -/
def sample (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Frobenius.SpecialOrthogonal n :=
  Frobenius.orientationRepair n hn
    (NumStability.HDP.Matrix.GaussianQR.Q A)

lemma sample_measurable (n : ℕ) (hn : 0 < n) : Measurable (sample n hn) :=
  (Frobenius.orientationRepair_measurable n hn).comp
    (NumStability.HDP.Matrix.GaussianQR.measurable_Q n)

/-- Orthogonality holds at every outcome, including every rank-defective one. -/
lemma sample_orthogonal (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (sample n hn A).val ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (sample n hn A).property).1

/-- The correction fixes the determinant to one at every outcome. -/
lemma sample_det_one (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (sample n hn A).val.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (sample n hn A).property).2

/-- The same actual identity fallback persists after orientation repair. -/
lemma sample_of_dependentColumns (n : ℕ) (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ¬NumStability.HDP.Matrix.GaussianQR.IndependentColumns A) :
    sample n hn A = 1 := by
  unfold sample
  rw [NumStability.HDP.Matrix.GaussianQR.Q_of_dependentColumns hA]
  apply Subtype.ext
  simp [Frobenius.orientationRepair_val]

/-- Equality of the entire Gaussian pushforward with actual Borel SO(n) Haar
probability, obtained by composing two already identified full laws. -/
theorem map_sample_eq_probabilityHaar (n : ℕ) (hn : 0 < n) :
    (NumStability.HDP.Matrix.Gaussian.law n n).map (sample n hn) =
      Frobenius.probabilityHaar n := by
  calc
    _ = ((NumStability.HDP.Matrix.Gaussian.law n n).map
        NumStability.HDP.Matrix.GaussianQR.Q).map
          (Frobenius.orientationRepair n hn) :=
      (Measure.map_map (Frobenius.orientationRepair_measurable n hn)
        (NumStability.HDP.Matrix.GaussianQR.measurable_Q n)).symm
    _ = Frobenius.probabilityHaar n := by
      rw [NumStability.HDP.Matrix.GaussianQR.map_Q_eq_normalizedOrthogonalHaar,
        Frobenius.orientationRepair_haar]

/-- Every genuine Gaussian realization yields the complete SO Haar law. -/
theorem hasLaw_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : ℕ) (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : HasLaw A (NumStability.HDP.Matrix.Gaussian.law n n) P) :
    HasLaw (fun ω => sample n hn (A ω)) (Frobenius.probabilityHaar n) P := by
  have hs : HasLaw (sample n hn) (Frobenius.probabilityHaar n)
      (NumStability.HDP.Matrix.Gaussian.law n n) :=
    ⟨(sample_measurable n hn).aemeasurable, map_sample_eq_probabilityHaar n hn⟩
  exact hs.fun_comp hA

/-- SO covariance is asserted only where the Gaussian Gram–Schmidt factor is
equivariant, and that set has actual Gaussian probability one. -/
lemma ae_sample_left (n : ℕ) (hn : 0 < n) (S : Frobenius.SpecialOrthogonal n) :
    (fun A : Matrix (Fin n) (Fin n) ℝ =>
      sample n hn ((S.val : Matrix (Fin n) (Fin n) ℝ) * A)) =ᵐ[
        NumStability.HDP.Matrix.Gaussian.law n n]
      (fun A => S * sample n hn A) := by
  filter_upwards [NumStability.HDP.Matrix.GaussianQR.ae_independentColumns n]
    with A hA
  change Frobenius.orientationRepair n hn
      (NumStability.HDP.Matrix.GaussianQR.Q
        (((Frobenius.toO n S : RealOrthogonalGroup n) : Matrix (Fin n) (Fin n) ℝ) * A)) = _
  rw [NumStability.HDP.Matrix.GaussianQR.Q_left_of_independentColumns
      (Frobenius.toO n S) hA, Frobenius.orientationRepair_equivariant]
  rfl

/-- In dimension one the actual SO output is the identity for every matrix,
including zero, as forced by the determinant-one condition. -/
theorem sample_one_dim (A : Matrix (Fin 1) (Fin 1) ℝ) :
    sample 1 (by omega) A = 1 := by
  apply Subtype.ext
  ext i j
  have h := sample_det_one 1 (by omega) A
  rw [Matrix.det_fin_one] at h
  fin_cases i
  fin_cases j
  simpa using h

end NumStability.HDP.Geometry.SpecialOrthogonal.GaussianQR
