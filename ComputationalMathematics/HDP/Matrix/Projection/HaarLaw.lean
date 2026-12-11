import ComputationalMathematics.Analysis.InnerProductSpace.RealProjectionMatrices
import ComputationalMathematics.Analysis.TestMatrices.Orthogonal.OrthogonalHaar
import Mathlib.Tactic

/-!
# Haar laws of orthogonal projection matrices

Canonical projection matrix probability law, conjugation invariance and basis independence.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open NumStability.EuclideanProjection NumStability.RealProjection

namespace NumStability.HDP.Matrix.Projection

/-- The canonical probability law is the actual Haar pushforward, not an
uninterpreted uniform-subspace certificate. -/
def haarProjectionLaw {n : ℕ} (I : Finset (Fin n)) :
    Measure (Matrix (Fin n) (Fin n) ℝ) :=
  Measure.map (conjugatedCoordinateProjectionMatrix I) (normalizedOrthogonalHaar n)

/-- The Haar pushforward projection law is a probability measure. -/
instance haarProjectionLaw_probability {n : ℕ} (I : Finset (Fin n)) :
    IsProbabilityMeasure (haarProjectionLaw I) := by
  unfold haarProjectionLaw; infer_instance

/-- The genuine Haar projection law is rotation invariant. -/
lemma haarProjectionLaw_invariant {n : ℕ} (I : Finset (Fin n)) (V : RealOrthogonalGroup n) :
    Measure.map (fun P : Matrix (Fin n) (Fin n) ℝ =>
      (V : Matrix (Fin n) (Fin n) ℝ).transpose * P * V) (haarProjectionLaw I) =
        haarProjectionLaw I := by
  have hc : Measurable (fun P : Matrix (Fin n) (Fin n) ℝ =>
      (V : Matrix (Fin n) (Fin n) ℝ).transpose * P * V) := by fun_prop
  rw [haarProjectionLaw, Measure.map_map hc (continuous_conjugatedCoordinateProjectionMatrix I).measurable]
  have hcomp : (fun P : Matrix (Fin n) (Fin n) ℝ =>
      (V : Matrix (Fin n) (Fin n) ℝ).transpose * P * V) ∘ conjugatedCoordinateProjectionMatrix I =
      conjugatedCoordinateProjectionMatrix I ∘ (fun U => U*V) := by
    funext U
    exact (conjugatedCoordinateProjectionMatrix_mul I U V).symm
  have hR : Measurable (fun U : RealOrthogonalGroup n=>U*V) := by fun_prop
  rw [hcomp, ← Measure.map_map (continuous_conjugatedCoordinateProjectionMatrix I).measurable hR,
    MeasureTheory.map_mul_right_eq_self]

/-- Changing the deterministic orthonormal basis before drawing Haar rotations
leaves the canonical projection law unchanged. -/
lemma haarProjectionLaw_change_basis {n : ℕ} (I : Finset (Fin n)) (V : RealOrthogonalGroup n) :
    Measure.map (fun U : RealOrthogonalGroup n =>
      (U : Matrix (Fin n) (Fin n) ℝ).transpose *
        ((V : Matrix (Fin n) (Fin n) ℝ).transpose * coordinateProjectionMatrix I * V) * U)
      (normalizedOrthogonalHaar n) = haarProjectionLaw I := by
  have heq : (fun U : RealOrthogonalGroup n =>
      (U : Matrix (Fin n) (Fin n) ℝ).transpose *
        ((V : Matrix (Fin n) (Fin n) ℝ).transpose * coordinateProjectionMatrix I * V) * U) =
        conjugatedCoordinateProjectionMatrix I ∘ (fun U => V*U) := by
    funext U
    dsimp [conjugatedCoordinateProjectionMatrix]
    rw [Matrix.transpose_mul]
    noncomm_ring
  have hL : Measurable (fun U : RealOrthogonalGroup n=>V*U) := by fun_prop
  rw [heq, ← Measure.map_map (continuous_conjugatedCoordinateProjectionMatrix I).measurable hL,
    MeasureTheory.map_mul_left_eq_self]
  rfl

end NumStability.HDP.Matrix.Projection

end
