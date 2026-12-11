import ComputationalMathematics.HDP.Vector.GaussianDensity
import ComputationalMathematics.HDP.Metric.DistanceLevels

/-!
# Completed Gaussian values of witnessed neighborhoods

Absolute continuity transfers positive distance-level nullity from Euclidean
volume to the canonical Gaussian measure. Every positive-radius witnessed
neighborhood then has a unique completed value, including empty initial sets
and dimension zero. Borel measurability of that neighborhood is not asserted.
-/

noncomputable section
open MeasureTheory Metric Set

namespace NumStability.HDP.Vector.GaussianNeighborhoods

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem gaussian_absolutelyContinuous_volume (n : ℕ) :
    NumStability.standardGaussianEuclideanMeasure n ≪ (volume : Measure (E n)) := by
  rw [NumStability.HDP.Vector.GaussianDensity.euclideanGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- This concerns actual completed values, without a Borel claim or an initial-set convention. -/
theorem gaussian_witnessed_neighborhood_value (n : ℕ) (A : Set (E n))
    (r : ℝ) (hr : 0 < r) :
    NullMeasurableSet (NumStability.HDP.Metric.closedRadiusNeighborhood A r)
        (NumStability.standardGaussianEuclideanMeasure n) ∧
      NumStability.standardGaussianEuclideanMeasure n
          (NumStability.HDP.Metric.closedRadiusNeighborhood A r) =
        NumStability.standardGaussianEuclideanMeasure n {x | ∃ y ∈ A, dist x y < r} := by
  by_cases hne : A.Nonempty
  · have h := NumStability.HDP.Metric.DistanceLevels.witnessed_neighborhood_nullMeasurable_and_measure
        (volume : Measure (E n)) (NumStability.standardGaussianEuclideanMeasure n)
        (gaussian_absolutelyContinuous_volume n) A hne r hr
    have heq : {x : E n | infDist x A < r} = {x | ∃ y ∈ A, dist x y < r} := by
      ext x
      exact infDist_lt_iff hne
    simpa only [heq] using h
  · have hA : A = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst A
    simp [NumStability.HDP.Metric.closedRadiusNeighborhood]

end NumStability.HDP.Vector.GaussianNeighborhoods
