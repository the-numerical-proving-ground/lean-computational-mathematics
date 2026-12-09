import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean Distance Norm Identity specification

Source-correspondence wrapper for the Euclidean metric formula on `ℝⁿ`.
The reusable mathematical producer is Mathlib's `dist_eq_norm`.
-/

namespace NumStability.HDP.Contract

/--  Euclidean
distance on `ℝⁿ` is the Euclidean norm of the difference. -/
theorem euclidean_distance_norm_identity {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y = ‖x - y‖ := by
  exact dist_eq_norm x y

end NumStability.HDP.Contract
