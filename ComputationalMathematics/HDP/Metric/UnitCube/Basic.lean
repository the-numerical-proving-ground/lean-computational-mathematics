import ComputationalMathematics.Analysis.InnerProductSpace.CoordinateMaps
import Mathlib.Tactic

/-!
# Euclidean unit cube and nonexpansive clipping

The intrinsic closed cube and its fixed clipping map are defined in all finite
dimensions. Clipping fixes the cube and preserves Lipschitz constants.
-/
noncomputable section
open Set
open scoped NNReal
namespace NumStability.HDP.Metric.UnitCube

/-- Clipping a real number to the closed unit interval is nonexpansive. -/
lemma lipschitzWith_unitClip : LipschitzWith 1 (fun x : ℝ => max 0 (min 1 x)) := by
  have hmin : LipschitzWith 1 (fun x : ℝ => min 1 x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one, one_mul, dist_prod_same_left] using
      lipschitzWith_min.dist_le_mul (1, x) (1, y)
  have hmax : LipschitzWith 1 (fun x : ℝ => max 0 x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one, one_mul, dist_prod_same_left] using
      lipschitzWith_max.dist_le_mul (0, x) (0, y)
  simpa only [one_mul] using! hmax.comp hmin

/-- Coordinate clipping is nonexpansive in Euclidean distance. -/
lemma lipschitzWith_unitClip_coordinates (n : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) =>
      WithLp.toLp 2 (fun i => max 0 (min 1 (x i)))) :=
  lipschitzWith_one_euclidean_coordinates (fun _ => fun x => max 0 (min 1 x))
    (fun _ => lipschitzWith_unitClip)

/-- The closed unit cube with its restricted Euclidean metric. -/
abbrev Cube (n : ℕ) := {x : EuclideanSpace ℝ (Fin n) // ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The fixed coordinatewise clipping map into the intrinsic closed cube. -/
def clip {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Cube n :=
  ⟨WithLp.toLp 2 (fun i => max 0 (min 1 (x i))), by
    intro i
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

/-- The intrinsic cube-valued clipping map is nonexpansive. -/
lemma lipschitzWith_clip (n : ℕ) : LipschitzWith 1 (@clip n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (lipschitzWith_unitClip_coordinates n).dist_le_mul x y

/-- Clipping fixes every point already in the closed cube. -/
lemma coe_clip_eq_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : (clip x : EuclideanSpace ℝ (Fin n)) = x := by
  ext i
  change max 0 (min 1 (x i)) = x i
  rw [min_eq_right (hx i).2, max_eq_right (hx i).1]

end NumStability.HDP.Metric.UnitCube
