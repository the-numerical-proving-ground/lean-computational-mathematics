import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Nonexpansive maps on Euclidean coordinates

A separate nonexpansive map in each coordinate preserves the full Euclidean
distance bound, with no dimension factor.
-/
noncomputable section
open Set
open scoped NNReal
namespace NumStability

/-- Coordinatewise nonexpansive real maps are nonexpansive for the finite Euclidean metric. -/
lemma lipschitzWith_one_euclidean_coordinates {ι : Type*} [Fintype ι]
    (g : ι → ℝ → ℝ) (hg : ∀ i, LipschitzWith 1 (g i)) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ ι => WithLp.toLp 2 (fun i => g i (x i))) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have h := (hg i).dist_le_mul (x i) (y i)
  simp only [NNReal.coe_one, one_mul] at h
  exact pow_le_pow_left₀ dist_nonneg h 2

end NumStability
