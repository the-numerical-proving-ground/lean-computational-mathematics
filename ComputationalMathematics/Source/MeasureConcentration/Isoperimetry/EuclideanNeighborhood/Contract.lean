import ComputationalMathematics.Source.MeasureConcentration.Isoperimetry.EuclideanNeighborhood.Signature
import Mathlib.Tactic

/-!
# Proof that Euclidean neighborhoods are Minkowski sums

A point `x` within distance `ε` of `a ∈ A` is `a + ε b` with `b = (x - a) / ε` in the
closed unit ball; conversely `‖ε b‖ = ε ‖b‖ ≤ ε`. The argument covers arbitrary sets
and every radius `ε > 0`.
-/

open scoped BigOperators
namespace NumStability.HDP.Contract

/-- The closed `ε`-neighborhood of a set in `ℝⁿ` is its Minkowski sum with the
closed ball of radius `ε`. -/
theorem euclidean_neighborhood_eq_minkowski_sum : euclideanNeighborhoodMinkowskiSumStatement := by
  intro n A ε hε
  ext x
  constructor
  · rintro ⟨a, ha, hdist⟩
    let b : Fin n → ℝ := fun i => (x i - a i) / ε
    have hsum_nonneg : 0 ≤ ∑ i, (x i - a i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hs : (∑ i, (x i - a i) ^ 2) ≤ ε ^ 2 := by
      have hroot := Real.sqrt_nonneg (∑ i, (x i - a i) ^ 2)
      have hsq := Real.sq_sqrt hsum_nonneg
      nlinarith
    have hsum : (∑ i, (b i) ^ 2) = (∑ i, (x i - a i) ^ 2) / ε ^ 2 := by
      simp only [b, div_pow, Finset.sum_div]
    refine ⟨a, ha, b, ?_, ?_⟩
    · have hb : (∑ i, (b i) ^ 2) ≤ 1 := by
        rw [hsum]
        exact (div_le_one (sq_pos_of_pos hε)).2 hs
      simpa using Real.sqrt_le_sqrt hb
    · intro i
      dsimp [b]
      field_simp
      ring
  · rintro ⟨a, ha, b, hb, hx⟩
    refine ⟨a, ha, ?_⟩
    have hsum : (∑ i, (x i - a i) ^ 2) = ε ^ 2 * (∑ i, (b i) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hx i]
      ring
    rw [hsum, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
    exact mul_le_of_le_one_right hε.le hb

end NumStability.HDP.Contract
