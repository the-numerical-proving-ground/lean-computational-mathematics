import ComputationalMathematics.Source.Optimization.Projection.ParabolicCapProjectionTarget

/-!
# Distance minimization over a parabolic cap
-/

namespace ComputationalMathematics.Source.Optimization.Problems

/-- The upper intersection of the parabola and the cap line is a closest
feasible point to a center at the same height and farther to the right. -/
theorem parabolicCap_upperEndpoint_minimizes_sqDistance
    (upper center : ℝ) (hupper : 0 ≤ upper) (hcenter : upper ≤ center) :
    let cap : Set (ℝ × ℝ) := {p | p.1 ^ 2 ≤ p.2 ∧ p.1 + p.2 ≤ upper + upper ^ 2}
    (upper, upper ^ 2) ∈ cap ∧
      IsMinOn (fun p => (p.1 - center) ^ 2 + (p.2 - upper ^ 2) ^ 2) cap (upper, upper ^ 2) := by
  refine ⟨⟨le_rfl, le_rfl⟩, ?_⟩
  rw [isMinOn_iff]
  rintro ⟨x, y⟩ ⟨hparabola, hcap⟩
  change x ^ 2 ≤ y at hparabola
  change x + y ≤ upper + upper ^ 2 at hcap
  change (upper - center) ^ 2 + (upper ^ 2 - upper ^ 2) ^ 2 ≤
    (x - center) ^ 2 + (y - upper ^ 2) ^ 2
  have hx : x ≤ upper := by
    by_contra! hx
    have hsq : upper ^ 2 ≤ x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (add_nonneg (hupper.trans hx.le) hupper)]
    linarith
  have hsq : (upper - center) ^ 2 ≤ (x - center) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hcenter),
      sq_nonneg (upper - x)]
  simpa using hsq.trans (le_add_of_nonneg_right (sq_nonneg (y - upper ^ 2)))

end ComputationalMathematics.Source.Optimization.Problems
