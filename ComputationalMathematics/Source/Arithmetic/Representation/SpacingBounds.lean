--
--
-- Problem-specific theorem surface for,.

import ComputationalMathematics.Analysis.FloatingPointArithmetic.IeeeSpecialValueOperations.Results

namespace NumStability

noncomputable section

namespace FloatingPointFormat

/-!
# Spacing Bounds

 asks for a proof of. The repository proves the
structural and real-order normalized-adjacency theorem in
`FloatingPointArithmetic.lean`; this file gives the theorem
surface, with both possible choices of the named endpoint.
-/

/--  with the displayed bounds measured from the
first endpoint of an adjacent normalized pair. -/
theorem finiteSpacing_spacing_bounds_left
    {fmt : FloatingPointFormat} {x y : ℝ}
    (h : fmt.realOrderAdjacentNormalized x y) :
    fmt.betaR ^ (-1 : ℤ) * fmt.machineEpsilon * |x| ≤ |x - y| ∧
      |x - y| ≤ fmt.machineEpsilon * |x| :=
  fmt.realOrderAdjacentNormalized_spacing_bounds_left h

/--  with the displayed bounds measured from the
neighbor endpoint of an adjacent normalized pair. -/
theorem finiteSpacing_spacing_bounds_right
    {fmt : FloatingPointFormat} {x y : ℝ}
    (h : fmt.realOrderAdjacentNormalized x y) :
    fmt.betaR ^ (-1 : ℤ) * fmt.machineEpsilon * |y| ≤ |x - y| ∧
      |x - y| ≤ fmt.machineEpsilon * |y| := by
  have hb :=
    fmt.realOrderAdjacentNormalized_spacing_bounds_left
      (fmt.realOrderAdjacentNormalized_symm h)
  simpa [abs_sub_comm] using hb

/--  packaged for either endpoint of an adjacent
normalized pair. -/
theorem finiteSpacing_spacing_bounds
    {fmt : FloatingPointFormat} {x y : ℝ}
    (h : fmt.realOrderAdjacentNormalized x y) :
    (fmt.betaR ^ (-1 : ℤ) * fmt.machineEpsilon * |x| ≤ |x - y| ∧
      |x - y| ≤ fmt.machineEpsilon * |x|) ∧
    (fmt.betaR ^ (-1 : ℤ) * fmt.machineEpsilon * |y| ≤ |x - y| ∧
      |x - y| ≤ fmt.machineEpsilon * |y|) :=
  ⟨fmt.finiteSpacing_spacing_bounds_left h,
    fmt.finiteSpacing_spacing_bounds_right h⟩

end FloatingPointFormat

end

end NumStability
