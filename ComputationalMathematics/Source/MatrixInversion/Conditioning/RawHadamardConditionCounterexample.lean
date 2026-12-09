import ComputationalMathematics.Source.MatrixInversion.Conditioning.HadamardScaling.HadamardCondition.MatrixInversion

namespace NumStability

/-!
# Source corrections

Checked witnesses for statements whose printed hypotheses or signs are
inconsistent with their stated conclusions.
-/

/-- The signed ratio in cannot be the asserted
    nonnegative condition number without an absolute value in the denominator.
    The one-by-one matrix `[-1]` gives the raw value `-1`. -/
theorem hadamardConditionNumberRaw_negative_one_counterexample :
    hadamardConditionNumberRaw
        (fun _ : Fin 1 => fun _ : Fin 1 => (-1 : ℝ)) = -1 := by
  simp [hadamardConditionNumberRaw, rowNorm2,
    vecNorm2, vecNorm2Sq]

end NumStability
