import ComputationalMathematics.HDP.Coding.ErrorCorrection

/-!
# Repetition Code Length specification
-/

namespace NumStability.HDP.Contract

/-- `2r+1` copies of a `k`-letter message use
`(2r+1)k` letters. -/
theorem repetition_code_length (r k : ℕ) :
    Fintype.card (Fin (2 * r + 1) × Fin k) = (2 * r + 1) * k := by
  simp

end NumStability.HDP.Contract
