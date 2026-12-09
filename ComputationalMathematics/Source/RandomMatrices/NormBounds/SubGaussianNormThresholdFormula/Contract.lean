import ComputationalMathematics.HDP.Matrix.SubGaussianNormThreshold

/-!
# Sub Gaussian Norm Threshold Formula specification
-/

noncomputable section

namespace NumStability.HDP.Contract

/-- the threshold selected after the net union
bound is `C K (√n + √m + t)`. -/
theorem sub_gaussian_norm_threshold_formula (C K : ℝ) (n m : ℕ) (t : ℝ) :
    NumStability.HDP.Matrix.subGaussianNormThreshold C K n m t =
      C * K * (Real.sqrt n + Real.sqrt m + t) := by
  rfl

end NumStability.HDP.Contract
