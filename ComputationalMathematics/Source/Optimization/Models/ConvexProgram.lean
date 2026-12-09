import ComputationalMathematics.Source.Optimization.Models.ConvexProgramTargetV4

/-! # Convex programs-/

noncomputable section

namespace ComputationalMathematics.Source.Optimization.Problems

open ComputationalMathematics.Optimization.Modeling

/-- The convex-program classification uses the objective, equality, and
inequality conditions on their respective declared domains. -/
theorem convexProgramDefinition : convexProgramDefinitionTargetV4 := by
  unfold convexProgramDefinitionTargetV4 IsConvexProgramOnDomains
  intro n ε ι objectiveDomain equalityDomain inequalityDomain objective equality inequality
  rfl

end ComputationalMathematics.Source.Optimization.Problems
