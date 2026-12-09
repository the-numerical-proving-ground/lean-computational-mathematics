import ComputationalMathematics.Source.ConservationLaws.Advection.AdvectedProfile

/-! Project identity migration: canonical import API regression. -/

#check NumStability.advectedProfile

open NumStability

example (profile : ℝ → ℝ) (speed x t : ℝ) :
    travelingWave profile speed (x + speed * t) t = profile x :=
  (advectedProfile profile speed).1 x t

example (profile : ℝ → ℝ) (speed : ℝ) (hp : Differentiable ℝ profile) :
    IsLinearAdvectionSolution (travelingWave profile speed) speed :=
  (advectedProfile profile speed).2 hp
