import ComputationalMathematics.Source.MeasureConcentration.DiscreteSpaces.HammingBalls.Signature
import ComputationalMathematics.HDP.Metric.Hamming.Neighborhoods

/-!
# Proof of the basic properties of Hamming balls

Each property follows from the general results on normalized Hamming
neighborhoods: the correspondence `d(x, y) ≤ t ↔ dist_H(x, y) ≤ n t` between
normalized and raw radii, the singleton and whole-cube cases, and the fact that
every ball of nonnegative radius is also a ball of some positive radius.
-/
noncomputable section
namespace NumStability.HDP.Contract.HammingBalls
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming

/-- Hamming balls in every positive dimension: equality of the ball families with
nonnegative, positive and positive raw radii, the empty set is not a ball, singleton
neighborhoods, the raw-radius correspondence, singleton balls at radii below `1/n`
and the whole cube at radii at least one. -/
theorem hamming_balls : hammingBallsStatement := by
  intro n hn
  have hfamily (A : Set (Cube n)) : positiveBall A ↔ nonnegativeBall A :=
    exists_positive_ball_iff_nonnegative hn A
  refine ⟨fun _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_, hfamily, ?_, ?_, ?_, ?_⟩
  · intro A
    exact (hfamily A).symm
  · rintro ⟨x, t, ht, hA⟩
    have hx : x ∈ pointBall x t := by
      simpa [pointBall, normalizedDistance] using ht
    rw [← hA] at hx
    exact hx
  · intro x t
    exact closedNeighborhood_singleton x t
  · intro x t y
    exact normalizedDistance_le_iff_raw hn x y t
  · intro x t
    exact closedBall_eq_rawClosedBall hn x t
  · intro A
    exact exists_positive_ball_iff_raw hn A
  · intro x
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    refine ⟨closedBall_zero hn x,
      closedBall_eq_singleton_of_lt_one_div hn x (by positivity) ?_⟩
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · intro x t ht ht'
    exact closedBall_eq_singleton_of_lt_one_div hn x ht ht'
  · intro x t ht
    exact closedBall_eq_univ_of_one_le hn x ht

end NumStability.HDP.Contract.HammingBalls
