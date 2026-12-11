import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Optimal nonnegative Lipschitz constants of norm functions -/
noncomputable section
namespace NumStability.HDP.Metric.LipschitzConstants

/-- The norm function has optimal Lipschitz constant one on a nontrivial real normed space. -/
@[nolint unusedArguments]
theorem norm_isLeast_nonnegativeAdmissible
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    IsLeast (nonnegativeAdmissible (fun x : E => ‖x‖)) 1 := by
  refine ⟨⟨zero_le_one, fun x y => ?_⟩, ?_⟩
  · simpa only [one_mul, dist_eq_norm] using dist_norm_norm_le x y
  · intro L hL
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h := hL.2 x 0
    simp only [norm_zero, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg x)] at h
    nlinarith

/-- The norm function has optimal nonnegative Lipschitz constant zero on a trivial space. -/
theorem norm_isLeast_nonnegativeAdmissible_of_subsingleton
    (E : Type*) [NormedAddCommGroup E] [Subsingleton E] :
    IsLeast (nonnegativeAdmissible (fun x : E => ‖x‖)) 0 := by
  refine ⟨⟨le_rfl, ?_⟩, fun _ h => h.1⟩
  intro x y
  simp [Subsingleton.elim x 0, Subsingleton.elim y 0]

/-- The Euclidean norm has optimal nonnegative Lipschitz constant zero in dimension zero and one otherwise. -/
theorem euclideanNorm_isLeast_nonnegativeAdmissible (n : ℕ) :
    IsLeast (nonnegativeAdmissible (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖))
      (if n = 0 then 0 else 1) := by
  by_cases hn : n = 0
  · subst n
    simpa using norm_isLeast_nonnegativeAdmissible_of_subsingleton
      (EuclideanSpace ℝ (Fin 0))
  · let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    simpa [hn] using norm_isLeast_nonnegativeAdmissible (EuclideanSpace ℝ (Fin n))


end NumStability.HDP.Metric.LipschitzConstants
