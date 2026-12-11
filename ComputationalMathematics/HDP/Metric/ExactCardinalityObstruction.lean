import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Exact-cardinality padding preserves a genuine finite obstruction

An actual finite set in an infinite ambient normed group can be enlarged to
exactly N distinct points. Restricting any proposed distortion map on that
superset gives a map on the original set. No ambient extension or linearity
of either map is required, and the target may be zero-dimensional.
-/

noncomputable section
set_option autoImplicit false

namespace NumStability.HDP.Metric.ExactCardinalityObstruction

/-- A genuine finite squared-distortion obstruction pads to exactly N
distinct points. The same parameter and target are retained. -/
theorem exists_exact_card_nonembeddable_superset
    {E F : Type*} [NormedAddCommGroup E] [Infinite E] [NormedAddCommGroup F]
    (S : Finset E) (N : ℕ) (hcard : S.card ≤ N) (η : ℝ)
    (hNo : ∀ f : S → F,
      ¬ (∀ p q : S,
        (1 - η) * ‖(p : E) - (q : E)‖ ^ 2 ≤ ‖f p - f q‖ ^ 2 ∧
        ‖f p - f q‖ ^ 2 ≤ (1 + η) * ‖(p : E) - (q : E)‖ ^ 2)) :
    ∃ T : Finset E, S ⊆ T ∧ T.card = N ∧
      ∀ g : T → F,
        ¬ (∀ p q : T,
          (1 - η) * ‖(p : E) - (q : E)‖ ^ 2 ≤ ‖g p - g q‖ ^ 2 ∧
          ‖g p - g q‖ ^ 2 ≤ (1 + η) * ‖(p : E) - (q : E)‖ ^ 2) := by
  classical
  obtain ⟨T, hST, hTcard⟩ := Infinite.exists_superset_card_eq S N hcard
  refine ⟨T, hST, hTcard, ?_⟩
  intro g hg
  let inclusion : S → T := fun p => ⟨p.val, hST p.property⟩
  apply hNo (fun p => g (inclusion p))
  intro p q
  exact hg (inclusion p) (inclusion q)

end NumStability.HDP.Metric.ExactCardinalityObstruction
