import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adjacent integer parts from error intervals

The one-unit error model is motivated by, *
citing Skeel and
Keiper [1044, 1993, ].
-/

namespace NumStability

/-- A value lies within one unit of a reported approximation. -/
def intWithinOneUnitOfReading (approx unit y : ℝ) : Prop :=
  |y - approx| ≤ unit

/-- If every error interval contains an integer and a point at distance at
most one below it, the readings admit two values with adjacent integer parts. -/
theorem adjacentIntegerPartsOfOneUnitReadings {ι : Type*}
    (approx unit : ι → ℝ) (n : ℤ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (lower : ∀ i, approx i - unit i ≤ (n : ℝ) - ε)
    (upper : ∀ i, (n : ℝ) ≤ approx i + unit i) :
    (∀ i, intWithinOneUnitOfReading (approx i) (unit i) ((n : ℝ) - ε)) ∧
      (∀ i, intWithinOneUnitOfReading (approx i) (unit i) (n : ℝ)) ∧
      Int.floor ((n : ℝ) - ε) = n - 1 ∧ Int.floor (n : ℝ) = n := by
  have contains (x : ℝ) (hx₀ : (n : ℝ) - ε ≤ x) (hx₁ : x ≤ n) (i : ι) :
      intWithinOneUnitOfReading (approx i) (unit i) x := by
    unfold intWithinOneUnitOfReading
    rw [abs_le]
    constructor
    · linarith [lower i]
    · linarith [upper i]
  have hle : (n : ℝ) - ε ≤ n := sub_le_self _ hε.le
  refine ⟨contains _ le_rfl hle, contains _ hle le_rfl, ?_, Int.floor_intCast n⟩
  apply Int.floor_eq_iff.mpr
  have hcast : (((n - 1 : ℤ) : ℝ)) = (n : ℝ) - 1 := by norm_num
  rw [hcast]
  constructor <;> linarith

end NumStability
