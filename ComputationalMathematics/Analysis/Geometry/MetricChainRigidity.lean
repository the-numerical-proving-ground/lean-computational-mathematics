import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact metric distances along a finite length-saturating chain

The genuine polygon inequality bounds each subchain by its
number of steps times the step bound. If the endpoint distance already equals
the full step sum, the endpoint triangle inequality forces equality on every
subchain. No curve, geodesic, interpolation or isometry is a premise. This
generic finite metric lemma will control actual binary midpoint refinements.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace NumStability.Analysis.Geometry.MetricChainRigidity

variable {X : Type*} [PseudoMetricSpace X]

/-- The pinned polygon inequality gives the actual finite subchain bound. -/
theorem dist_le_index_diff_mul (f : ℕ → X) (N : ℕ) (a : ℝ)
    (hstep : ∀ k < N, dist (f k) (f (k + 1)) ≤ a)
    {i j : ℕ} (hij : i ≤ j) (hjN : j ≤ N) :
    dist (f i) (f j) ≤ ((j - i : ℕ) : ℝ) * a := by
  calc
    _ ≤ ∑ k ∈ Finset.Ico i j, a :=
      dist_le_Ico_sum_of_dist_le (f := f) (m := i) (n := j) (d := fun _ => a) hij
        (fun {k} _ hkj => hstep k (hkj.trans_le hjN))
    _ = _ := by simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- Saturation of the endpoint distance makes every ordered subchain exact. -/
theorem dist_eq_index_diff_mul (f : ℕ → X) (N : ℕ) (a : ℝ)
    (hstep : ∀ k < N, dist (f k) (f (k + 1)) ≤ a)
    (htotal : dist (f 0) (f N) = (N : ℝ) * a)
    {i j : ℕ} (hij : i ≤ j) (hjN : j ≤ N) :
    dist (f i) (f j) = ((j - i : ℕ) : ℝ) * a := by
  have hiN : i ≤ N := hij.trans hjN
  have hupper := dist_le_index_diff_mul f N a hstep hij hjN
  have hleft := dist_le_index_diff_mul f N a hstep (Nat.zero_le i) hiN
  simp only [Nat.sub_zero] at hleft
  have hright := dist_le_index_diff_mul f N a hstep hjN le_rfl
  have htriangle := dist_triangle4 (f 0) (f i) (f j) (f N)
  rw [htotal] at htriangle
  have hnat : i + (j - i) + (N - j) = N := by
    rw [Nat.add_sub_of_le hij, Nat.add_sub_of_le hjN]
  have hcast : (i : ℝ) + ((j - i : ℕ) : ℝ) + ((N - j : ℕ) : ℝ) = (N : ℝ) := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ℝ)) hnat
  have hsum : (i : ℝ) * a + ((j - i : ℕ) : ℝ) * a +
      ((N - j : ℕ) : ℝ) * a = (N : ℝ) * a := by
    rw [← add_mul, ← add_mul, hcast]
  exact le_antisymm hupper (by linarith)

/-- The actual chain is an exact scaled isometry of all finite indices. -/
theorem dist_eq_abs_index_diff_mul (f : ℕ → X) (N : ℕ) (a : ℝ)
    (hstep : ∀ k < N, dist (f k) (f (k + 1)) ≤ a)
    (htotal : dist (f 0) (f N) = (N : ℝ) * a)
    {i j : ℕ} (hiN : i ≤ N) (hjN : j ≤ N) :
    dist (f i) (f j) = |(i : ℝ) - (j : ℝ)| * a := by
  rcases le_total i j with hij | hji
  · rw [dist_eq_index_diff_mul f N a hstep htotal hij hjN, Nat.cast_sub hij,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij))]
    ring
  · rw [dist_comm (f i) (f j), dist_eq_index_diff_mul f N a hstep htotal hji hiN,
      Nat.cast_sub hji, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))]

end NumStability.Analysis.Geometry.MetricChainRigidity
