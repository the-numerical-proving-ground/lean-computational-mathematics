import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Finite quantization of bounded coordinates

A measurable finite alphabet, an injective bounded real realization and explicit coordinate error bounds give Euclidean pointwise convergence.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace NumStability.HDP.Metric.BoundedCoordinateQuantization

/-- The clipping of a real number to the interval `[-1, 1]`. -/
def clip (x : ℝ) : ℝ := min 1 (max (-1) x)

theorem abs_clip_le (x : ℝ) : |clip x| ≤ 1 := by
  exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem clip_eq {x : ℝ} (hx : |x| ≤ 1) : clip x = x := by
  have h := abs_le.mp hx
  simp only [clip, max_eq_right h.1, min_eq_right h.2]

/-- The finite alphabet of natural numbers at most `2 * k`. -/
abbrev Alphabet (k : ℕ) := Set.Iic (2 * k)
noncomputable instance (k : ℕ) : Fintype (Alphabet k) := (Set.finite_Iic (2*k)).fintype

/-- The quantization letter of `x`: the floor of `(clip x + 1) * k`, capped at `2 * k`. -/
def index (k : ℕ) (x : ℝ) : Alphabet k :=
  ⟨min ⌊(clip x + 1) * (k : ℝ)⌋₊ (2*k), by
    change min ⌊(clip x + 1) * (k : ℝ)⌋₊ (2*k) ≤ 2*k
    exact min_le_right _ _⟩

/-- The real number `-1 + j / k` represented by the letter `j`. -/
def value (k : ℕ) (j : Alphabet k) : ℝ := -1 + (j.val : ℝ) / (k : ℝ)

theorem measurable_index (k : ℕ) : Measurable (index k) := by
  apply Measurable.subtype_mk
  have hc : Measurable clip := by unfold clip; fun_prop
  exact (((hc.add_const 1).mul_const (k : ℝ)).nat_floor).min measurable_const

theorem value_in_cube (k : ℕ) (hk : 0 < k) (j : Alphabet k) : |value k j| ≤ 1 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hj : (j.val : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast j.property
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  apply abs_le.mpr
  dsimp [value]
  constructor
  · have hdiv : 0 ≤ (j.val : ℝ) / (k : ℝ) := div_nonneg hj0 hkR.le
    linarith
  · have hdiv : (j.val : ℝ) / (k : ℝ) ≤ 2 := (div_le_iff₀ hkR).mpr hj
    linarith

theorem error_le (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : |x| ≤ 1) :
    |value k (index k x) - x| ≤ 1 / (k : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hxc := abs_le.mp hx
  have hraw0 : 0 ≤ (x+1)*(k : ℝ) := mul_nonneg (by linarith) hkR.le
  have hraw2 : (x+1)*(k : ℝ) ≤ (2*k : ℕ) := by
    push_cast
    nlinarith
  have hf2 : ⌊(x+1)*(k : ℝ)⌋₊ ≤ 2*k := Nat.floor_le_of_le hraw2
  have hlo := Nat.floor_le hraw0
  have hhi := Nat.lt_floor_add_one ((x+1)*(k : ℝ))
  have he : (index k x).val = ⌊(x+1)*(k : ℝ)⌋₊ := by
    simp only [index, clip_eq hx, min_eq_left hf2]
  rw [value, he]
  have hq : (⌊(x+1)*(k : ℝ)⌋₊ : ℝ)/(k : ℝ) ≤ x+1 :=
    (div_le_iff₀ hkR).mpr hlo
  have hqlo : x+1-1/(k : ℝ) ≤ (⌊(x+1)*(k : ℝ)⌋₊ : ℝ)/(k : ℝ) := by
    apply (le_div_iff₀ hkR).mpr
    have hid : (1/(k : ℝ))*(k : ℝ)=1 := one_div_mul_cancel hkR.ne'
    nlinarith
  apply abs_le.mpr
  constructor <;> linarith


theorem value_injective (k : ℕ) (hk : 0 < k) : Function.Injective (value k) := by
  intro a b hab
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have he : (a.val : ℝ) / (k : ℝ) = (b.val : ℝ) / (k : ℝ) := by
    dsimp [value] at hab
    linarith
  have hcast : (a.val : ℝ) = (b.val : ℝ) := (div_left_inj₀ hkR).mp he
  exact Subtype.ext (Nat.cast_injective hcast)


theorem value_index_tendsto {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (fun k : ℕ => value (k+1) (index (k+1) x)) atTop (𝓝 x) := by
  have hzero : Tendsto (fun k : ℕ => value (k+1) (index (k+1) x) - x)
      atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero_norm
    · intro k
      simpa only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one] using
        error_le (k+1) (Nat.zero_lt_succ k) hx
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h := hzero.add_const x
  simpa only [sub_add_cancel, zero_add] using h

/-- The coordinatewise quantization of a Euclidean vector `x`. -/
def vector (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => value k (index k (x i)))

theorem vector_in_cube (n k : ℕ) (hk : 0 < k) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ i, |vector n k x i| ≤ 1 := by
  intro i
  exact value_in_cube k hk (index k (x i))

theorem vector_tendsto (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (hx : ∀ i, |x i| ≤ 1) :
    Tendsto (fun k : ℕ => vector n (k+1) x) atTop (𝓝 x) := by
  have hp : Tendsto (fun k : ℕ => fun i : Fin n => value (k+1) (index (k+1) (x i)))
      atTop (𝓝 (fun i => x i)) := by
    exact tendsto_pi_nhds.mpr (fun i => value_index_tendsto (hx i))
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n => ℝ)).continuousAt.tendsto.comp hp

end NumStability.HDP.Metric.BoundedCoordinateQuantization
end
