import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Actual dyadic grid density in the real unit interval

Dyadic points are literal k / 2^n with 0 ≤ k ≤ 2^n.
The actual natural floor of t * 2^n approximates each t in [0,1] within
2^(-n). This proves the actual grid's real closure and its density in the
existing interval subtype, rather than assuming a dense interpolation domain.
No metric geodesic or extension is supplied or asserted by this arithmetic leaf.
-/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace NumStability.Analysis.Geometry.DyadicUnitInterval

/-- The actual real coordinate of a finite binary grid node. -/
def point (n k : ℕ) : ℝ := (k : ℝ) / (2 : ℝ) ^ n

/-- The actual finite-level binary nodes in [0,1], over every level. -/
def dyadicSet : Set ℝ := {t | ∃ n k : ℕ, k ≤ 2 ^ n ∧ t = point n k}

/-- The actual bounded binary nodes lie in the actual real unit interval. -/
theorem point_mem_Icc {n k : ℕ} (hk : k ≤ 2 ^ n) : point n k ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  refine ⟨div_nonneg (Nat.cast_nonneg k) hp.le, ?_⟩
  apply (div_le_iff₀ hp).2
  have hcast : (k : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hk
  simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast

/-- Actual floor approximations prove arbitrary proximity by actual finite
binary nodes, with neither density nor approximation as a premise. -/
theorem exists_point_near (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ n k : ℕ, k ≤ 2 ^ n ∧ dist t (point n k) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hn' : 1 / (2 : ℝ) ^ n < ε := by simpa only [inv_pow, one_div] using hn
  let A : ℝ := (2 : ℝ) ^ n
  have hA : 0 < A := pow_pos (by norm_num) n
  let k : ℕ := Nat.floor (t * A)
  have hprod : 0 ≤ t * A := mul_nonneg ht.1 hA.le
  have hfloor : (k : ℝ) ≤ t * A := Nat.floor_le hprod
  have hupper : t * A < (k : ℝ) + 1 := Nat.lt_floor_add_one (t * A)
  have hk : k ≤ 2 ^ n := by
    apply Nat.floor_le_of_le
    have h : t * A ≤ A := by nlinarith [ht.2]
    simpa only [A, Nat.cast_pow, Nat.cast_ofNat] using h
  have hlow : (k : ℝ) / A ≤ t := (div_le_iff₀ hA).2 hfloor
  have hhigh : t < (k : ℝ) / A + 1 / A := by
    have h := (lt_div_iff₀ hA).2 hupper
    simpa only [add_div] using h
  refine ⟨n, k, hk, ?_⟩
  change |t - (k : ℝ) / A| < ε
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  have herr : t - (k : ℝ) / A < 1 / A := by linarith
  exact herr.trans hn'

/-- The literal real closure of all actual bounded binary nodes is [0,1]. -/
theorem closure_dyadicSet : closure dyadicSet = Icc (0 : ℝ) 1 := by
  apply subset_antisymm
  · apply closure_minimal _ isClosed_Icc
    rintro t ⟨n, k, hk, rfl⟩
    exact point_mem_Icc hk
  · intro t ht
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, k, hk, hn⟩ := exists_point_near t ht ε hε
    exact ⟨point n k, ⟨n, k, hk, rfl⟩, hn⟩

/-- The actual binary nodes form a genuinely dense subset of the existing
unit-interval subtype, suitable for the pinned dense uniform extension API. -/
theorem dense_subtype : Dense {t : Icc (0 : ℝ) 1 | (t : ℝ) ∈ dyadicSet} := by
  intro t
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, k, hk, hn⟩ := exists_point_near (t : ℝ) t.property ε hε
  let q : Icc (0 : ℝ) 1 := ⟨point n k, point_mem_Icc hk⟩
  exact ⟨q, ⟨n, k, hk, rfl⟩, hn⟩

end NumStability.Analysis.Geometry.DyadicUnitInterval
