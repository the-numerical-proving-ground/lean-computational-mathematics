import ComputationalMathematics.Analysis.Geometry.CompactMetricEllipsoids
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.Linarith

/-!
# Frozen positive-Gram chord bounded by actual coordinate speed integral

A literal positive-definite real matrix gives a scalar dual
functional in the direction of the actual chord. Positivity of a quadratic
remainder proves its unit-dual Cauchy--Schwarz bound. The actual scalar
fundamental theorem of calculus then bounds the frozen chord by the integral
of the literal square-root quadratic speed. The supplied curve has a genuine
pointwise derivative and continuous velocity on the interval; no length,
confinement, distance or geodesic conclusion is supplied as a premise.
No model/tangent norm or global instance is changed. Empty finite indices,
zero chords and degenerate intervals are included. The later application to
actual metric charts and sharp distance lower asymptotics remains separate.
-/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped BigOperators Matrix Topology
namespace NumStability.Analysis.Geometry.FrozenGramChordIntegral

open CompactMetricEllipsoids
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem matrix_pairing_symmetric (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (u v : ι → ℝ) : A.toBilin' u v = A.toBilin' v u := by
  simp only [Matrix.toBilin'_apply']
  have ht : A.transpose = A := by
    ext i j
    simpa only [Matrix.transpose_apply, star_trivial] using hA.isHermitian.apply i j
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht]
  exact dotProduct_comm _ _

/-- Positivity of an actual quadratic remainder gives the actual unit-dual
bound, without installing the quadratic form as a norm. -/
theorem abs_matrix_pairing_le_sqrt_of_unit (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (u : ι → ℝ) (hu : u ⬝ᵥ (A *ᵥ u) = 1) (v : ι → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ Real.sqrt (v ⬝ᵥ (A *ᵥ v)) := by
  let B := A.toBilin'
  have hunit : B u u = 1 := by simpa only [B, Matrix.toBilin'_apply'] using hu
  have hsym : B v u = B u v := matrix_pairing_symmetric A hA v u
  have hnonneg : 0 ≤ B (v - (B u v) • u) (v - (B u v) • u) := by
    simpa only [B, Matrix.toBilin'_apply', star_trivial] using
      hA.posSemidef.dotProduct_mulVec_nonneg (v - (B u v) • u)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hunit, hsym] at hnonneg
  have hq : 0 ≤ B v v := by
    simpa only [B, Matrix.toBilin'_apply', star_trivial] using
      hA.posSemidef.dotProduct_mulVec_nonneg v
  have hs := Real.sq_sqrt hq
  have hb : |B u v| ≤ Real.sqrt (B v v) := by
    rw [abs_le]
    constructor <;> nlinarith [Real.sqrt_nonneg (B v v)]
  simpa only [B, Matrix.toBilin'_apply'] using hb

/-- The actual fixed matrix pairing differentiates by composing its genuine
finite-dimensional continuous linear functional with the actual curve. -/
theorem matrix_pairing_hasDerivAt (A : Matrix ι ι ℝ) (u : ι → ℝ)
    {q : ℝ → (ι → ℝ)} {v : ι → ℝ} {t : ℝ} (hq : HasDerivAt q v t) :
    HasDerivAt (fun s => u ⬝ᵥ (A *ᵥ q s)) (u ⬝ᵥ (A *ᵥ v)) t := by
  let L : (ι → ℝ) →L[ℝ] ℝ := (A.toBilin' u).toContinuousLinearMap
  have hfun : (fun s => u ⬝ᵥ (A *ᵥ q s)) = L ∘ q := by
    funext s
    change u ⬝ᵥ (A *ᵥ q s) = A.toBilin' u (q s)
    exact (Matrix.toBilin'_apply' A u (q s)).symm
  have hvalue : L v = u ⬝ᵥ (A *ᵥ v) := by
    change A.toBilin' u v = u ⬝ᵥ (A *ᵥ v)
    exact Matrix.toBilin'_apply' A u v
  rw [hfun, ← hvalue]
  exact L.hasFDerivAt.comp_hasDerivAt t hq

omit [DecidableEq ι] in
/-- The normalized actual nonzero chord pairs to its literal quadratic
square root; no representative or duality oracle is used. -/
theorem normalized_chord_pairing (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (w : ι → ℝ) (hw : w ≠ 0) :
    ((Real.sqrt (w ⬝ᵥ (A *ᵥ w)))⁻¹ • w) ⬝ᵥ (A *ᵥ w) =
      Real.sqrt (w ⬝ᵥ (A *ᵥ w)) := by
  have hq : 0 < w ⬝ᵥ (A *ᵥ w) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hw
  have hs : 0 < Real.sqrt (w ⬝ᵥ (A *ᵥ w)) := Real.sqrt_pos.2 hq
  rw [smul_dotProduct, smul_eq_mul]
  calc
    _ = (Real.sqrt (w ⬝ᵥ (A *ᵥ w)))⁻¹ *
        (Real.sqrt (w ⬝ᵥ (A *ᵥ w))) ^ 2 :=
      congrArg (fun r : ℝ => (Real.sqrt (w ⬝ᵥ (A *ᵥ w)))⁻¹ * r)
        (Real.sq_sqrt hq.le).symm
    _ = Real.sqrt (w ⬝ᵥ (A *ᵥ w)) := by
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

/-- Actual coordinate displacement is bounded by the integral of its actual
continuous velocity measured by the fixed positive quadratic expression.
All interval and curve regularity hypotheses are ordinary actual calculus
hypotheses, not supplied metric, length or geodesic profiles. -/
theorem frozen_chord_le_integral (A : Matrix ι ι ℝ) (hA : A.PosDef)
    {q v : ℝ → (ι → ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (v t) t)
    (hv : ContinuousOn v (Icc a b)) :
    Real.sqrt ((q b - q a) ⬝ᵥ (A *ᵥ (q b - q a))) ≤
      ∫ t in a..b, Real.sqrt (v t ⬝ᵥ (A *ᵥ v t)) := by
  have hvcoord (i : ι) : ContinuousOn (fun t => v t i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hv
  have hspeed : ContinuousOn (fun t => Real.sqrt (v t ⬝ᵥ (A *ᵥ v t))) (Icc a b) := by
    have hp : ContinuousOn (fun t => ∑ i, ∑ j, v t i * A i j * v t j)
        (Icc a b) :=
      continuousOn_finsetSum Finset.univ (fun i _ =>
        continuousOn_finsetSum Finset.univ (fun j _ =>
          ((hvcoord i).mul (continuousOn_const (c := A i j))).mul (hvcoord j)))
    have hp' : ContinuousOn (fun t => v t ⬝ᵥ (A *ᵥ v t)) (Icc a b) := by
      simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hp
    exact hp'.sqrt
  by_cases hw : q b - q a = 0
  · simp only [hw, Matrix.mulVec_zero, dotProduct_zero, Real.sqrt_zero]
    exact intervalIntegral.integral_nonneg hab (fun t _ => Real.sqrt_nonneg _)
  let w := q b - q a
  let s := Real.sqrt (w ⬝ᵥ (A *ᵥ w))
  let u := s⁻¹ • w
  have hs : 0 < s := Real.sqrt_pos.2 (by
    simpa only [w, star_trivial] using hA.dotProduct_mulVec_pos hw)
  have hu : u ⬝ᵥ (A *ᵥ u) = 1 := by
    simpa only [quadratic, u, s] using
      quadratic_normalize (fun _ : Unit => A) () hA w hw
  let F : ℝ → ℝ := fun t => u ⬝ᵥ (A *ᵥ q t)
  have hF (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt F (u ⬝ᵥ (A *ᵥ v t)) t := matrix_pairing_hasDerivAt A u (hq t ht)
  have hdisp : F b - F a = s := by
    simp only [F, ← Matrix.toBilin'_apply']
    rw [← map_sub]
    simpa only [Matrix.toBilin'_apply', w, u, s] using
      normalized_chord_pairing A hA w hw
  have hbound := norm_sub_le_integral_of_norm_deriv_le_of_le hab
    (HasDerivAt.continuousOn hF)
    (fun t ht => (hF t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
    (Filter.Eventually.of_forall (fun t ht => by
      rw [(hF t ⟨ht.1.le, ht.2.le⟩).deriv, Real.norm_eq_abs]
      exact abs_matrix_pairing_le_sqrt_of_unit A hA u hu (v t)))
    (hspeed.intervalIntegrable_of_Icc hab)
  rw [hdisp, Real.norm_eq_abs, abs_of_pos hs] at hbound
  exact hbound

end NumStability.Analysis.Geometry.FrozenGramChordIntegral
