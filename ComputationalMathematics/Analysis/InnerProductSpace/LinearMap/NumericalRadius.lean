/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Util.TermReduce
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.LinearRadii
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Numerical radius on complex inner product spaces

The polarization estimate generalizes the existing finite-coordinate proof in
`NumericalRadius.Core.Basic` to arbitrary complex inner product spaces.

The numerical radius is the supremum of the absolute values of the diagonal
inner products over the unit sphere. The real supremum of the empty set is zero,
so the definition includes the zero space. No completeness or finite dimension
is needed for the continuous-operator results below.
-/

set_option autoImplicit false
universe u

open RCLike

namespace NumStability.OperatorNumericalRadius

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The numerical radius, with value zero when the unit sphere is empty. -/
noncomputable def radius (A : H →L[ℂ] H) : ℝ :=
  delta% unitQuadraticSup (fun x => A x)

/-- The defining set is bounded above by the operator norm. -/
theorem bddAbove (A : H →L[ℂ] H) :
    BddAbove {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = ‖inner ℂ x (A x)‖} := by
  refine ⟨‖A‖, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  calc ‖inner ℂ x (A x)‖ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
    _ = ‖A‖ := by rw [hx]; ring

/-- The numerical radius is nonnegative, including on the zero space. -/
theorem nonneg (A : H →L[ℂ] H) : 0 ≤ radius A := by
  apply Real.sSup_nonneg
  rintro r ⟨x, _, rfl⟩
  exact norm_nonneg _

/-- Every diagonal value on the unit sphere is bounded by the numerical radius. -/
theorem norm_inner_le (A : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) :
    ‖inner ℂ x (A x)‖ ≤ radius A :=
  le_csSup (bddAbove A) ⟨x, hx, rfl⟩

/-- The numerical radius is at most the operator norm. -/
theorem radius_le_opNorm (A : H →L[ℂ] H) : radius A ≤ ‖A‖ := by
  refine Real.sSup_le ?_ (norm_nonneg A)
  rintro r ⟨x, hx, rfl⟩
  calc ‖inner ℂ x (A x)‖ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
    _ = ‖A‖ := by rw [hx]; ring

/-- Scaling a diagonal value extends its bound from the sphere to all vectors. -/
theorem norm_inner_apply_self_le (A : H →L[ℂ] H) (z : H) :
    ‖inner ℂ (A z) z‖ ≤ radius A * ‖z‖ ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let y : H := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hy : ‖y‖ = 1 := by
    simp [y, norm_smul, hn.ne']
  have h := norm_inner_le A hy
  have hid : ‖inner ℂ y (A y)‖ = ‖z‖⁻¹ ^ 2 * ‖inner ℂ (A z) z‖ := by
    rw [norm_inner_symm]
    dsimp only [y]
    rw [map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul]
    simp [pow_two, mul_assoc]
  rw [hid] at h
  have heq : ‖z‖ ^ 2 * ‖z‖⁻¹ ^ 2 = 1 := by field_simp
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg ‖z‖)
  rw [← mul_assoc, heq, one_mul] at hh
  simpa [mul_comm] using hh

/-- Taking the supremum of the Rayleigh quotients gives the unit-sphere radius,
including in a space with no unit vectors. -/
theorem radius_eq_iSup (A : H →L[ℂ] H) :
    radius A = ⨆ x : H, ‖inner ℂ (A x) x‖ / ‖x‖ ^ 2 := by
  let q : H → ℝ := fun x => ‖inner ℂ (A x) x‖ / ‖x‖ ^ 2
  have le (x : H) : q x ≤ radius A := by
    by_cases hx : x = 0
    · simpa [q, hx] using nonneg A
    · exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mpr (norm_inner_apply_self_le A x)
  have hb : BddAbove (Set.range q) := ⟨radius A, Set.forall_mem_range.mpr le⟩
  refine le_antisymm ?_ (ciSup_le le)
  have hz : 0 ≤ iSup q := by simpa [q] using le_ciSup hb 0
  apply Real.sSup_le _ hz
  rintro _ ⟨x,hx,rfl⟩
  simpa [q, hx, norm_inner_symm (A x) x] using le_ciSup hb x

/-- Key polarization estimate for the lower sandwich bound: for unit vectors
`x, y`, the real part of the sesquilinear form is bounded by twice the numerical
radius, `Re ⟪T x, y⟫ ≤ 2 · r(T)`.

Proof: the complex polarization identity `inner_map_polarization'` writes
`⟪T x, y⟫` as a combination of the four diagonal values
`⟪T (x ± y), x ± y⟫`, `⟪T (x ± i y), x ± i y⟫` over `4`; bounding each real part
by its modulus, then each modulus by `r(T)‖·‖²`, and summing the norms with the
parallelogram law (`‖x±y‖² + ... = 8` on unit vectors) yields `8 r(T) / 4`. -/
theorem re_inner_le_two_mul_radius (T : H →L[ℂ] H) {x y : H}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    re (inner ℂ (T x) y : ℂ) ≤ 2 * radius T := by
  set r := radius T with hr
  have hpol := inner_map_polarization' (T : H →ₗ[ℂ] H) x y
  set a := (inner ℂ (T (x + y)) (x + y) : ℂ) with ha
  set b := (inner ℂ (T (x - y)) (x - y) : ℂ) with hb
  set c := (inner ℂ (T (x + Complex.I • y)) (x + Complex.I • y) : ℂ) with hc
  set d := (inner ℂ (T (x - Complex.I • y)) (x - Complex.I • y) : ℂ) with hd
  have hpol' : (inner ℂ (T x) y : ℂ) = (a - b - Complex.I * c + Complex.I * d) / 4 := by
    convert hpol using 2
  have hre : (inner ℂ (T x) y : ℂ).re
      = ((a - b - Complex.I * c + Complex.I * d).re) / 4 := by
    rw [hpol']; simp only [Complex.div_ofNat_re]
  -- the real part of the numerator is bounded by the sum of the four moduli
  have hnum : (a - b - Complex.I * c + Complex.I * d).re ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    have e1 : a.re ≤ ‖a‖ := Complex.re_le_norm a
    have e2 : (-b).re ≤ ‖b‖ := by
      have : ‖(-b : ℂ)‖ = ‖b‖ := norm_neg b
      exact this ▸ Complex.re_le_norm (-b)
    have e3 : (-(Complex.I * c)).re ≤ ‖c‖ := by
      have h1 : ‖(-(Complex.I * c) : ℂ)‖ = ‖c‖ := by
        rw [norm_neg, Complex.norm_mul, Complex.norm_I, one_mul]
      exact h1 ▸ Complex.re_le_norm (-(Complex.I * c))
    have e4 : (Complex.I * d).re ≤ ‖d‖ := by
      have h1 : ‖(Complex.I * d : ℂ)‖ = ‖d‖ := by
        rw [Complex.norm_mul, Complex.norm_I, one_mul]
      exact h1 ▸ Complex.re_le_norm (Complex.I * d)
    have hsplit : (a - b - Complex.I * c + Complex.I * d).re
        = a.re + (-b).re + (-(Complex.I * c)).re + (Complex.I * d).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re]; ring
    rw [hsplit]; linarith
  -- each modulus is ≤ r · ‖·‖²
  have hIy : ‖Complex.I • y‖ = 1 := by rw [norm_smul, Complex.norm_I, one_mul, hy]
  have ba : ‖a‖ ≤ r * ‖x + y‖ ^ 2 := norm_inner_apply_self_le T _
  have bb : ‖b‖ ≤ r * ‖x - y‖ ^ 2 := norm_inner_apply_self_le T _
  have bc : ‖c‖ ≤ r * ‖x + Complex.I • y‖ ^ 2 := norm_inner_apply_self_le T _
  have bd : ‖d‖ ≤ r * ‖x - Complex.I • y‖ ^ 2 := norm_inner_apply_self_le T _
  -- parallelogram law: the four squared norms sum to 8 on unit vectors
  have pg1 : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 := by
    rw [parallelogram_law_with_norm ℂ x y, hx, hy]; norm_num
  have pg2 : ‖x + Complex.I • y‖ ^ 2 + ‖x - Complex.I • y‖ ^ 2 = 4 := by
    rw [parallelogram_law_with_norm ℂ x (Complex.I • y), hx, hIy]; norm_num
  have hsum : ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ ≤ 8 * r := by
    calc ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖
          ≤ r * ‖x + y‖ ^ 2 + r * ‖x - y‖ ^ 2
              + r * ‖x + Complex.I • y‖ ^ 2 + r * ‖x - Complex.I • y‖ ^ 2 := by
            linarith [ba, bb, bc, bd]
      _ = r * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2)
            + r * (‖x + Complex.I • y‖ ^ 2 + ‖x - Complex.I • y‖ ^ 2) := by ring
      _ = 8 * r := by rw [pg1, pg2]; ring
  have hnum8 : (a - b - Complex.I * c + Complex.I * d).re ≤ 8 * r := le_trans hnum hsum
  have hgoal : re (inner ℂ (T x) y : ℂ) = (inner ℂ (T x) y : ℂ).re := rfl
  rw [hgoal, hre]; linarith

/-- The operator norm is at most twice the numerical radius, by polarization. -/
theorem opNorm_le_two_mul_radius (T : H →L[ℂ] H) :
    ‖T‖ ≤ 2 * radius T := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le
    (by have := nonneg T; positivity) ?_
  intro x y hx hy
  exact re_inner_le_two_mul_radius T hx hy

/-- The numerical radius of the zero operator is zero. -/
@[simp] theorem radius_zero : radius (0 : H →L[ℂ] H) = 0 := by
  exact le_antisymm (by simpa using radius_le_opNorm (0 : H →L[ℂ] H)) (nonneg _)

/-- The numerical radius vanishes precisely at the zero operator. -/
@[simp] theorem radius_eq_zero_iff (A : H →L[ℂ] H) : radius A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hh := opNorm_le_two_mul_radius A
    rw [h, mul_zero] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg A))
  · rintro rfl
    exact radius_zero

/-- Subadditivity of the numerical radius. -/
theorem radius_add_le (A B : H →L[ℂ] H) : radius (A + B) ≤ radius A + radius B := by
  refine Real.sSup_le ?_ (add_nonneg (nonneg A) (nonneg B))
  rintro r ⟨x, hx, rfl⟩
  calc ‖inner ℂ x ((A + B) x)‖ = ‖inner ℂ x (A x) + inner ℂ x (B x)‖ := by
        rw [add_apply, inner_add_right]
    _ ≤ ‖inner ℂ x (A x)‖ + ‖inner ℂ x (B x)‖ := norm_add_le _ _
    _ ≤ radius A + radius B := add_le_add (norm_inner_le A hx) (norm_inner_le B hx)

/-- The upper estimate for absolute complex homogeneity. -/
theorem radius_smul_le (a : ℂ) (A : H →L[ℂ] H) : radius (a • A) ≤ ‖a‖ * radius A := by
  refine Real.sSup_le ?_ (mul_nonneg (norm_nonneg a) (nonneg A))
  rintro r ⟨x, hx, rfl⟩
  calc ‖inner ℂ x ((a • A) x)‖ = ‖a‖ * ‖inner ℂ x (A x)‖ := by
        rw [smul_apply, inner_smul_right, norm_mul]
    _ ≤ ‖a‖ * radius A := mul_le_mul_of_nonneg_left (norm_inner_le A hx) (norm_nonneg a)

/-- Absolute complex homogeneity of the numerical radius. -/
theorem radius_smul (a : ℂ) (A : H →L[ℂ] H) : radius (a • A) = ‖a‖ * radius A := by
  apply le_antisymm (radius_smul_le a A)
  by_cases ha : a = 0
  · simp [ha]
  · have hh := radius_smul_le a⁻¹ (a • A)
    rw [inv_smul_smul₀ ha, norm_inv] at hh
    have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
    exact (le_inv_mul_iff₀ hn).mp hh

end NumStability.OperatorNumericalRadius
