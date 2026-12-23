/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Operator norm as a supremum of inner-product moduli

The norm of a continuous linear map between real or complex inner-product spaces
is the real supremum of its inner-product moduli on independently varying unit
vectors. Neither space needs to be nontrivial. When either unit sphere is empty,
the real supremum uses its value zero; no real least-upper-bound assertion for
the empty set is made.

For a symmetric complex operator, the same vector can be used in both slots.
-/

set_option autoImplicit false

namespace NumStability

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The operator norm equals the real supremum of the inner-product moduli
over both unit spheres, including empty domain or codomain spheres. -/
theorem opNorm_eq_sSup_inner_sphere (T : E →L[𝕜] F) :
    ‖T‖ = sSup {r : ℝ | ∃ x : E, ∃ y : F,
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r = ‖inner 𝕜 y (T x)‖} := by
  let S : Set ℝ := {r | ∃ x : E, ∃ y : F,
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r = ‖inner 𝕜 y (T x)‖}
  change ‖T‖ = sSup S
  have hupper : ∀ r ∈ S, r ≤ ‖T‖ := by
    rintro _ ⟨x, y, hx, hy, rfl⟩
    calc
      ‖inner 𝕜 y (T x)‖ ≤ ‖y‖ * ‖T x‖ := norm_inner_le_norm y (T x)
      _ = ‖T x‖ := by rw [hy, one_mul]
      _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ = ‖T‖ := by rw [hx, mul_one]
  have hbounded : BddAbove S := ⟨‖T‖, hupper⟩
  have hnonneg : ∀ r ∈ S, 0 ≤ r := by
    rintro _ ⟨x, y, _, _, rfl⟩
    exact norm_nonneg _
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_of_re_inner_le (Real.sSup_nonneg hnonneg)
    intro x y hx hy
    calc
      RCLike.re (inner 𝕜 (T x) y) ≤ ‖inner 𝕜 (T x) y‖ := RCLike.re_le_norm _
      _ = ‖inner 𝕜 y (T x)‖ := norm_inner_symm (T x) y
      _ ≤ sSup S := le_csSup hbounded ⟨x, y, hx, hy, rfl⟩
  · exact Real.sSup_le hupper (norm_nonneg T)

/-- A symmetric complex operator's norm is the supremum of the moduli of its
quadratic form on the unit sphere. The real supremum is zero on the empty sphere. -/
theorem opNorm_eq_sSup_inner_self_sphere_of_isSymmetric
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (hA : A.IsSymmetric) :
    ‖A‖ = sSup {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = ‖inner ℂ x (A x)‖} := by
  let values : Set ℝ := {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = ‖inner ℂ x (A x)‖}
  change ‖A‖ = sSup values
  have hbound (r : ℝ) (hr : r ∈ values) : r ≤ ‖A‖ := by
    obtain ⟨x, hx, rfl⟩ := hr
    exact (norm_inner_le_norm x (A x)).trans (by simpa [hx] using A.le_opNorm x)
  cases subsingleton_or_nontrivial H with
  | inl hH =>
    have hvalues : values = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨x, hx, -⟩
      rw [Subsingleton.elim x 0, norm_zero] at hx
      exact zero_ne_one hx
    have hzero : A = 0 := Subsingleton.elim _ _
    simp [hvalues, hzero, Real.sSup_empty]
  | inr hH =>
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    let normalize (x : H) : H := (↑‖x‖ : ℂ)⁻¹ • x
    have hnorm (x : H) (hx : x ≠ 0) : ‖normalize x‖ = 1 := norm_smul_inv_norm hx
    have hbdd : BddAbove values := ⟨‖A‖, hbound⟩
    have hmem : ‖inner ℂ (normalize v) (A (normalize v))‖ ∈ values :=
      ⟨normalize v, hnorm v hv, rfl⟩
    refine le_antisymm ?_ (csSup_le ⟨_, hmem⟩ hbound)
    rw [A.norm_eq_iSup_rayleighQuotient hA]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · have hnonneg : 0 ≤ sSup values := (norm_nonneg _).trans (le_csSup hbdd hmem)
      simpa [hx] using hnonneg
    · have hc : (↑‖x‖ : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
      rw [← A.rayleigh_smul x hc]
      change |A.rayleighQuotient (normalize x)| ≤ sSup values
      have hq : |A.rayleighQuotient (normalize x)| ≤
          ‖inner ℂ (normalize x) (A (normalize x))‖ := by
        rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
          hnorm x hx, one_pow, div_one, norm_inner_symm (normalize x) (A (normalize x))]
        exact Complex.abs_re_le_norm _
      exact hq.trans (le_csSup hbdd ⟨normalize x, hnorm x hx, rfl⟩)

end NumStability
