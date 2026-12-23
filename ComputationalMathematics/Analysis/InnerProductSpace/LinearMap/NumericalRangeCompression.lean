/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Util.TermReduce
import ComputationalMathematics.Analysis.InnerProductSpace.Submodule.BlockWith
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.NumericalRangeConvexity
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Numerical ranges of orthogonal compressions

Orthogonal compression preserves the quadratic values of vectors in the
compressed subspace. Applying numerical-range convexity there gives a unit
witness in the complex span of the two original unit vectors, including when
those vectors are dependent.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace NumStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The compression uses the actual orthogonal projection and subtype inclusion. -/
def orthogonalCompression (A : H →ₗ[ℂ] H) (S : Submodule ℂ H)
    [FiniteDimensional ℂ S] : S →ₗ[ℂ] S :=
  delta% submoduleBlockWith S S S.orthogonalProjectionOnto.toLinearMap A

/-- Compression leaves every quadratic value in the subspace unchanged. -/
theorem inner_orthogonalCompression (A : H →ₗ[ℂ] H) (S : Submodule ℂ H)
    [FiniteDimensional ℂ S] (x : S) :
    inner ℂ x (orthogonalCompression A S x) = inner ℂ (x : H) (A x) := by
  exact S.inner_orthogonalProjectionOnto_eq_of_mem_left x (A x)

/-- Every segment between two unit values has a unit witness in their complex span. -/
theorem exists_unit_quadratic_segment_in_span (A : H →ₗ[ℂ] H)
    (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (s : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ z ∈ Submodule.span ℂ ({x, y} : Set H), ‖z‖ = 1 ∧
      inner ℂ z (A z) = (1 - s) • inner ℂ x (A x) + s • inner ℂ y (A y) := by
  let S := Submodule.span ℂ ({x, y} : Set H)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (by simp)
  have hxS : x ∈ S := Submodule.subset_span (by simp)
  have hyS : y ∈ S := Submodule.subset_span (by simp)
  let xS : S := ⟨x, hxS⟩
  let yS : S := ⟨y, hyS⟩
  let T := orthogonalCompression A S
  have hxunit : ‖xS‖ = 1 := hx
  have hyunit : ‖yS‖ = 1 := hy
  obtain ⟨z, hz, hvalue⟩ := convex_numerical_range T
    ⟨xS, hxunit, rfl⟩ ⟨yS, hyunit, rfl⟩ (sub_nonneg.mpr hs1) hs (by ring)
  refine ⟨z, z.property, hz, ?_⟩
  rw [← inner_orthogonalCompression A S z]
  simpa only [T, inner_orthogonalCompression, xS, yS] using hvalue.symm

/-- A real scaling multiplies a quadratic value by its square. -/
theorem quadratic_real_smul (A : H →ₗ[ℂ] H) (x : H) (r : ℝ) :
    inner ℂ ((r : ℂ) • x) (A ((r : ℂ) • x)) = r ^ 2 • inner ℂ x (A x) := by
  rw [map_smul, inner_smul_left, inner_smul_right]
  change star (r : ℂ) * ((r : ℂ) * inner ℂ x (A x)) =
    (r ^ 2 : ℝ) • inner ℂ x (A x)
  rw [Complex.star_def, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_pow]
  ring

/-- The unrestricted quadratic range is convex, including its zero value. -/
theorem convex_quadratic_range (A : H →ₗ[ℂ] H) :
    Convex ℝ {z : ℂ | ∃ x : H, z = inner ℂ x (A x)} := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
  by_cases hx : x = 0
  · subst x
    refine ⟨(Real.sqrt b : ℂ) • y, ?_⟩
    simp only [map_zero, inner_zero_left, smul_zero, zero_add]
    rw [quadratic_real_smul, Real.sq_sqrt hb]
  by_cases hy : y = 0
  · subst y
    refine ⟨(Real.sqrt a : ℂ) • x, ?_⟩
    simp only [map_zero, inner_zero_left, smul_zero, add_zero]
    rw [quadratic_real_smul, Real.sq_sqrt ha]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let m := a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2
  have hm : 0 < m := by
    dsimp [m]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      positivity
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      positivity
  let u := (‖x‖⁻¹ : ℂ) • x
  let v := (‖y‖⁻¹ : ℂ) • y
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hy
  have hweights : a * ‖x‖ ^ 2 / m + b * ‖y‖ ^ 2 / m = 1 := by
    rw [← add_div, div_self hm.ne']
  obtain ⟨w, _, hw⟩ := convex_numerical_range A
    ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    (div_nonneg (mul_nonneg ha (sq_nonneg _)) hm.le)
    (div_nonneg (mul_nonneg hb (sq_nonneg _)) hm.le) hweights
  refine ⟨(Real.sqrt m : ℂ) • w, ?_⟩
  rw [quadratic_real_smul, Real.sq_sqrt hm.le, ← hw]
  have huvalue : inner ℂ u (A u) = (‖x‖⁻¹) ^ 2 • inner ℂ x (A x) :=
    by simpa only [Complex.ofReal_inv] using quadratic_real_smul A x (‖x‖⁻¹)
  have hvvalue : inner ℂ v (A v) = (‖y‖⁻¹) ^ 2 • inner ℂ y (A y) :=
    by simpa only [Complex.ofReal_inv] using quadratic_real_smul A y (‖y‖⁻¹)
  rw [huvalue, hvvalue]
  simp only [smul_add, smul_smul]
  have hxcoeff : m * (a * ‖x‖ ^ 2 / m * (‖x‖⁻¹) ^ 2) = a := by
    field_simp
  have hycoeff : m * (b * ‖y‖ ^ 2 / m * (‖y‖⁻¹) ^ 2) = b := by
    field_simp
  rw [hxcoeff, hycoeff]

/-- Arbitrary quadratic values have a segment witness in the same complex span. -/
theorem exists_quadratic_segment_in_span (A : H →ₗ[ℂ] H)
    (x y : H) (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ z ∈ Submodule.span ℂ ({x, y} : Set H),
      inner ℂ z (A z) = (1 - s) • inner ℂ x (A x) + s • inner ℂ y (A y) := by
  let S := Submodule.span ℂ ({x, y} : Set H)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (by simp)
  have hxS : x ∈ S := Submodule.subset_span (by simp)
  have hyS : y ∈ S := Submodule.subset_span (by simp)
  let T := orthogonalCompression A S
  obtain ⟨z, hvalue⟩ := convex_quadratic_range T
    ⟨⟨x, hxS⟩, rfl⟩ ⟨⟨y, hyS⟩, rfl⟩ (sub_nonneg.mpr hs1) hs (by ring)
  refine ⟨z, z.property, ?_⟩
  rw [← inner_orthogonalCompression A S z]
  simpa only [T, inner_orthogonalCompression] using hvalue.symm

/-- Isometric coordinates identify the full numerical ranges of conjugate maps. -/
theorem unit_quadratic_range_isometry_equiv
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) (A : H →ₗ[ℂ] H) :
    {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)} =
      {z : ℂ | ∃ y : K, ‖y‖ = 1 ∧ z =
        inner ℂ y ((e.toLinearMap.comp (A.comp e.symm.toLinearMap)) y)} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e x, by simpa using hx, ?_⟩
    change inner ℂ x (A x) = inner ℂ (e x) (e (A (e.symm (e x))))
    rw [e.symm_apply_apply, e.inner_map_map]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.symm y, by simpa using hy, ?_⟩
    change inner ℂ y (e (A (e.symm y))) = inner ℂ (e.symm y) (A (e.symm y))
    simpa only [e.apply_symm_apply] using
      e.inner_map_map (e.symm y) (A (e.symm y))

/-- An arbitrary supplied orthonormal basis gives the same actual matrix operator. -/
theorem toEuclideanLin_toMatrix_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (A : H →ₗ[ℂ] H) :
    Matrix.toEuclideanLin (LinearMap.toMatrix b.toBasis b.toBasis A) =
      b.repr.toLinearMap.comp (A.comp b.repr.symm.toLinearMap) := by
  apply LinearMap.ext
  intro v
  change _ = b.repr (A (b.repr.symm v))
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    toEuclideanLin_toMatrix_apply_repr b b A (b.repr.symm v)

/-- The full unit range agrees with the standard coordinate matrix range. -/
theorem unit_quadratic_range_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (A : H →ₗ[ℂ] H) :
    {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)} =
      {z : ℂ | ∃ y : EuclideanSpace ℂ ι, ‖y‖ = 1 ∧ z =
        inner ℂ y (Matrix.toEuclideanLin (LinearMap.toMatrix b.toBasis b.toBasis A) y)} := by
  rw [toEuclideanLin_toMatrix_orthonormalBasis]
  exact unit_quadratic_range_isometry_equiv b.repr A

/-- The standard two-dimensional theorem implies convexity in every space of
complex dimension at most two, with the zero and one-dimensional cases separate. -/
theorem convex_numerical_range_of_finrank_le_two
    (hTwo : ∀ T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2),
      Convex ℝ {z : ℂ | ∃ x, ‖x‖ = 1 ∧ z = inner ℂ x (T x)})
    [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H)
    (hdim : Module.finrank ℂ H ≤ 2) :
    Convex ℝ {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)} := by
  classical
  by_cases hzero : Module.finrank ℂ H = 0
  · have : Subsingleton H := Module.finrank_zero_iff.mp hzero
    have he : {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro x
      simp [Subsingleton.elim x 0]
    rw [he]
    exact convex_empty
  by_cases hone : Module.finrank ℂ H = 1
  · obtain ⟨c, hc, _⟩ := A.existsUnique_eq_smul_id_of_finrank_eq_one hone
    apply Set.Subsingleton.convex
    rintro z ⟨x, hx, rfl⟩ w ⟨y, hy, rfl⟩
    simp [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hx, hy]
  · have htwo : Module.finrank ℂ H = 2 := by omega
    let e := ((stdOrthonormalBasis ℂ H).reindex (finCongr htwo)).repr
    rw [unit_quadratic_range_isometry_equiv e A]
    exact hTwo _

/-- Convexity in standard complex dimension two suffices in every finite dimension. -/
theorem convex_numerical_range_of_two_dimensional
    (hTwo : ∀ T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2),
      Convex ℝ {z : ℂ | ∃ x, ‖x‖ = 1 ∧ z = inner ℂ x (T x)})
    (A : H →ₗ[ℂ] H) :
    Convex ℝ {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)} := by
  classical
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  let S := Submodule.span ℂ ({x, y} : Set H)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (by simp)
  have hdim : Module.finrank ℂ S ≤ 2 := by
    calc
      _ ≤ ({x, y} : Finset H).card := by
        have h := finrank_span_finset_le_card (R := ℂ) ({x, y} : Finset H)
        have hset : (↑({x, y} : Finset H) : Set H) = {x, y} := by ext z; simp
        change Module.finrank ℂ (Submodule.span ℂ (↑({x, y} : Finset H) : Set H)) ≤ _ at h
        rw [hset] at h
        exact h
      _ ≤ 2 := by
        rcases Finset.card_pair_eq_one_or_two (a := x) (b := y) with h | h <;> omega
  let xS : S := ⟨x, Submodule.subset_span (by simp)⟩
  let yS : S := ⟨y, Submodule.subset_span (by simp)⟩
  let T := orthogonalCompression A S
  have hxS : ‖xS‖ = 1 := hx
  have hyS : ‖yS‖ = 1 := hy
  obtain ⟨z, hz, hv⟩ := convex_numerical_range_of_finrank_le_two hTwo T hdim
    ⟨xS, hxS, rfl⟩ ⟨yS, hyS, rfl⟩ ha hb hab
  refine ⟨z, hz, ?_⟩
  simpa only [T, inner_orthogonalCompression, xS, yS] using hv

end NumStability
