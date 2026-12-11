import ComputationalMathematics.HDP.Metric.FloorSignalDecode
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Actual canonical sparse vectors and their support signals

The sparse vector has the literal coordinate 1/sqrt(card S) on S and zero
elsewhere. Its unit norm and inner products with coordinate unit vectors are
proved. The finite-map decoder therefore needs no supplied source signal
formula when these actual points lie in its finite domain.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace

namespace NumStability.HDP.Metric.SparseVectorSignal

open FloorSignalDecode

/-- The actual normalized sparse Euclidean vector. Empty support gives zero. -/
def sparseVector {Δ : ℕ} (S : Finset (Fin Δ)) : EuclideanSpace ℝ (Fin Δ) :=
  WithLp.toLp 2 (fun j => if j ∈ S then 1 / Real.sqrt (S.card : ℝ) else 0)

@[simp] theorem sparseVector_apply {Δ : ℕ} (S : Finset (Fin Δ)) (j : Fin Δ) :
    sparseVector S j = if j ∈ S then 1 / Real.sqrt (S.card : ℝ) else 0 := rfl

/-- The squared norm is exactly one whenever the actual support is nonempty. -/
theorem sparseVector_norm_sq {Δ : ℕ} (S : Finset (Fin Δ)) (hS : 0 < S.card) :
    ‖sparseVector S‖ ^ 2 = 1 := by
  classical
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  calc
    ‖sparseVector S‖ ^ 2 = ∑ j : Fin Δ, ‖sparseVector S j‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq _
    _ = ∑ j ∈ S, ‖sparseVector S j‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      simp only [sparseVector_apply, ite_eq_right hj, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ = ∑ _j ∈ S, (1 / Real.sqrt (S.card : ℝ)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [sparseVector_apply, ite_eq_left hj, Real.norm_eq_abs, sq_abs]
    _ = (S.card : ℝ) * (1 / Real.sqrt (S.card : ℝ)) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt hcard.le]
      exact mul_one_div_cancel hcard.ne'

/-- The actual normalized sparse vector is a unit vector, without an assumed
normalization profile. -/
theorem sparseVector_unit {Δ : ℕ} (S : Finset (Fin Δ)) (hS : 0 < S.card) :
    ‖sparseVector S‖ = 1 := by
  nlinarith only [sparseVector_norm_sq S hS, norm_nonneg (sparseVector S)]

/-- Coordinate-anchor inner products give the exact support signal. -/
theorem single_inner_sparseVector {Δ : ℕ} (S : Finset (Fin Δ)) (j : Fin Δ) :
    ⟪EuclideanSpace.single j (1 : ℝ), sparseVector S⟫_ℝ =
      if j ∈ S then 1 / Real.sqrt (S.card : ℝ) else 0 := by
  simpa only [map_one, one_mul, sparseVector_apply] using
    (EuclideanSpace.inner_single_left (𝕜 := ℝ) j (1 : ℝ) (sparseVector S))

/-- For a floored-size support, the finite-map decoder now uses actual
canonical source vectors. No source signal or decoder profile is supplied. -/
theorem finiteMap_canonical_sparse_decodedSupport_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Δ : ℕ} (T : Finset (EuclideanSpace ℝ (Fin Δ))) (f : T → F)
    (S : Finset (Fin Δ)) (η : ℝ) (hη : 0 < η) (hη32 : η ≤ 1 / 32)
    (hcard : S.card = sparseSize η)
    (hDist : ∀ p q : T,
      (1 - η) * ‖(p : EuclideanSpace ℝ (Fin Δ)) - (q : EuclideanSpace ℝ (Fin Δ))‖ ^ 2 ≤
        ‖f p - f q‖ ^ 2 ∧
      ‖f p - f q‖ ^ 2 ≤ (1 + η) *
        ‖(p : EuclideanSpace ℝ (Fin Δ)) - (q : EuclideanSpace ℝ (Fin Δ))‖ ^ 2)
    (b y : T) (x : Fin Δ → T)
    (hb : (b : EuclideanSpace ℝ (Fin Δ)) = 0)
    (hx : ∀ j, (x j : EuclideanSpace ℝ (Fin Δ)) = EuclideanSpace.single j 1)
    (hy : (y : EuclideanSpace ℝ (Fin Δ)) = sparseVector S)
    (a : Fin Δ → F) (ha : ∀ j, ‖a j - (f (x j) - f b)‖ ≤ η)
    (c : Fin Δ → ℝ) (hc : ∀ j, |c j - ⟪a j, f y - f b⟫_ℝ| ≤ η) :
    decodedSupport η c = S := by
  have hS : 0 < S.card := by
    rw [hcard]
    exact Nat.zero_lt_one.trans_le (sparseSize_floor_bounds η hη hη32).1
  apply finiteMap_decodedSupport_eq T f S η hη hη32 hDist b y x
  · intro j
    rw [hx j, hb, sub_zero]
    simp only [PiLp.norm_single, norm_one]
  · rw [hy, hb, sub_zero]
    exact sparseVector_unit S hS
  · intro j
    rw [hx j, hy, hb, sub_zero, sub_zero, single_inner_sparseVector, hcard]
  · exact ha
  · exact hc

end NumStability.HDP.Metric.SparseVectorSignal
