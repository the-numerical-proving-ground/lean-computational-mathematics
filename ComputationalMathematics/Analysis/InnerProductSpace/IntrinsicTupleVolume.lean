/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Util.TermReduce

/-!
# Intrinsic geometric volume of finite real vector tuples

A tuple's geometric volume is the intrinsic orthonormal-basis Haar measure of its actual coefficient-cube parallelepiped when its span has the tuple's dimension, and zero when the rank is deficient. The measure is independent of Gram determinants. The determinant formula for Haar measure in ordinary coordinates proves finiteness and identifies the square of this geometric volume with the real Gram determinant, including empty and dependent tuples.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace NumStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {k : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Inner-product-normalized Haar measure on an actual subspace. -/
def subspaceHaarMeasure (S : Submodule ℝ H) : @Measure S (borel S) :=
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  (stdOrthonormalBasis ℝ S).toBasis.addHaar

/-- The actual real span of the given tuple. -/
def tupleSpan (x : Fin k → H) := Submodule.span ℝ (Set.range x)

/-- Regard each member of a tuple as a vector of the specified subspace. -/
def tupleInSubspace {m : ℕ} (S : Submodule ℝ H) (x : Fin m → H) (h : ∀ i, x i ∈ S) :
    Fin m → S :=
  fun i => ⟨x i, h i⟩

/-- The original sides as vectors of their actual span. -/
def tupleInSpan (x : Fin k → H) : Fin k → tupleSpan x :=
  delta% tupleInSubspace (tupleSpan x) x (fun i => Submodule.subset_span (Set.mem_range_self i))

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic inner-product Haar measure of the actual span. -/
def tupleHaarMeasure (x : Fin k → H) : @Measure (tupleSpan x) (borel (tupleSpan x)) :=
  delta% subspaceHaarMeasure (tupleSpan x)

/-- Evaluate the coefficient cube when the carrier's real finrank equals the
number of sides. Each volume application takes the finite-dimensional span
as its carrier and supplies its own measure. For an infinite-dimensional
carrier, finrank is zero and the test succeeds exactly for the empty tuple. -/
def parallelepipedMassAtDimension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (sides : Fin k → E) (mass : Set E → ENNReal) : ENNReal :=
  if Module.finrank ℝ E = k then mass (parallelepiped sides) else 0

/-- Geometric k-volume: actual coefficient-cube measure in full rank, zero in deficient rank. -/
def intrinsicTupleVolumeENNReal (x : Fin k → H) : ENNReal :=
  delta% parallelepipedMassAtDimension (tupleInSpan x) (tupleHaarMeasure x)

/-- The real geometric volume, whose finiteness is proved below. -/
def intrinsicTupleVolume (x : Fin k → H) : ℝ := (intrinsicTupleVolumeENNReal x).toReal

/-- The real Gram determinant is the square of the ordinary determinant in any complete ONB. -/
theorem det_real_gram_eq_basis_det_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (q : OrthonormalBasis (Fin k) ℝ V) (x : Fin k → V) :
    Matrix.det (Matrix.gram ℝ x) = (q.toBasis.det x)^2 := by
  let X : Matrix (Fin k) (Fin k) ℝ := q.toBasis.toMatrix x
  have hX : Matrix.gram ℝ x = X.transpose * X := by
    ext i j
    rw [Matrix.gram_apply,←q.repr.inner_map_map]
    simp only [PiLp.inner_apply,Matrix.mul_apply,Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro r _
    change q.repr (x j) r * q.repr (x i) r = X r i * X r j
    dsimp only [X,Module.Basis.toMatrix_apply]
    rw [q.coe_toBasis_repr_apply,q.coe_toBasis_repr_apply]
    exact mul_comm _ _
  rw [hX,Matrix.det_mul,Matrix.det_transpose,pow_two]
  rfl

omit [FiniteDimensional ℝ H] in
/-- A nonsingular real Gram matrix forces independence of its original vector tuple. -/
theorem linearIndependent_of_det_real_gram_ne_zero (x : Fin k → H)
    (hx : Matrix.det (Matrix.gram ℝ x) ≠ 0) : LinearIndependent ℝ x := by
  classical
  have hc := Matrix.linearIndependent_cols_of_det_ne_zero hx
  rw [Fintype.linearIndependent_iff] at hc ⊢
  intro c hsum
  apply hc c
  ext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,Matrix.gram_apply,Pi.zero_apply]
  calc
    _ = inner ℝ (x i) (∑ j, c j • x j) := by simp [inner_sum,inner_smul_right]
    _ = 0 := by rw [hsum,inner_zero_right]

omit [FiniteDimensional ℝ H] in
/-- In deficient rank the literal Gram determinant vanishes. -/
theorem det_real_gram_eq_zero_of_rank_ne (x : Fin k → H)
    (hx : Module.finrank ℝ (tupleSpan x) ≠ k) : Matrix.det (Matrix.gram ℝ x) = 0 := by
  by_contra hd
  have hi := linearIndependent_of_det_real_gram_ne_zero x hd
  apply hx
  simpa only [tupleSpan,Fintype.card_fin] using! finrank_span_eq_card hi

set_option backward.isDefEq.respectTransparency false in
/-- In full rank an actual ONB of the span computes the intrinsic geometric measure. -/
theorem tupleHaarMeasure_parallelepiped {x : Fin k → H}
    (q : OrthonormalBasis (Fin k) ℝ (tupleSpan x)) :
    tupleHaarMeasure x (parallelepiped (tupleInSpan x)) =
      ENNReal.ofReal |q.toBasis.det (tupleInSpan x)| := by
  let : MeasurableSpace (tupleSpan x) := borel (tupleSpan x)
  let : BorelSpace (tupleSpan x) := ⟨rfl⟩
  change (stdOrthonormalBasis ℝ (tupleSpan x)).toBasis.addHaar _ = _
  rw [(stdOrthonormalBasis ℝ (tupleSpan x)).addHaar_eq_volume,
    ←q.addHaar_eq_volume,MeasureTheory.Measure.addHaar_parallelepiped]

/-- Every geometric tuple volume is finite, including deficient and empty cases. -/
theorem intrinsicTupleVolumeENNReal_ne_top (x : Fin k → H) :
    intrinsicTupleVolumeENNReal x ≠ ⊤ := by
  classical
  unfold intrinsicTupleVolumeENNReal
  split_ifs with h
  · let q := (stdOrthonormalBasis ℝ (tupleSpan x)).reindex (finCongr h)
    rw [tupleHaarMeasure_parallelepiped q]
    exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

/-- The independent intrinsic geometric volume has square equal to the full real Gram determinant. -/
theorem det_real_gram_eq_intrinsicTupleVolume_sq (x : Fin k → H) :
    Matrix.det (Matrix.gram ℝ x) = intrinsicTupleVolume x ^ 2 := by
  classical
  by_cases h : Module.finrank ℝ (tupleSpan x) = k
  · let q := (stdOrthonormalBasis ℝ (tupleSpan x)).reindex (finCongr h)
    have hm := tupleHaarMeasure_parallelepiped q
    have hd := det_real_gram_eq_basis_det_sq q (tupleInSpan x)
    change Matrix.det (Matrix.gram ℝ x) = _ at hd
    rw [intrinsicTupleVolume,intrinsicTupleVolumeENNReal,ite_eq_left h,hm,
      ENNReal.toReal_ofReal (abs_nonneg _),sq_abs]
    exact hd
  · rw [det_real_gram_eq_zero_of_rank_ne x h,intrinsicTupleVolume,
      intrinsicTupleVolumeENNReal,ite_eq_right h,ENNReal.toReal_zero,zero_pow (by decide : 2 ≠ 0)]

/-- Intrinsic geometric volume is nonnegative, as the real value of its actual measure. -/
theorem intrinsicTupleVolume_nonneg (x : Fin k → H) : 0 ≤ intrinsicTupleVolume x :=
  ENNReal.toReal_nonneg

/-- The independently measured empty parallelepiped has volume one. -/
theorem intrinsicTupleVolume_empty (x : Fin 0 → H) : intrinsicTupleVolume x = 1 := by
  have hd := det_real_gram_eq_intrinsicTupleVolume_sq x
  rw [Matrix.det_isEmpty] at hd
  have hn := intrinsicTupleVolume_nonneg x
  nlinarith

end NumStability
