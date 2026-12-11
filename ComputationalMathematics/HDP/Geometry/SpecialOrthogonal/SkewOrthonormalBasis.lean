import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusInnerProduct
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.SkewCommutatorEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Explicit Frobenius-orthonormal skew basis and commutator energy

The actual fixed skew submodule has the explicit
upper-pair Frobenius-orthonormal basis. Its vectors are (1/√2)(Eij−Eji).
The normalized commutator energy is derived from the existing all-dimensional
unnormalized energy theorem. The coefficient is real n−2, including the empty
index cases n=0 and n=1. No curvature assertion is made.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.SkewOrthonormalBasis
open OrthogonalLinearization OrthogonalFixedSkew
open SkewCommutatorEnergy (skewGenerator commutator entrySquareSum skew_commutator_energy_sum)

/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
/-- The Frobenius inner product on real skew-symmetric matrices. -/
local instance skewInner (n : ℕ) : InnerProductSpace ℝ (Skew n) :=
  FrobeniusInnerProduct.skewInnerProductSpace n

/-- Index pairs `(i, j)` in `Fin n` with `i < j`. -/
abbrev UpperPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The normalizing constant `1 / √2`. -/
def normalizer : ℝ := 1 / Real.sqrt 2

theorem normalizer_pos : 0 < normalizer := by unfold normalizer; positivity

theorem normalizer_sq : normalizer ^ 2 = 1 / 2 := by
  unfold normalizer
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem two_normalizer_eq_sqrt_two : 2 * normalizer = Real.sqrt 2 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold normalizer
  field_simp
  nlinarith

theorem skew_entry_swap {n : ℕ} (K : Skew n) (i j : Fin n) :
    K.val j i = -K.val i j := by
  have h := congrArg (fun X : Mat n => X i j) ((mem_skew_iff K.val).mp K.property)
  exact h

theorem skew_eq_zero_of_upper {n : ℕ} (K : Skew n)
    (h : ∀ i j : Fin n, i < j → K.val i j = 0) : K = 0 := by
  apply Subtype.ext
  ext i j
  change K.val i j = 0
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h i j hij
  · have hh := skew_entry_swap K i i
    linarith
  · rw [skew_entry_swap K j i, h j i hji, neg_zero]

theorem generator_mem_skew {n : ℕ} (i j : Fin n) :
    skewGenerator i j ∈ skewAdjointMatricesSubmodule (1 : Mat n) := by
  apply (mem_skew_iff _).mpr
  simp only [skewGenerator, Matrix.transpose_sub, Matrix.transpose_single]
  abel

/-- The actual normalized skew vector, indexed by exactly one upper pair. -/
def elementary {n : ℕ} (p : UpperPair n) : Skew n :=
  normalizer • ⟨skewGenerator p.val.1 p.val.2, generator_mem_skew _ _⟩

theorem elementary_val {n : ℕ} (p : UpperPair n) :
    (elementary p).val = normalizer • skewGenerator p.val.1 p.val.2 := rfl

theorem elementary_entry {n : ℕ} (p : UpperPair n) (i j : Fin n) :
    (elementary p).val i j = normalizer *
      ((if p.val.1 = i ∧ p.val.2 = j then 1 else 0) -
        (if p.val.2 = i ∧ p.val.1 = j then 1 else 0)) := rfl

theorem inner_single_left {n : ℕ} (i j : Fin n) (X : Mat n) :
    inner ℝ (Matrix.single i j 1) X = X i j := by
  rw [FrobeniusInnerProduct.inner_matrix_eq_entry_sum]
  simp [Matrix.single, ite_and]

/-- The Frobenius coefficient is read directly from an actual skew entry. -/
theorem inner_elementary_skew {n : ℕ} (p : UpperPair n) (K : Skew n) :
    inner ℝ (elementary p) K = (2 * normalizer) * K.val p.val.1 p.val.2 := by
  change inner ℝ (normalizer • skewGenerator p.val.1 p.val.2) K.val = _
  rw [real_inner_smul_left]
  unfold skewGenerator
  rw [inner_sub_left, inner_single_left, inner_single_left, skew_entry_swap]
  ring

theorem elementary_upper_entry {n : ℕ} (p q : UpperPair n) :
    (elementary q).val p.val.1 p.val.2 = if p = q then normalizer else 0 := by
  have hrev : ¬ (q.val.2 = p.val.1 ∧ q.val.1 = p.val.2) := by
    rintro ⟨h1, h2⟩
    have hq := q.property
    rw [h1, h2] at hq
    exact (not_lt_of_ge p.property.le) hq
  have hdir : (q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) ↔ p = q := by
    constructor
    · rintro ⟨h1, h2⟩
      apply Subtype.ext
      exact Prod.ext h1.symm h2.symm
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [elementary_entry]
  simp only [hrev, hdir, ite_false, sub_zero, mul_ite, mul_one, mul_zero]

theorem elementary_orthonormal (n : ℕ) : Orthonormal ℝ (elementary (n := n)) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro p q
  rw [inner_elementary_skew, elementary_upper_entry]
  by_cases hpq : p = q
  · simp only [hpq, ite_true]
    nlinarith [normalizer_sq]
  · simp [hpq]

theorem elementary_span_orthogonal_eq_bot (n : ℕ) :
    (Submodule.span ℝ (Set.range (elementary (n := n))))ᗮ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro K hK
  change K = 0
  apply skew_eq_zero_of_upper K
  intro i j hij
  let p : UpperPair n := ⟨(i, j), hij⟩
  have hi := (Submodule.mem_orthogonal _ K).mp hK (elementary p)
    (Submodule.subset_span ⟨p, rfl⟩)
  rw [inner_elementary_skew] at hi
  exact (mul_eq_zero.mp hi).resolve_left
    (mul_ne_zero (by norm_num) (ne_of_gt normalizer_pos))

/-- An actual orthonormal basis of the existing fixed skew submodule, including
the zero-dimensional spaces for empty upper-pair index types. -/
def basis (n : ℕ) : OrthonormalBasis (UpperPair n) ℝ (Skew n) :=
  OrthonormalBasis.mkOfOrthogonalEqBot (elementary_orthonormal n)
    (elementary_span_orthogonal_eq_bot n)

@[simp] theorem basis_apply {n : ℕ} (p : UpperPair n) : basis n p = elementary p := by
  simp [basis]

theorem basis_entry {n : ℕ} (p : UpperPair n) (i j : Fin n) :
    (basis n p).val i j = normalizer *
      ((if p.val.1 = i ∧ p.val.2 = j then 1 else 0) -
        (if p.val.2 = i ∧ p.val.1 = j then 1 else 0)) := by
  rw [basis_apply]
  exact elementary_entry p i j

theorem basis_repr {n : ℕ} (K : Skew n) (p : UpperPair n) :
    (basis n).repr K p = Real.sqrt 2 * K.val p.val.1 p.val.2 := by
  rw [OrthonormalBasis.repr_apply_apply, basis_apply, inner_elementary_skew,
    two_normalizer_eq_sqrt_two]

/-- Exact reconstruction of every skew matrix from its upper entries. -/
theorem skew_reconstruction {n : ℕ} (K : Skew n) :
    (∑ p : UpperPair n, (Real.sqrt 2 * K.val p.val.1 p.val.2) • basis n p) = K := by
  simpa only [basis_repr] using (basis n).sum_repr K

theorem upperPair_isEmpty_zero : IsEmpty (UpperPair 0) :=
  ⟨fun p => Fin.elim0 p.val.1⟩

theorem upperPair_isEmpty_one : IsEmpty (UpperPair 1) :=
  ⟨fun p => (ne_of_lt p.property) (Subsingleton.elim _ _)⟩

theorem sum_upperPair {n : ℕ} (f : Fin n × Fin n → ℝ) :
    (∑ p : UpperPair n, f p.val) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f (i, j) else 0 := by
  classical
  let s := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  have hh := Finset.sum_subtype (F := inferInstance) (p := fun p : Fin n × Fin n => p.1 < p.2)
    s (by intro p; simp [s]) f
  simpa only [s, Finset.sum_filter, Fintype.sum_prod_type] using hh.symm

theorem normalized_commutator_energy {n : ℕ} (p : UpperPair n) (X : Mat n) :
    ‖commutator (basis n p).val X‖ ^ 2 =
      (1 / 2 : ℝ) * entrySquareSum (commutator (skewGenerator p.val.1 p.val.2) X) := by
  rw [basis_apply, elementary_val]
  unfold SkewCommutatorEnergy.commutator
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, normalizer_sq,
    FrobeniusInnerProduct.norm_matrix_sq_eq_entry_sum]
  rfl

/-- The existing unnormalized all-dimensional energy identity, converted to
the actual normalized orthonormal basis. The subtraction is in ℝ. -/
theorem orthonormal_commutator_energy_sum {n : ℕ} (K : Skew n) :
    (∑ p : UpperPair n, ‖commutator (basis n p).val K.val‖ ^ 2) =
      ((n : ℝ) - 2) * ‖K‖ ^ 2 := by
  simp_rw [normalized_commutator_energy]
  rw [← Finset.mul_sum, sum_upperPair
    (fun p : Fin n × Fin n => entrySquareSum
      (SkewCommutatorEnergy.commutator (skewGenerator p.1 p.2) K.val))]
  rw [skew_commutator_energy_sum K.val ((mem_skew_iff K.val).mp K.property)]
  change (1 / 2 : ℝ) * (2 * ((n : ℝ) - 2) * entrySquareSum K.val) =
    ((n : ℝ) - 2) * ‖K‖ ^ 2
  rw [FrobeniusInnerProduct.norm_skew_sq_eq_entry_sum]
  unfold entrySquareSum
  ring

end NumStability.HDP.Geometry.SpecialOrthogonal.SkewOrthonormalBasis
