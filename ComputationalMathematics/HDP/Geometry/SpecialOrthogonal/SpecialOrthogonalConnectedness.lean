import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHouseholderFactorization
import Mathlib.Data.List.Induction

/-!
# Actual path connectedness of the existing real special orthogonal carrier

Normalize nonzero Cartan–Dieudonné normals and drop zero identity factors,
proving that the actual matrix product is preserved. An induction removing
two unit-normal reflections at a time uses the actual determinant-one
condition: the singleton case is impossible, and two heads give the already
proved actual SO pair path. The remaining determinant-one tail is treated by
induction. Dimensions zero and one are the actual singleton matrix carriers.
Named PathConnectedSpace and PreconnectedSpace witnesses are returned without
installing global instances or assuming connectedness/exponential surjectivity.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology BigOperators Matrix
namespace NumStability.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalConnectedness
open OrthogonalLinearization Frobenius OrthogonalHouseholderPair OrthogonalHouseholderFactorization
/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra

/-- Genuine unit Euclidean normals, an auxiliary factor index carrier. -/
abbrev UnitNormal (n : ℕ) := {u : EuclideanSpace ℝ (Fin n) // ‖u‖ = 1}

private def normalizeOption {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : Option (UnitNormal n) :=
  if hw : w = 0 then none else some ⟨normalizedNormal w, normalizedNormal_norm w hw⟩

/-- Remove zero identity factors and normalize all remaining genuine normals. -/
def normalizedFactors {n : ℕ} (l : List (EuclideanSpace ℝ (Fin n))) : List (UnitNormal n) :=
  l.filterMap normalizeOption

theorem normalizedFactors_length_le {n : ℕ} (l : List (EuclideanSpace ℝ (Fin n))) :
    (normalizedFactors l).length ≤ l.length := List.length_filterMap_le normalizeOption l

/-- Zero removal and normalization preserve the actual matrix product exactly. -/
theorem normalizedFactors_prod {n : ℕ} (l : List (EuclideanSpace ℝ (Fin n))) :
    ((normalizedFactors l).map (fun u => householderMatrix u.val)).prod =
      (l.map hyperplaneReflectionMatrix).prod := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    by_cases hw : w = 0
    · have hhead : normalizedFactors (w :: l) = normalizedFactors l := by
        simp only [normalizedFactors, List.filterMap_cons, normalizeOption, dite_eq_left hw]
      rw [hhead, List.map_cons, List.prod_cons,
        show hyperplaneReflectionMatrix w = 1 by simp only [hw, hyperplaneReflectionMatrix_zero]]
      simpa only [one_mul] using ih
    · let u : UnitNormal n := ⟨normalizedNormal w, normalizedNormal_norm w hw⟩
      have hhead : normalizedFactors (w :: l) = u :: normalizedFactors l := by
        simp only [normalizedFactors, List.filterMap_cons, normalizeOption, dite_eq_right hw]
        rfl
      rw [hhead, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih]
      simp only [hyperplaneReflectionMatrix, ite_eq_right hw]
      rfl

/-- Actual orthogonal matrices factor into actual unit-normal Householders. -/
theorem exists_unit_reflection_factorization {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ l : List (UnitNormal n), l.length ≤ n ∧
      A.val = (l.map (fun u => householderMatrix u.val)).prod := by
  obtain ⟨l, hlen, heq⟩ := exists_reflection_factorization A
  exact ⟨normalizedFactors l, (normalizedFactors_length_le l).trans hlen,
    heq.trans (normalizedFactors_prod l).symm⟩

theorem special_exists_unit_reflection_factorization {n : ℕ} (A : SpecialOrthogonal n) :
    ∃ l : List (UnitNormal n), l.length ≤ n ∧
      A.val = (l.map (fun u => householderMatrix u.val)).prod :=
  exists_unit_reflection_factorization
    ⟨A.val, (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1⟩

private theorem unit_product_mem_orthogonal {n : ℕ} (l : List (UnitNormal n)) :
    (l.map (fun u => householderMatrix u.val)).prod ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  induction l with
  | nil => exact (Matrix.orthogonalGroup (Fin n) ℝ).one_mem
  | cons u l ih =>
    exact (Matrix.orthogonalGroup (Fin n) ℝ).mul_mem
      (householderMatrix_mem_orthogonalGroup u.val u.property) ih

-- Pin the actual matrix and subgroup membership before constructing the
-- existing SO subtype. This is an ordinary constructor, not a new carrier.
private def specialOfOrthogonal {n : ℕ} (C : Mat n)
    (hO : C ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hdet : C.det = 1) : SpecialOrthogonal n := by
  have hSO : C ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    apply Matrix.mem_specialOrthogonalGroup_iff.mpr
    exact ⟨hO, hdet⟩
  exact ⟨C, hSO⟩

/-- Two-step induction uses actual determinant one and actual pair paths.
No numerical parity theorem or connectedness hypothesis is supplied. -/
theorem joined_of_unit_factorization {n : ℕ} (hn : 2 ≤ n) (l : List (UnitNormal n)) :
    ∀ A : SpecialOrthogonal n,
      A.val = (l.map (fun u => householderMatrix u.val)).prod → Joined (1 : SpecialOrthogonal n) A := by
  induction l using List.twoStepInduction with
  | nil =>
    intro A heq
    have hA : A = 1 := Subtype.ext heq
    rw [hA]
  | singleton u =>
    intro A heq
    have hdet := congrArg Matrix.det heq
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      householderMatrix_det u.val u.property] at hdet
    have hA := (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2
    linarith
  | cons_cons u v l ih _ =>
    intro A heq
    have htailDet : ((l.map (fun w => householderMatrix w.val)).prod).det = 1 := by
      have hA := (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2
      rw [heq] at hA
      simpa only [List.map_cons, List.prod_cons, Matrix.det_mul,
        householderMatrix_det u.val u.property, householderMatrix_det v.val v.property,
        neg_mul, one_mul, neg_neg] using hA
    let C : Mat n := (l.map (fun w => householderMatrix w.val)).prod
    have htailO : C ∈ Matrix.orthogonalGroup (Fin n) ℝ := unit_product_mem_orthogonal l
    let B : SpecialOrthogonal n := specialOfOrthogonal C htailO htailDet
    have hB : Joined (1 : SpecialOrthogonal n) B := ih B rfl
    have hp := joined_one_householderPair hn u.val v.val u.property v.property
    have hAeq : A = householderPair u.val v.val u.property v.property * B := by
      apply Subtype.ext
      calc
        A.val = householderMatrix u.val *
            (householderMatrix v.val * (l.map (fun w => householderMatrix w.val)).prod) := heq
        _ = (householderMatrix u.val * householderMatrix v.val) *
            (l.map (fun w => householderMatrix w.val)).prod := (Matrix.mul_assoc _ _ _).symm
        _ = (householderPair u.val v.val u.property v.property * B).val := rfl
    rw [hAeq]
    simpa only [one_mul] using hp.mul hB

/-- The actual dimension-zero carrier has only the identity matrix. -/
theorem specialOrthogonal_zero_eq_one (A : SpecialOrthogonal 0) : A = 1 :=
  Subtype.ext (Subsingleton.elim A.val (1 : Mat 0))

/-- The determinant-one condition makes the actual dimension-one carrier a singleton. -/
theorem specialOrthogonal_one_eq_one (A : SpecialOrthogonal 1) : A = 1 := by
  have hd : A.val (0 : Fin 1) (0 : Fin 1) = 1 := by
    rw [← Matrix.det_fin_one A.val]
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2
  apply Subtype.ext
  ext i j
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  subst j
  simpa only [Matrix.one_apply_eq] using! hd

/-- Every existing real SO matrix is joined to identity, in every natural dimension. -/
theorem specialOrthogonal_joined_one {n : ℕ} (A : SpecialOrthogonal n) :
    Joined (1 : SpecialOrthogonal n) A := by
  cases n with
  | zero =>
    rw [specialOrthogonal_zero_eq_one A]
  | succ n =>
    cases n with
    | zero =>
      rw [specialOrthogonal_one_eq_one A]
    | succ n =>
      obtain ⟨l, _, heq⟩ := special_exists_unit_reflection_factorization A
      exact joined_of_unit_factorization (by omega) l A heq

/-- Named actual path-connectedness witness, without a global instance. -/
theorem specialOrthogonalPathConnectedSpace (n : ℕ) : PathConnectedSpace (SpecialOrthogonal n) where
  nonempty := ⟨1⟩
  joined A B := (specialOrthogonal_joined_one A).symm.trans (specialOrthogonal_joined_one B)

/-- Named actual preconnectedness witness, without a global instance. -/
theorem specialOrthogonal_preconnectedSpace (n : ℕ) : PreconnectedSpace (SpecialOrthogonal n) := by
  let : PathConnectedSpace (SpecialOrthogonal n) := specialOrthogonalPathConnectedSpace n
  infer_instance

end NumStability.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalConnectedness
