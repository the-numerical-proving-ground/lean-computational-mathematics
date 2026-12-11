import ComputationalMathematics.Analysis.MatrixInequalities.LiebTrace.Concavity

/-!
# Golden–Thompson trace inequality

For arbitrary finite self-adjoint complex matrices `A` and `B`, the real trace
of `exp (A + B)` is at most the real trace of `exp A * exp B`.

The proof applies Lieb trace concavity to successive coordinate reflections.
In an eigenbasis of the fixed self-adjoint matrix, these midpoint averages erase
the other matrix’s off-diagonal entries while increasing the Lieb functional.
Unitary covariance then gives the inequality in every basis. A real symmetric
matrix theorem exposes the same result through ordinary matrix trace.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder
namespace NumStability.MatrixInequalities.GoldenThompson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normed `ℚ`-algebra on complex `CStarMatrix` matrices, by restricting scalars from `ℂ`. -/
local instance cstarRatNormedAlgebra : NormedAlgebra ℚ (CStarMatrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (CStarMatrix ι ι ℂ)

/-- Change the sign of coordinate k on both sides of a matrix. -/
def coordinateReflect (k : ι) (X : CStarMatrix ι ι ℂ) : CStarMatrix ι ι ℂ :=
  CStarMatrix.ofMatrix (fun i j =>
    (if i = k then (-1 : ℂ) else 1) * X i j *
      (if j = k then (-1 : ℂ) else 1))

/-- Erase off-diagonal entries touching any coordinate already processed. -/
def pinchSet (s : Finset ι) (X : CStarMatrix ι ι ℂ) : CStarMatrix ι ι ℂ :=
  CStarMatrix.ofMatrix (fun i j =>
    if i = j ∨ (i ∉ s ∧ j ∉ s) then X i j else 0)

omit [Fintype ι] in
/-- Processing no coordinates leaves a matrix unchanged. -/
@[simp] lemma pinchSet_empty (X : CStarMatrix ι ι ℂ) : pinchSet ∅ X = X := by
  ext i j
  simp [pinchSet]

omit [Fintype ι] in
/-- Processing one more coordinate is the midpoint of the current matrix
and its coordinate-reflection conjugate. -/
lemma pinchSet_insert (s : Finset ι) (k : ι) (X : CStarMatrix ι ι ℂ) :
    pinchSet (insert k s) X =
      (1 / 2 : ℝ) • pinchSet s X +
        (1 / 2 : ℝ) • coordinateReflect k (pinchSet s X) := by
  ext i j
  change (if i = j ∨ (i ∉ insert k s ∧ j ∉ insert k s) then X i j else 0) =
    ((1 / 2 : ℝ) : ℂ) * (if i = j ∨ (i ∉ s ∧ j ∉ s) then X i j else 0) +
    ((1 / 2 : ℝ) : ℂ) * ((if i = k then (-1 : ℂ) else 1) *
      (if i = j ∨ (i ∉ s ∧ j ∉ s) then X i j else 0) *
      (if j = k then (-1 : ℂ) else 1))
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k <;> simp [hik] <;> ring
  · by_cases hik : i = k
    · subst i
      have hjk : j ≠ k := Ne.symm hij
      by_cases hks : k ∈ s <;> by_cases hjs : j ∈ s <;>
        simp [hij, hjk, hks, hjs]
    · by_cases hjk : j = k
      · subst j
        by_cases his : i ∈ s <;> by_cases hks : k ∈ s <;>
          simp [hik, his, hks]
      · by_cases his : i ∈ s
        · simp [hij, hik, hjk, his]
        · by_cases hjs : j ∈ s
          · simp [hij, hik, hjk, hjs]
          · simp [hij, hik, hjk, his, hjs]
            ring

/-- Processing every coordinate retains precisely the diagonal entries. -/
@[simp] lemma pinchSet_univ (X : CStarMatrix ι ι ℂ) :
    pinchSet Finset.univ X = CStarMatrix.ofMatrix (Matrix.diagonal (fun i => X i i)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [pinchSet]
  · simp [pinchSet, Matrix.diagonal, hij]

/-- Coordinate pinching increases a concave reflection-invariant functional
on a reflection-invariant domain. -/
theorem concave_le_diagonal_of_coordinateReflect_invariant
    (S : Set (CStarMatrix ι ι ℂ)) (F : CStarMatrix ι ι ℂ → ℝ)
    (hconc : ConcaveOn ℝ S F)
    (hmem : ∀ k X, X ∈ S → coordinateReflect k X ∈ S)
    (hinv : ∀ k X, X ∈ S → F (coordinateReflect k X) = F X)
    (X : CStarMatrix ι ι ℂ) (hX : X ∈ S) :
    F X ≤ F (CStarMatrix.ofMatrix (Matrix.diagonal (fun i => X i i))) := by
  have hstep : ∀ s : Finset ι, pinchSet s X ∈ S ∧ F X ≤ F (pinchSet s X) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using And.intro hX (le_refl (F X))
    | @insert k s hks ih =>
      have hr : coordinateReflect k (pinchSet s X) ∈ S := hmem k _ ih.1
      have hp : pinchSet (insert k s) X ∈ S := by
        rw [pinchSet_insert]
        exact hconc.1 ih.1 hr (by norm_num) (by norm_num) (by norm_num)
      have hf := hconc.2 ih.1 hr
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
      rw [hinv k _ ih.1] at hf
      have hmono : F (pinchSet s X) ≤ F (pinchSet (insert k s) X) := by
        rw [pinchSet_insert]
        convert hf using 1
        simp [smul_eq_mul]
        ring
      exact ⟨hp, ih.2.trans hmono⟩
  simpa using (hstep Finset.univ).2

/-- Unitary conjugation preserves the complex matrix trace. -/
lemma trace_unitary_conj (u : unitary (CStarMatrix ι ι ℂ))
    (T : CStarMatrix ι ι ℂ) :
    cstarMatrixTrace ((u : CStarMatrix ι ι ℂ) * T * star (u : CStarMatrix ι ι ℂ)) =
      cstarMatrixTrace T := by
  rw [cstarMatrixTrace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

/-- The logarithm of a strictly positive matrix respects unitary conjugation. -/
lemma log_unitary_conj (u : unitary (CStarMatrix ι ι ℂ))
    {X : CStarMatrix ι ι ℂ} (hX : IsStrictlyPositive X) :
    CFC.log ((u : CStarMatrix ι ι ℂ) * X * star (u : CStarMatrix ι ι ℂ)) =
      (u : CStarMatrix ι ι ℂ) * CFC.log X * star (u : CStarMatrix ι ι ℂ) := by
  have : NonnegSpectrumClass ℝ (CStarMatrix ι ι ℂ) :=
    CStarAlgebra.instNonnegSpectrumClass
  exact cstarMatrix_cfc_unitary_conj u X (IsSelfAdjoint.of_nonneg hX.nonneg)
    Real.log (Real.continuousOn_log.mono (by
      intro x hx
      exact ne_of_gt (hX.spectrum_pos hx)))

/-- Simultaneously conjugating both arguments preserves the Lieb trace functional. -/
lemma liebTraceFunctional_unitary_conj
    (u : unitary (CStarMatrix ι ι ℂ))
    {H X : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H) (hX : IsStrictlyPositive X) :
    liebTraceFunctional
      ((u : CStarMatrix ι ι ℂ) * H * star (u : CStarMatrix ι ι ℂ))
      ((u : CStarMatrix ι ι ℂ) * X * star (u : CStarMatrix ι ι ℂ)) =
        liebTraceFunctional H X := by
  rw [liebTraceFunctional_eq_normedSpace_exp (hH.conjugate _),
    liebTraceFunctional_eq_normedSpace_exp hH, log_unitary_conj u hX]
  have hsum :
      (u : CStarMatrix ι ι ℂ) * H * star (u : CStarMatrix ι ι ℂ) +
        (u : CStarMatrix ι ι ℂ) * CFC.log X * star (u : CStarMatrix ι ι ℂ) =
      (u : CStarMatrix ι ι ℂ) * (H + CFC.log X) * star (u : CStarMatrix ι ι ℂ) := by
    noncomm_ring
  rw [hsum]
  have hexp :
      NormedSpace.exp ((u : CStarMatrix ι ι ℂ) * (H + CFC.log X) *
          star (u : CStarMatrix ι ι ℂ)) =
        (u : CStarMatrix ι ι ℂ) * NormedSpace.exp (H + CFC.log X) *
          star (u : CStarMatrix ι ι ℂ) := by
    simpa using! NormedSpace.exp_units_conj (Unitary.toUnits u) (H + CFC.log X)
  rw [hexp, trace_unitary_conj]

/-- The diagonal sign that reverses coordinate `k`. -/
def coordinateSign (k i : ι) : ℂ := if i = k then -1 else 1

/-- The diagonal matrix that reverses coordinate `k` and fixes all others. -/
def coordinateReflection (k : ι) : CStarMatrix ι ι ℂ :=
  CStarMatrix.ofMatrix (Matrix.diagonal (coordinateSign k))

omit [Fintype ι] in
/-- A coordinate reflection is self-adjoint. -/
lemma coordinateReflection_star (k : ι) :
    star (coordinateReflection k) = coordinateReflection k := by
  ext i j
  change star (Matrix.diagonal (coordinateSign k) j i) =
    Matrix.diagonal (coordinateSign k) i j
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k <;> simp [coordinateSign, hik]
  · simp [Matrix.diagonal, hij, Ne.symm hij]

/-- A coordinate reflection squares to the identity. -/
lemma coordinateReflection_mul_self (k : ι) :
    coordinateReflection k * coordinateReflection k = (1 : CStarMatrix ι ι ℂ) := by
  change Matrix.diagonal (coordinateSign k) * Matrix.diagonal (coordinateSign k) = 1
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k <;> simp [coordinateSign, hik]
  · simp [Matrix.diagonal, hij]

/-- A coordinate reflection bundled as a unitary matrix. -/
def coordinateReflectionUnitary (k : ι) : unitary (CStarMatrix ι ι ℂ) :=
  ⟨coordinateReflection k, by
    constructor <;> rw [coordinateReflection_star, coordinateReflection_mul_self]⟩

/-- Conjugation by a coordinate reflection applies the corresponding row and column signs. -/
lemma coordinateReflection_conj_apply (k : ι) (X : CStarMatrix ι ι ℂ) (i j : ι) :
    (coordinateReflection k * X * star (coordinateReflection k)) i j =
      coordinateSign k i * X i j * coordinateSign k j := by
  rw [coordinateReflection_star]
  change ((Matrix.diagonal (coordinateSign k) *
    CStarMatrix.ofMatrix.symm X) * Matrix.diagonal (coordinateSign k)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

/-- Coordinate-reflection conjugation fixes every diagonal matrix. -/
lemma coordinateReflection_fixes_diagonal (k : ι) (d : ι → ℂ) :
    coordinateReflection k * CStarMatrix.ofMatrix (Matrix.diagonal d) *
      star (coordinateReflection k) = CStarMatrix.ofMatrix (Matrix.diagonal d) := by
  ext i j
  rw [coordinateReflection_conj_apply]
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k <;> simp [coordinateSign, hik]
  · simp [Matrix.diagonal, hij]

/-- Coordinatewise sign reflection agrees with conjugation by its diagonal unitary. -/
lemma coordinateReflection_conj_eq_reflect (k : ι) (X : CStarMatrix ι ι ℂ) :
    coordinateReflection k * X * star (coordinateReflection k) = coordinateReflect k X := by
  ext i j
  rw [coordinateReflection_conj_apply]
  rfl

omit [Fintype ι] in
/-- Finite pinching preserves a convex reflection-invariant domain. -/
lemma pinchSet_mem_of_convex_of_reflect
    (S : Set (CStarMatrix ι ι ℂ)) (hconv : Convex ℝ S)
    (hmem : ∀ k X, X ∈ S → coordinateReflect k X ∈ S)
    (X : CStarMatrix ι ι ℂ) (hX : X ∈ S) (s : Finset ι) : pinchSet s X ∈ S := by
  induction s using Finset.induction_on with
  | empty => simpa using hX
  | @insert k s hks ih =>
    rw [pinchSet_insert]
    exact hconv ih (hmem k _ ih) (by norm_num) (by norm_num) (by norm_num)

/-- The equality case for the Lieb functional when its arguments commute. -/
lemma liebTraceFunctional_eq_trace_exp_mul_of_commute
    {H X : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H) (hX : IsStrictlyPositive X)
    (hcomm : Commute H X) :
    liebTraceFunctional H X = (cstarMatrixTrace (NormedSpace.exp H * X)).re := by
  have hlogcomm : Commute H (CFC.log X) := by
    unfold CFC.log
    exact (hcomm.symm.cfc_real Real.log).symm
  rw [liebTraceFunctional_eq_normedSpace_exp hH,
    NormedSpace.exp_add_of_commute hlogcomm,
    cstarMatrix_normedSpace_exp_log_of_isStrictlyPositive X hX]

/-- Exponentiating a diagonal complex matrix exponentiates each diagonal entry. -/
lemma exp_diagonal (d : ι → ℂ) :
    NormedSpace.exp (CStarMatrix.ofMatrix (Matrix.diagonal d)) =
      CStarMatrix.ofMatrix (Matrix.diagonal (fun i => NormedSpace.exp (d i))) := by
  have hm := NormedSpace.map_exp (cstarMatrixDiagonalStarAlgHom ι)
    (cstarMatrixDiagonalStarAlgHom_continuous (ι := ι)) d
  simpa [cstarMatrixDiagonalStarAlgHom, Pi.exp_def] using hm.symm

/-- A diagonal left factor makes the trace depend only on the right factor’s diagonal. -/
lemma trace_diagonal_mul_pinch (d : ι → ℂ) (X : CStarMatrix ι ι ℂ) :
    cstarMatrixTrace (CStarMatrix.ofMatrix (Matrix.diagonal d) * pinchSet Finset.univ X) =
      cstarMatrixTrace (CStarMatrix.ofMatrix (Matrix.diagonal d) * X) := by
  rw [pinchSet_univ]
  apply Finset.sum_congr rfl
  intro i hi
  change (Matrix.diagonal d * Matrix.diagonal (fun i => X i i)) i i =
    (Matrix.diagonal d * CStarMatrix.ofMatrix.symm X) i i
  simp

/-- The full noncommutative inequality with the fixed matrix diagonal. The other
matrix is arbitrary strictly positive and need not commute with the fixed one. -/
lemma liebTraceFunctional_le_trace_exp_mul_of_diagonal
    (d : ι → ℂ)
    (hH : IsSelfAdjoint (CStarMatrix.ofMatrix (Matrix.diagonal d)))
    {X : CStarMatrix ι ι ℂ} (hX : IsStrictlyPositive X) :
    liebTraceFunctional (CStarMatrix.ofMatrix (Matrix.diagonal d)) X ≤
      (cstarMatrixTrace (NormedSpace.exp (CStarMatrix.ofMatrix (Matrix.diagonal d)) * X)).re := by
  let H : CStarMatrix ι ι ℂ := CStarMatrix.ofMatrix (Matrix.diagonal d)
  let S := strictPositiveCStarMatrixCone (ι := ι)
  have hconc : ConcaveOn ℝ S (liebTraceFunctional H) := liebTraceConcavityTarget_all hH
  have hmem : ∀ k M, M ∈ S → coordinateReflect k M ∈ S := by
    intro k M hM
    rw [← coordinateReflection_conj_eq_reflect]
    exact cstarMatrix_unitary_conj_isStrictlyPositive (coordinateReflectionUnitary k) hM
  have hinv : ∀ k M, M ∈ S → liebTraceFunctional H (coordinateReflect k M) =
      liebTraceFunctional H M := by
    intro k M hM
    rw [← coordinateReflection_conj_eq_reflect]
    have hi := liebTraceFunctional_unitary_conj (coordinateReflectionUnitary k) hH hM
    change liebTraceFunctional (coordinateReflection k * H * star (coordinateReflection k))
      (coordinateReflection k * M * star (coordinateReflection k)) = _ at hi
    rw [coordinateReflection_fixes_diagonal k d] at hi
    exact hi
  have hineq := concave_le_diagonal_of_coordinateReflect_invariant S
    (liebTraceFunctional H) hconc hmem hinv X hX
  let D := pinchSet Finset.univ X
  have hD : IsStrictlyPositive D := pinchSet_mem_of_convex_of_reflect S hconc.1 hmem X hX _
  have hcomm : Commute H D := by
    dsimp [H, D]
    rw [pinchSet_univ]
    change Matrix.diagonal d * Matrix.diagonal (fun i => X i i) =
      Matrix.diagonal (fun i => X i i) * Matrix.diagonal d
    simp [Matrix.diagonal_mul_diagonal, mul_comm]
  have hFD := liebTraceFunctional_eq_trace_exp_mul_of_commute hH hD hcomm
  have htr : cstarMatrixTrace (NormedSpace.exp H * D) =
      cstarMatrixTrace (NormedSpace.exp H * X) := by
    dsimp [H, D]
    rw [exp_diagonal]
    exact trace_diagonal_mul_pinch _ X
  change liebTraceFunctional H X ≤ _
  calc
    liebTraceFunctional H X ≤ liebTraceFunctional H D := by simpa [D] using hineq
    _ = (cstarMatrixTrace (NormedSpace.exp H * X)).re := by rw [hFD, htr]

/-- The normed-algebra exponential respects unitary conjugation. -/
lemma exp_unitary_conj (u : unitary (CStarMatrix ι ι ℂ))
    (T : CStarMatrix ι ι ℂ) :
    NormedSpace.exp ((u : CStarMatrix ι ι ℂ) * T * star (u : CStarMatrix ι ι ℂ)) =
      (u : CStarMatrix ι ι ℂ) * NormedSpace.exp T * star (u : CStarMatrix ι ι ℂ) := by
  simpa using! NormedSpace.exp_units_conj (Unitary.toUnits u) T

/-- Transfer a unitary matrix to the C-star matrix type without changing its entries. -/
def matrixUnitaryToCStar (u : unitary (Matrix ι ι ℂ)) : unitary (CStarMatrix ι ι ℂ) :=
  ⟨CStarMatrix.ofMatrix (u : Matrix ι ι ℂ), by
    change star (u : Matrix ι ι ℂ) * u = 1 ∧ (u : Matrix ι ι ℂ) * star u = 1
    exact u.property⟩

/-- Lieb concavity and finite pinching bound the Lieb trace functional by
`Re tr(exp H * X)` for arbitrary self-adjoint `H` and strictly positive `X`. -/
theorem liebTraceFunctional_le_trace_exp_mul
    {H X : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H) (hX : IsStrictlyPositive X) :
    liebTraceFunctional H X ≤ (cstarMatrixTrace (NormedSpace.exp H * X)).re := by
  have hHm : Matrix.IsHermitian (CStarMatrix.ofMatrix.symm H) :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr hH
  let u := matrixUnitaryToCStar (star hHm.eigenvectorUnitary)
  let Hd := (u : CStarMatrix ι ι ℂ) * H * star (u : CStarMatrix ι ι ℂ)
  let Xd := (u : CStarMatrix ι ι ℂ) * X * star (u : CStarMatrix ι ι ℂ)
  have hHd : IsSelfAdjoint Hd := hH.conjugate _
  have hXd : IsStrictlyPositive Xd := cstarMatrix_unitary_conj_isStrictlyPositive u hX
  have hdiag : Hd = CStarMatrix.ofMatrix
      (Matrix.diagonal (fun i => (hHm.eigenvalues i : ℂ))) := by
    change (star (hHm.eigenvectorUnitary : Matrix ι ι ℂ)) *
        CStarMatrix.ofMatrix.symm H *
        star (star (hHm.eigenvectorUnitary : Matrix ι ι ℂ)) = _
    simpa [Unitary.conjStarAlgAut_star_apply] using! hHm.conjStarAlgAut_star_eigenvectorUnitary
  have hineq : liebTraceFunctional Hd Xd ≤
      (cstarMatrixTrace (NormedSpace.exp Hd * Xd)).re := by
    rw [hdiag] at hHd ⊢
    exact liebTraceFunctional_le_trace_exp_mul_of_diagonal _ hHd hXd
  calc
    liebTraceFunctional H X = liebTraceFunctional Hd Xd :=
      (liebTraceFunctional_unitary_conj u hH hX).symm
    _ ≤ (cstarMatrixTrace (NormedSpace.exp Hd * Xd)).re := hineq
    _ = (cstarMatrixTrace (NormedSpace.exp H * X)).re := by
      dsimp [Hd, Xd]
      rw [exp_unitary_conj]
      have hprod :
          ((u : CStarMatrix ι ι ℂ) * NormedSpace.exp H * star (u : CStarMatrix ι ι ℂ)) *
            ((u : CStarMatrix ι ι ℂ) * X * star (u : CStarMatrix ι ι ℂ)) =
          (u : CStarMatrix ι ι ℂ) * (NormedSpace.exp H * X) *
            star (u : CStarMatrix ι ι ℂ) := by
        calc
          _ = (u : CStarMatrix ι ι ℂ) * NormedSpace.exp H *
              (star (u : CStarMatrix ι ι ℂ) * (u : CStarMatrix ι ι ℂ)) *
              X * star (u : CStarMatrix ι ι ℂ) := by simp only [mul_assoc]
          _ = _ := by rw [Unitary.coe_star_mul_self]; simp [mul_assoc]
      rw [hprod, trace_unitary_conj]

/-- Golden–Thompson inequality for arbitrary self-adjoint finite complex
C-star matrices. The conclusion compares real parts of ordinary traces. -/
theorem trace_exp_add_le_trace_exp_mul_exp
    {A B : CStarMatrix ι ι ℂ} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    (cstarMatrixTrace (NormedSpace.exp (A + B))).re ≤
      (cstarMatrixTrace (NormedSpace.exp A * NormedSpace.exp B)).re := by
  have hX := cstarMatrix_normedSpace_exp_isStrictlyPositive_of_isSelfAdjoint B hB
  have hi := liebTraceFunctional_le_trace_exp_mul hA hX
  rw [liebTraceFunctional_eq_normedSpace_exp hA,
    cstarMatrix_log_normedSpace_exp_of_isSelfAdjoint B hB] at hi
  exact hi

open scoped Matrix.Norms.L2Operator

/-- The real symmetric restriction, with ordinary matrix exponential and trace. -/
theorem real_trace_exp_add_le_trace_exp_mul_exp
    (A B : Matrix ι ι ℝ) (hA : IsSymmetricFiniteMatrix A) (hB : IsSymmetricFiniteMatrix B) :
    Matrix.trace (NormedSpace.exp (A + B)) ≤
      Matrix.trace (NormedSpace.exp A * NormedSpace.exp B) := by
  have hi := trace_exp_add_le_trace_exp_mul_exp
    (finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric A hA)
    (finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric B hB)
  rw [← finiteComplexCStarMatrix_add,
    cstarMatrixTrace_normed_exp_finiteComplexCStarMatrix_re,
    ← finiteComplexCStarMatrix_finiteMatrixExp A,
    ← finiteComplexCStarMatrix_finiteMatrixExp B,
    ← finiteComplexCStarMatrix_mul,
    cstarMatrixTrace_finiteComplexCStarMatrix_re] at hi
  simpa only [finiteTrace, Matrix.trace, finiteMatrixExp, finiteMatMul, Matrix.mul_apply] using! hi

end NumStability.MatrixInequalities.GoldenThompson
end
