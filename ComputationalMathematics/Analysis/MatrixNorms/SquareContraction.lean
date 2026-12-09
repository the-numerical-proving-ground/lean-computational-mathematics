import ComputationalMathematics.Analysis.MatrixNorms.UnitarilyInvariant

/-! # Square contractions and unitary-invariant norm product bounds

The SVD midpoint construction is extracted unchanged from the Problem
6.5 development. Historical declaration names are preserved for compatibility.
-/
namespace NumStability
open scoped BigOperators
open scoped ComplexOrder
open ENNReal

/-- Positive scalar phase used in the square-contraction midpoint route for
     If `0 <= s <= 1`, then this complex number is unitary
    and its real midpoint with the negative phase is `s`. -/
noncomputable def positiveUnitPhase (s : ℝ) : ℂ :=
  (s : ℂ) + Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ)

/-- Negative scalar phase paired with `positiveUnitPhase`. -/
noncomputable def PhaseMinus (s : ℝ) : ℂ :=
  (s : ℂ) - Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ)

theorem phase_midpoint (s : ℝ) :
    (1 / 2 : ℂ) *
        (positiveUnitPhase s + PhaseMinus s) =
      (s : ℂ) := by
  simp [positiveUnitPhase, PhaseMinus]
  ring

theorem phasePlus_normSq_eq_one
    {s : ℝ} (hs0 : 0 <= s) (hs1 : s <= 1) :
    Complex.normSq (positiveUnitPhase s) = 1 := by
  have hs_sq_le_one : s ^ 2 <= 1 := by nlinarith
  have hrad : 0 <= 1 - s ^ 2 := sub_nonneg.mpr hs_sq_le_one
  calc
    Complex.normSq (positiveUnitPhase s)
        = s ^ 2 + (Real.sqrt (1 - s ^ 2)) ^ 2 := by
          simp [positiveUnitPhase, Complex.normSq_apply, pow_two]
    _ = 1 := by
          rw [Real.sq_sqrt hrad]
          ring

theorem phaseMinus_normSq_eq_one
    {s : ℝ} (hs0 : 0 <= s) (hs1 : s <= 1) :
    Complex.normSq (PhaseMinus s) = 1 := by
  have hs_sq_le_one : s ^ 2 <= 1 := by nlinarith
  have hrad : 0 <= 1 - s ^ 2 := sub_nonneg.mpr hs_sq_le_one
  calc
    Complex.normSq (PhaseMinus s)
        = s ^ 2 + (Real.sqrt (1 - s ^ 2)) ^ 2 := by
          simp [PhaseMinus, Complex.normSq_apply, pow_two]
    _ = 1 := by
          rw [Real.sq_sqrt hrad]
          ring

theorem phasePlus_star_mul_self
    {s : ℝ} (hs0 : 0 <= s) (hs1 : s <= 1) :
    star (positiveUnitPhase s) * positiveUnitPhase s = 1 := by
  have hnorm := phasePlus_normSq_eq_one hs0 hs1
  have hstar :
      star (positiveUnitPhase s) * positiveUnitPhase s =
        (Complex.normSq (positiveUnitPhase s) : ℂ) := by
    simpa using (Complex.normSq_eq_conj_mul_self
      (z := positiveUnitPhase s)).symm
  rw [hstar, hnorm]
  norm_num

theorem phaseMinus_star_mul_self
    {s : ℝ} (hs0 : 0 <= s) (hs1 : s <= 1) :
    star (PhaseMinus s) * PhaseMinus s = 1 := by
  have hnorm := phaseMinus_normSq_eq_one hs0 hs1
  have hstar :
      star (PhaseMinus s) * PhaseMinus s =
        (Complex.normSq (PhaseMinus s) : ℂ) := by
    simpa using (Complex.normSq_eq_conj_mul_self
      (z := PhaseMinus s)).symm
  rw [hstar, hnorm]
  norm_num

/-- Monomial matrix with one possibly nonzero unit-modulus phase in each
    column, placed in row `q i`. This is the permutation-aware replacement for
    a literal diagonal phase matrix when the local SVD target basis uses an
    arbitrary left-basis extension. -/
noncomputable def MonomialMatrix
    {ι : Type*} [DecidableEq ι]
    (q : Equiv.Perm ι) (z : ι -> ℂ) : Matrix ι ι ℂ :=
  fun k i => if k = q i then z i else 0

theorem complexMatrixSVDFinDiagonalCoordinateMatrix_eq_monomial_of_perm
    {n : ℕ} (A : CMatrix n n)
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (hcontains :
      ∀ i : Fin n, complexMatrixSingularValue A i ≠ 0 →
        ∃ k : Fin n, b k = complexMatrixLeftSingularVector A i)
    (q : Equiv.Perm (Fin n))
    (hq :
      ∀ i : {i : Fin n // complexMatrixSingularValue A i ≠ 0},
        q i.1 = complexMatrixLeftSingularVectorBasisIndex A b hcontains i) :
    complexMatrixSVDFinDiagonalCoordinateMatrix A b =
      MonomialMatrix q
        (fun i => (complexMatrixSingularValue A i : ℂ)) := by
  classical
  ext k i
  rw [complexMatrixSVDFinDiagonalCoordinateMatrix_apply]
  by_cases hσ : complexMatrixSingularValue A i = 0
  · rw [ite_eq_left hσ]
    simp [MonomialMatrix, hσ]
  · rw [ite_eq_right hσ]
    have hq_i := hq ⟨i, hσ⟩
    have hidx_apply :
        b (complexMatrixLeftSingularVectorBasisIndex A b hcontains ⟨i, hσ⟩) =
          complexMatrixLeftSingularVector A i :=
      complexMatrixLeftSingularVectorBasisIndex_apply A b hcontains ⟨i, hσ⟩
    by_cases hk : b k = complexMatrixLeftSingularVector A i
    · rw [ite_eq_left hk]
      have hb_inj : Function.Injective b :=
        b.orthonormal.linearIndependent.injective
      have hk_idx :
          k = complexMatrixLeftSingularVectorBasisIndex A b hcontains ⟨i, hσ⟩ :=
        hb_inj (hk.trans hidx_apply.symm)
      have hkq : k = q i := hk_idx.trans hq_i.symm
      simp [MonomialMatrix, hkq]
    · rw [ite_eq_right hk]
      have hkq : k ≠ q i := by
        intro hkq
        apply hk
        calc
          b k = b (complexMatrixLeftSingularVectorBasisIndex A b hcontains ⟨i, hσ⟩) := by
            rw [hkq, hq_i]
          _ = complexMatrixLeftSingularVector A i := hidx_apply
      simp [MonomialMatrix, hkq]

theorem complexMatrixSVDFinDiagonalCoordinateMatrix_eq_monomial_basisPerm
    {n : ℕ} (A : CMatrix n n)
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (hcontains :
      ∀ i : Fin n, complexMatrixSingularValue A i ≠ 0 →
        ∃ k : Fin n, b k = complexMatrixLeftSingularVector A i) :
    complexMatrixSVDFinDiagonalCoordinateMatrix A b =
      MonomialMatrix
        (complexMatrixLeftSingularVectorBasisPerm A b hcontains)
        (fun i => (complexMatrixSingularValue A i : ℂ)) :=
  complexMatrixSVDFinDiagonalCoordinateMatrix_eq_monomial_of_perm
    A b hcontains (complexMatrixLeftSingularVectorBasisPerm A b hcontains)
    (fun i => complexMatrixLeftSingularVectorBasisPerm_apply_nonzero A b hcontains i)

theorem star_mul_monomialMatrix_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Equiv.Perm ι) (z : ι -> ℂ) (i j : ι) :
    (star (MonomialMatrix q z) *
        MonomialMatrix q z) i j =
      if i = j then star (z i) * z i else 0 := by
  classical
  let M : Matrix ι ι ℂ := MonomialMatrix q z
  change (∑ k : ι, (star M) i k * M k j) =
    if i = j then star (z i) * z i else 0
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    calc
      (∑ k : ι, (star M) i k * M k i)
          = ∑ k : ι, if k = q i then star (z i) * z i else 0 := by
            apply Finset.sum_congr rfl
            intro k _hk
            by_cases hk : k = q i
            · simp [M, MonomialMatrix, hk]
            · simp [M, MonomialMatrix, hk]
      _ = star (z i) * z i := by simp
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero ?_
    intro k _hk
    have hqij : q i ≠ q j := fun h => hij (q.injective h)
    by_cases hki : k = q i
    · by_cases hkj : k = q j
      · have : i = j := q.injective (by rw [← hki, hkj])
        contradiction
      · simp [M, MonomialMatrix, hki, hqij]
    · simp [M, MonomialMatrix, hki]

theorem MonomialMatrix_mem_unitaryGroup
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Equiv.Perm ι) (z : ι -> ℂ)
    (hz : ∀ i, star (z i) * z i = 1) :
    MonomialMatrix q z ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [star_mul_monomialMatrix_apply]
  by_cases hij : i = j
  · subst j
    simpa using hz i
  · simp [hij]

theorem MonomialMatrix_midpoint
    {ι : Type*} [DecidableEq ι]
    (q : Equiv.Perm ι) (a b c : ι -> ℂ)
    (h : ∀ i, c i = (1 / 2 : ℂ) * (a i + b i)) :
    MonomialMatrix q c =
      ((1 / 2 : ℂ) •
        ((MonomialMatrix q a :
          Matrix ι ι ℂ) + MonomialMatrix q b)) := by
  ext k i
  by_cases hk : k = q i
  · simp [MonomialMatrix, hk, h i, mul_add]
  · simp [MonomialMatrix, hk]

theorem MonomialPhasePlus_mem_unitaryGroup
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Equiv.Perm ι) (s : ι -> ℝ)
    (hs0 : ∀ i, 0 <= s i) (hs1 : ∀ i, s i <= 1) :
    MonomialMatrix q (fun i => positiveUnitPhase (s i)) ∈
      Matrix.unitaryGroup ι ℂ :=
  MonomialMatrix_mem_unitaryGroup q
    (fun i => positiveUnitPhase (s i))
    (fun i => phasePlus_star_mul_self (hs0 i) (hs1 i))

theorem MonomialPhaseMinus_mem_unitaryGroup
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Equiv.Perm ι) (s : ι -> ℝ)
    (hs0 : ∀ i, 0 <= s i) (hs1 : ∀ i, s i <= 1) :
    MonomialMatrix q (fun i => PhaseMinus (s i)) ∈
      Matrix.unitaryGroup ι ℂ :=
  MonomialMatrix_mem_unitaryGroup q
    (fun i => PhaseMinus (s i))
    (fun i => phaseMinus_star_mul_self (hs0 i) (hs1 i))

theorem MonomialPhase_midpoint
    {ι : Type*} [DecidableEq ι]
    (q : Equiv.Perm ι) (s : ι -> ℝ) :
    MonomialMatrix q (fun i => (s i : ℂ)) =
      ((1 / 2 : ℂ) •
        ((MonomialMatrix q
            (fun i => positiveUnitPhase (s i)) :
          Matrix ι ι ℂ) +
          MonomialMatrix q
            (fun i => PhaseMinus (s i)))) :=
  MonomialMatrix_midpoint q
    (fun i => positiveUnitPhase (s i))
    (fun i => PhaseMinus (s i))
    (fun i => (s i : ℂ))
    (fun i => (phase_midpoint (s i)).symm)

theorem sandwich_monomialPhase_midpoint
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (q : Equiv.Perm ι) (s : ι -> ℝ) :
    A * MonomialMatrix q (fun i => (s i : ℂ)) * B =
      ((1 / 2 : ℂ) •
        (A * MonomialMatrix q
            (fun i => positiveUnitPhase (s i)) * B +
          A * MonomialMatrix q
            (fun i => PhaseMinus (s i)) * B)) := by
  rw [MonomialPhase_midpoint q s]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_add, Matrix.add_mul]

theorem svdMonomial_midpoint
    {n : ℕ} (L : CMatrix n n)
    (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (Sigma : Matrix (Fin n) (Fin n) ℂ)
    (q : Equiv.Perm (Fin n)) (s : Fin n -> ℝ)
    (hSigma :
      Sigma = MonomialMatrix q (fun i => (s i : ℂ)))
    (hs0 : ∀ i, 0 <= s i) (hs1 : ∀ i, s i <= 1)
    (hfact :
      (U : Matrix (Fin n) (Fin n) ℂ) * Sigma *
          star (V : Matrix (Fin n) (Fin n) ℂ) =
        (L : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ Wp Wm : Matrix.unitaryGroup (Fin n) ℂ,
      L = fun i j =>
        (1 / 2 : ℂ) *
          ((Wp : Matrix (Fin n) (Fin n) ℂ) i j +
            (Wm : Matrix (Fin n) (Fin n) ℂ) i j) := by
  let Zp : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨MonomialMatrix q
        (fun i => positiveUnitPhase (s i)),
      MonomialPhasePlus_mem_unitaryGroup q s hs0 hs1⟩
  let Zm : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨MonomialMatrix q
        (fun i => PhaseMinus (s i)),
      MonomialPhaseMinus_mem_unitaryGroup q s hs0 hs1⟩
  let Wp : Matrix.unitaryGroup (Fin n) ℂ := U * Zp * star V
  let Wm : Matrix.unitaryGroup (Fin n) ℂ := U * Zm * star V
  refine ⟨Wp, Wm, ?_⟩
  have hmat :
      (L : Matrix (Fin n) (Fin n) ℂ) =
        ((1 / 2 : ℂ) •
          ((Wp : Matrix (Fin n) (Fin n) ℂ) +
            (Wm : Matrix (Fin n) (Fin n) ℂ))) := by
    calc
      (L : Matrix (Fin n) (Fin n) ℂ)
          = (U : Matrix (Fin n) (Fin n) ℂ) * Sigma *
              star (V : Matrix (Fin n) (Fin n) ℂ) := hfact.symm
      _ = (U : Matrix (Fin n) (Fin n) ℂ) *
            MonomialMatrix q (fun i => (s i : ℂ)) *
              star (V : Matrix (Fin n) (Fin n) ℂ) := by
            rw [hSigma]
      _ = ((1 / 2 : ℂ) •
          ((U : Matrix (Fin n) (Fin n) ℂ) *
              MonomialMatrix q
                (fun i => positiveUnitPhase (s i)) *
                star (V : Matrix (Fin n) (Fin n) ℂ) +
            (U : Matrix (Fin n) (Fin n) ℂ) *
              MonomialMatrix q
                (fun i => PhaseMinus (s i)) *
                star (V : Matrix (Fin n) (Fin n) ℂ))) :=
            sandwich_monomialPhase_midpoint
              (U : Matrix (Fin n) (Fin n) ℂ)
              (star (V : Matrix (Fin n) (Fin n) ℂ)) q s
      _ = ((1 / 2 : ℂ) •
          ((Wp : Matrix (Fin n) (Fin n) ℂ) +
            (Wm : Matrix (Fin n) (Fin n) ℂ))) := by
            rfl
  ext i j
  simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hmat

theorem svdBasisPerm_midpoint
    {n : ℕ} (L : CMatrix n n)
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (hcontains :
      ∀ i : Fin n, complexMatrixSingularValue L i ≠ 0 →
        ∃ k : Fin n, b k = complexMatrixLeftSingularVector L i)
    (q : Equiv.Perm (Fin n))
    (hq :
      ∀ i : {i : Fin n // complexMatrixSingularValue L i ≠ 0},
        q i.1 = complexMatrixLeftSingularVectorBasisIndex L b hcontains i)
    (hL : complexMatrixOp2 L <= 1) :
    ∃ Wp Wm : Matrix.unitaryGroup (Fin n) ℂ,
      L = fun i j =>
        (1 / 2 : ℂ) *
          ((Wp : Matrix (Fin n) (Fin n) ℂ) i j +
            (Wm : Matrix (Fin n) (Fin n) ℂ) i j) :=
  svdMonomial_midpoint L
    (complexMatrixSVDLeftUnitary b) (complexMatrixSVDRightUnitary L)
    (complexMatrixSVDFinDiagonalCoordinateMatrix L b) q
    (fun i => complexMatrixSingularValue L i)
    (complexMatrixSVDFinDiagonalCoordinateMatrix_eq_monomial_of_perm
      L b hcontains q hq)
    (fun i => complexMatrixSingularValue_nonneg L i)
    (fun i => (complexMatrixSingularValue_le_complexMatrixOp2 L i).trans hL)
    (complexMatrixSVDUnitary_diagonal_eq L b hcontains)

theorem svdBasis_midpoint
    {n : ℕ} (L : CMatrix n n)
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (hcontains :
      ∀ i : Fin n, complexMatrixSingularValue L i ≠ 0 →
        ∃ k : Fin n, b k = complexMatrixLeftSingularVector L i)
    (hL : complexMatrixOp2 L <= 1) :
    ∃ Wp Wm : Matrix.unitaryGroup (Fin n) ℂ,
      L = fun i j =>
        (1 / 2 : ℂ) *
          ((Wp : Matrix (Fin n) (Fin n) ℂ) i j +
            (Wm : Matrix (Fin n) (Fin n) ℂ) i j) :=
  svdBasisPerm_midpoint L b hcontains
    (complexMatrixLeftSingularVectorBasisPerm L b hcontains)
    (fun i => complexMatrixLeftSingularVectorBasisPerm_apply_nonzero L b hcontains i)
    hL

theorem complexSquareContractionMidpointProperty (n : ℕ) :
    ComplexSquareContractionMidpointProperty n := by
  intro L hL
  obtain ⟨b, hcontains⟩ :=
    exists_complexMatrixLeftSingularVector_fin_orthonormalBasis_extension L
  exact svdBasis_midpoint L b hcontains hL

/-- A bare fixed-shape unitarily invariant norm is a fixed-shape
    operator-ideal norm, using the checked SVD midpoint theorem above. -/
noncomputable def ComplexMatrixFixedUnitaryInvariantNorm.toOperatorIdealNormOfSVD
    {m n : ℕ} (ξ : ComplexMatrixFixedUnitaryInvariantNorm m n) :
    ComplexMatrixFixedOperatorIdealNorm m n :=
  ξ.toOperatorIdealNorm
    (complexSquareContractionMidpointProperty m)
    (complexSquareContractionMidpointProperty n)


end NumStability
