import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.VaryingBlocks.SchurComplement

/-!
# Recursive unequal-block LU factorization

Recursive construction and reconstruction results for varying block orders.
-/

namespace NumStability

open scoped BigOperators Matrix

noncomputable section

/-- One Schur step's block unit-lower factor. -/
noncomputable def VaryingStepL {r : ℕ} {rs : List ℕ}
    (A : Matrix (VaryingBlockIndex (r :: rs))
      (VaryingBlockIndex (r :: rs)) ℝ)
    (Ls : Matrix (Fin (List.foldr (fun r n => r + n) 0 rs))
      (Fin (List.foldr (fun r n => r + n) 0 rs)) ℝ) :
    Matrix (VaryingBlockIndex (r :: rs))
      (VaryingBlockIndex (r :: rs)) ℝ :=
  let Ab := VaryingToBlocks A
  VaryingFromBlocks 1 0
    (Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹) Ls

/-- One Schur step's block-upper factor. -/
noncomputable def VaryingStepU {r : ℕ} {rs : List ℕ}
    (A : Matrix (VaryingBlockIndex (r :: rs))
      (VaryingBlockIndex (r :: rs)) ℝ)
    (Us : Matrix (Fin (List.foldr (fun r n => r + n) 0 rs))
      (Fin (List.foldr (fun r n => r + n) 0 rs)) ℝ) :
    Matrix (VaryingBlockIndex (r :: rs))
      (VaryingBlockIndex (r :: rs)) ℝ :=
  let Ab := VaryingToBlocks A
  VaryingFromBlocks Ab.toBlocks₁₁ Ab.toBlocks₁₂ 0 Us

/-- The unequal-order Schur construction multiplies back to the original
matrix. -/
theorem VaryingStep_mul {r : ℕ} {rs : List ℕ}
    (A : Matrix (VaryingBlockIndex (r :: rs))
      (VaryingBlockIndex (r :: rs)) ℝ)
    (Ls Us : Matrix (Fin (List.foldr (fun r n => r + n) 0 rs))
      (Fin (List.foldr (fun r n => r + n) 0 rs)) ℝ)
    (hdet : Matrix.det (VaryingToBlocks A).toBlocks₁₁ ≠ 0)
    (htail : Ls * Us = VaryingSchur A) :
    VaryingStepL A Ls * VaryingStepU A Us = A := by
  have hunit : IsUnit (Matrix.det (VaryingToBlocks A).toBlocks₁₁) :=
    isUnit_iff_ne_zero.mpr hdet
  apply (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm).injective
  change VaryingToBlocks
      (VaryingStepL A Ls * VaryingStepU A Us) =
    VaryingToBlocks A
  rw [show VaryingToBlocks
      (VaryingStepL A Ls * VaryingStepU A Us) =
        VaryingToBlocks (VaryingStepL A Ls) *
          VaryingToBlocks (VaryingStepU A Us) by
    simpa only using VaryingToBlocks_mul
      (r := r) (n := rs.sum)
      (VaryingStepL A Ls) (VaryingStepU A Us)]
  simp only [VaryingStepL, VaryingStepU]
  rw [VaryingToBlocks_fromBlocks,
    VaryingToBlocks_fromBlocks, Matrix.fromBlocks_multiply]
  have htail' : Ls * Us =
      (VaryingToBlocks A).toBlocks₂₂ -
        (VaryingToBlocks A).toBlocks₂₁ *
          (VaryingToBlocks A).toBlocks₁₁⁻¹ *
            (VaryingToBlocks A).toBlocks₁₂ := by
    simpa only [VaryingSchur] using htail
  have hinv : (VaryingToBlocks A).toBlocks₁₁⁻¹ *
      (VaryingToBlocks A).toBlocks₁₁ = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  rw [← Matrix.fromBlocks_toBlocks (VaryingToBlocks A)]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁]
  rw [Matrix.fromBlocks_inj]
  constructor
  · ext i j
    simp
  constructor
  · have hz : (0 : Matrix (Fin r)
        (Fin (List.foldr (fun r n => r + n) 0 rs)) ℝ) * Us = 0 :=
      Matrix.zero_mul Us
    change (1 : Matrix (Fin r) (Fin r) ℝ) *
          (VaryingToBlocks A).toBlocks₁₂ +
        (0 : Matrix (Fin r)
          (Fin (List.foldr (fun r n => r + n) 0 rs)) ℝ) * Us =
      (VaryingToBlocks A).toBlocks₁₂
    rw [Matrix.one_mul, hz, add_zero]
  constructor
  · have hz : Ls * (0 : Matrix
        (Fin (List.foldr (fun r n => r + n) 0 rs)) (Fin r) ℝ) = 0 :=
      Matrix.mul_zero Ls
    have hmain :
        (VaryingToBlocks A).toBlocks₂₁ *
            (VaryingToBlocks A).toBlocks₁₁⁻¹ *
              (VaryingToBlocks A).toBlocks₁₁ =
          (VaryingToBlocks A).toBlocks₂₁ := by
      calc
        _ = (VaryingToBlocks A).toBlocks₂₁ *
              ((VaryingToBlocks A).toBlocks₁₁⁻¹ *
                (VaryingToBlocks A).toBlocks₁₁) :=
            Matrix.mul_assoc _ _ _
        _ = (VaryingToBlocks A).toBlocks₂₁ * 1 :=
          congrArg _ hinv
        _ = _ := Matrix.mul_one _
    change (VaryingToBlocks A).toBlocks₂₁ *
          (VaryingToBlocks A).toBlocks₁₁⁻¹ *
            (VaryingToBlocks A).toBlocks₁₁ +
        Ls * (0 : Matrix
          (Fin (List.foldr (fun r n => r + n) 0 rs)) (Fin r) ℝ) =
      (VaryingToBlocks A).toBlocks₂₁
    rw [hz, add_zero]
    exact hmain
  · calc
      ((VaryingToBlocks A).toBlocks₂₁ *
            (VaryingToBlocks A).toBlocks₁₁⁻¹ *
              (VaryingToBlocks A).toBlocks₁₂ :
          Matrix (Fin (List.foldr (fun r n => r + n) 0 rs))
            (Fin (List.foldr (fun r n => r + n) 0 rs)) ℝ) + Ls * Us =
          (VaryingToBlocks A).toBlocks₂₁ *
            (VaryingToBlocks A).toBlocks₁₁⁻¹ *
              (VaryingToBlocks A).toBlocks₁₂ +
            ((VaryingToBlocks A).toBlocks₂₂ -
              (VaryingToBlocks A).toBlocks₂₁ *
                (VaryingToBlocks A).toBlocks₁₁⁻¹ *
                  (VaryingToBlocks A).toBlocks₁₂) :=
        congrArg _ htail'
      _ = (VaryingToBlocks A).toBlocks₂₂ := by abel

/-- Lift an exact unequal-order factorization of the Schur tail through one
block Gaussian-elimination step. -/
theorem VaryingBlockLUFactSpec.step {r : ℕ} {rs : List ℕ}
    (A : Matrix (VaryingBlockIndex (r :: rs))
      (VaryingBlockIndex (r :: rs)) ℝ)
    {Ls Us : Matrix (Fin (List.foldr (fun r n => r + n) 0 rs))
      (Fin (List.foldr (fun r n => r + n) 0 rs)) ℝ}
    (hdet : Matrix.det (VaryingToBlocks A).toBlocks₁₁ ≠ 0)
    (htail : VaryingBlockLUFactSpec rs
      (VaryingSchur A) Ls Us) :
    VaryingBlockLUFactSpec (r :: rs) A
      (VaryingStepL A Ls) (VaryingStepU A Us) := by
  refine ⟨?_, ?_, VaryingStep_mul A Ls Us hdet htail.product_eq⟩
  · simpa [VaryingStepL] using htail.lower
  · simpa [VaryingStepU] using htail.upper

/-- Uniqueness also lifts through an unequal-order Schur step. -/
theorem VaryingBlockLUFactSpec.eq_step_of_tail_unique
    {r : ℕ} {rs : List ℕ}
    (A : Matrix (VaryingBlockIndex (r :: rs))
      (VaryingBlockIndex (r :: rs)) ℝ)
    {Ls Us : Matrix (Fin (List.foldr (fun r n => r + n) 0 rs))
      (Fin (List.foldr (fun r n => r + n) 0 rs)) ℝ}
    (hdet : Matrix.det (VaryingToBlocks A).toBlocks₁₁ ≠ 0)
    (_htail : VaryingBlockLUFactSpec rs
      (VaryingSchur A) Ls Us)
    (hunique : ∀ L' U' : Matrix
        (Fin (List.foldr (fun r n => r + n) 0 rs))
        (Fin (List.foldr (fun r n => r + n) 0 rs)) ℝ,
      VaryingBlockLUFactSpec rs
        (VaryingSchur A) L' U' → L' = Ls ∧ U' = Us)
    {L U : Matrix (VaryingBlockIndex (r :: rs))
      (VaryingBlockIndex (r :: rs)) ℝ}
    (hLU : VaryingBlockLUFactSpec (r :: rs) A L U) :
    L = VaryingStepL A Ls ∧
      U = VaryingStepU A Us := by
  let Ab := VaryingToBlocks A
  let Lb := VaryingToBlocks L
  let Ub := VaryingToBlocks U
  have hLshape : Lb.toBlocks₁₁ = 1 ∧ Lb.toBlocks₁₂ = 0 ∧
      VaryingBlockUnitLower rs Lb.toBlocks₂₂ := by
    simpa only [VaryingBlockUnitLower] using hLU.lower
  have hUshape : Ub.toBlocks₂₁ = 0 ∧
      VaryingBlockUpper rs Ub.toBlocks₂₂ := by
    simpa only [VaryingBlockUpper] using hLU.upper
  have hblocks := VaryingProductBlocks
    (r := r) (n := List.foldr (fun r n => r + n) 0 rs)
    hLU.product_eq
  change
    Lb.toBlocks₁₁ * Ub.toBlocks₁₁ + Lb.toBlocks₁₂ * Ub.toBlocks₂₁ =
          Ab.toBlocks₁₁ ∧
      Lb.toBlocks₁₁ * Ub.toBlocks₁₂ + Lb.toBlocks₁₂ * Ub.toBlocks₂₂ =
          Ab.toBlocks₁₂ ∧
      Lb.toBlocks₂₁ * Ub.toBlocks₁₁ + Lb.toBlocks₂₂ * Ub.toBlocks₂₁ =
          Ab.toBlocks₂₁ ∧
      Lb.toBlocks₂₁ * Ub.toBlocks₁₂ + Lb.toBlocks₂₂ * Ub.toBlocks₂₂ =
          Ab.toBlocks₂₂ at hblocks
  have hU11 : Ub.toBlocks₁₁ = Ab.toBlocks₁₁ := by
    simpa [hLshape.1, hLshape.2.1, hUshape.1, Matrix.zero_mul] using hblocks.1
  have hU12 : Ub.toBlocks₁₂ = Ab.toBlocks₁₂ := by
    simpa [hLshape.1, hLshape.2.1, Matrix.zero_mul] using hblocks.2.1
  have hunit : IsUnit (Matrix.det Ab.toBlocks₁₁) :=
    isUnit_iff_ne_zero.mpr hdet
  have hrightInv : Ab.toBlocks₁₁ * Ab.toBlocks₁₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hL21 : Lb.toBlocks₂₁ = Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ := by
    have hprod : Lb.toBlocks₂₁ * Ab.toBlocks₁₁ = Ab.toBlocks₂₁ := by
      simpa [hU11, hUshape.1, Matrix.mul_zero] using hblocks.2.2.1
    calc
      Lb.toBlocks₂₁ = Lb.toBlocks₂₁ * 1 := (Matrix.mul_one _).symm
      _ = Lb.toBlocks₂₁ * (Ab.toBlocks₁₁ * Ab.toBlocks₁₁⁻¹) :=
        congrArg _ hrightInv.symm
      _ = (Lb.toBlocks₂₁ * Ab.toBlocks₁₁) * Ab.toBlocks₁₁⁻¹ := by
        rw [Matrix.mul_assoc]
      _ = Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ :=
        congrArg (fun X => X * Ab.toBlocks₁₁⁻¹) hprod
  have htailProd : Lb.toBlocks₂₂ * Ub.toBlocks₂₂ =
      VaryingSchur A := by
    have h22 := hblocks.2.2.2
    rw [hL21, hU12] at h22
    change Lb.toBlocks₂₂ * Ub.toBlocks₂₂ =
      Ab.toBlocks₂₂ - Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ * Ab.toBlocks₁₂
    calc
      Lb.toBlocks₂₂ * Ub.toBlocks₂₂ =
          (Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ * Ab.toBlocks₁₂ +
            Lb.toBlocks₂₂ * Ub.toBlocks₂₂) -
              Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ * Ab.toBlocks₁₂ := by abel
      _ = Ab.toBlocks₂₂ -
          Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ * Ab.toBlocks₁₂ :=
        congrArg (fun X => X -
          Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ * Ab.toBlocks₁₂) h22
  have htailSpec : VaryingBlockLUFactSpec rs
      (VaryingSchur A) Lb.toBlocks₂₂ Ub.toBlocks₂₂ :=
    ⟨hLshape.2.2, hUshape.2, htailProd⟩
  rcases hunique Lb.toBlocks₂₂ Ub.toBlocks₂₂ htailSpec with
    ⟨hL22, hU22⟩
  constructor
  · apply (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm).injective
    change Lb = VaryingToBlocks (VaryingStepL A Ls)
    simp only [VaryingStepL]
    rw [VaryingToBlocks_fromBlocks]
    rw [← Matrix.fromBlocks_toBlocks Lb, Matrix.fromBlocks_inj]
    exact ⟨hLshape.1, hLshape.2.1, hL21, hL22⟩
  · apply (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm).injective
    change Ub = VaryingToBlocks (VaryingStepU A Us)
    simp only [VaryingStepU]
    rw [VaryingToBlocks_fromBlocks]
    rw [← Matrix.fromBlocks_toBlocks Ub, Matrix.fromBlocks_inj]
    exact ⟨hU11, hU12, hUshape.1, hU22⟩

/-- Any full factorization with a nonsingular first pivot restricts to an
exact factorization of the unequal-order Schur tail. -/
theorem VaryingBlockLUFactSpec.schurTail_of_det
    {r : ℕ} {rs : List ℕ}
    {A L U : Matrix (VaryingBlockIndex (r :: rs))
      (VaryingBlockIndex (r :: rs)) ℝ}
    (hLU : VaryingBlockLUFactSpec (r :: rs) A L U)
    (hdet : Matrix.det (VaryingToBlocks A).toBlocks₁₁ ≠ 0) :
    VaryingBlockLUFactSpec rs (VaryingSchur A)
      (VaryingToBlocks L).toBlocks₂₂
      (VaryingToBlocks U).toBlocks₂₂ := by
  let Ab := VaryingToBlocks A
  let Lb := VaryingToBlocks L
  let Ub := VaryingToBlocks U
  have hLshape : Lb.toBlocks₁₁ = 1 ∧ Lb.toBlocks₁₂ = 0 ∧
      VaryingBlockUnitLower rs Lb.toBlocks₂₂ := by
    simpa only [VaryingBlockUnitLower] using hLU.lower
  have hUshape : Ub.toBlocks₂₁ = 0 ∧
      VaryingBlockUpper rs Ub.toBlocks₂₂ := by
    simpa only [VaryingBlockUpper] using hLU.upper
  have hblocks := VaryingProductBlocks
    (r := r) (n := List.foldr (fun r n => r + n) 0 rs)
    hLU.product_eq
  change
    Lb.toBlocks₁₁ * Ub.toBlocks₁₁ + Lb.toBlocks₁₂ * Ub.toBlocks₂₁ =
          Ab.toBlocks₁₁ ∧
      Lb.toBlocks₁₁ * Ub.toBlocks₁₂ + Lb.toBlocks₁₂ * Ub.toBlocks₂₂ =
          Ab.toBlocks₁₂ ∧
      Lb.toBlocks₂₁ * Ub.toBlocks₁₁ + Lb.toBlocks₂₂ * Ub.toBlocks₂₁ =
          Ab.toBlocks₂₁ ∧
      Lb.toBlocks₂₁ * Ub.toBlocks₁₂ + Lb.toBlocks₂₂ * Ub.toBlocks₂₂ =
          Ab.toBlocks₂₂ at hblocks
  have hU11 : Ub.toBlocks₁₁ = Ab.toBlocks₁₁ := by
    simpa [hLshape.1, hLshape.2.1, hUshape.1, Matrix.zero_mul] using hblocks.1
  have hU12 : Ub.toBlocks₁₂ = Ab.toBlocks₁₂ := by
    simpa [hLshape.1, hLshape.2.1, Matrix.zero_mul] using hblocks.2.1
  have hunit : IsUnit (Matrix.det Ab.toBlocks₁₁) :=
    isUnit_iff_ne_zero.mpr hdet
  have hrightInv : Ab.toBlocks₁₁ * Ab.toBlocks₁₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hL21 : Lb.toBlocks₂₁ = Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ := by
    have hprod : Lb.toBlocks₂₁ * Ab.toBlocks₁₁ = Ab.toBlocks₂₁ := by
      simpa [hU11, hUshape.1, Matrix.mul_zero] using hblocks.2.2.1
    calc
      Lb.toBlocks₂₁ = Lb.toBlocks₂₁ * 1 := (Matrix.mul_one _).symm
      _ = Lb.toBlocks₂₁ * (Ab.toBlocks₁₁ * Ab.toBlocks₁₁⁻¹) :=
        congrArg _ hrightInv.symm
      _ = (Lb.toBlocks₂₁ * Ab.toBlocks₁₁) * Ab.toBlocks₁₁⁻¹ := by
        rw [Matrix.mul_assoc]
      _ = Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ :=
        congrArg (fun X => X * Ab.toBlocks₁₁⁻¹) hprod
  have htailProd : Lb.toBlocks₂₂ * Ub.toBlocks₂₂ =
      VaryingSchur A := by
    have h22 := hblocks.2.2.2
    rw [hL21, hU12] at h22
    change Lb.toBlocks₂₂ * Ub.toBlocks₂₂ =
      Ab.toBlocks₂₂ - Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ * Ab.toBlocks₁₂
    calc
      Lb.toBlocks₂₂ * Ub.toBlocks₂₂ =
          (Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ * Ab.toBlocks₁₂ +
            Lb.toBlocks₂₂ * Ub.toBlocks₂₂) -
              Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ * Ab.toBlocks₁₂ := by abel
      _ = Ab.toBlocks₂₂ -
          Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ * Ab.toBlocks₁₂ :=
        congrArg (fun X => X -
          Ab.toBlocks₂₁ * Ab.toBlocks₁₁⁻¹ * Ab.toBlocks₁₂) h22
  exact ⟨hLshape.2.2, hUshape.2, htailProd⟩


end

end NumStability
