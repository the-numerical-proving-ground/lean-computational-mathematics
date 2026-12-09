import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import ComputationalMathematics.Algorithms.LinearSystems.QR.HouseholderReflector
import ComputationalMathematics.Algorithms.LinearSystems.QR.Householder.TrailingPanels
import ComputationalMathematics.Analysis.Conditioning.LinearSystems.PerronFrobenius
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Source.LUFactorization.Pivoting.ShiftedSystemsAndExamples
import ComputationalMathematics.Source.LUFactorization.Pivoting.PivotSelection
import ComputationalMathematics.Source.LUFactorization.Pivoting.RowInterchanges
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.BackwardError
import ComputationalMathematics.Source.LUFactorization.Pivoting.GrowthFactors
import ComputationalMathematics.Source.LUFactorization.Structured.DiagonalDominance
import ComputationalMathematics.Source.LUFactorization.Structured.TridiagonalAndNonnegative
import ComputationalMathematics.Source.LUFactorization.Pivoting.DiagonalScaling
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.StageEntryBounds
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.ResolventBounds

/-!
# ReciprocalSpectrumSPD ReciprocalSPD

Canonical destination for material split out of
the related development by wave W09 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

namespace NumStability

open scoped BigOperators

noncomputable def SignDiagonal {n : ℕ} (d : Fin n → ℝ) : RSqMat n :=
  Matrix.diagonal d

noncomputable def ReciprocalInvolution {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ) : RSqMat n :=
  Z * SignDiagonal d * Z⁻¹

noncomputable def reciprocalSPD {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ) : RSqMat n :=
  (ReciprocalInvolution Z d).transpose *
    ReciprocalInvolution Z d

theorem SignDiagonal_sq {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ i, d i = 1 ∨ d i = -1) :
    SignDiagonal d * SignDiagonal d = (1 : RSqMat n) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [SignDiagonal, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · rcases hd i with hi | hi <;> simp [hi]
    · intro b _ hbi
      simp [hbi]
    · simp
  · simp only [SignDiagonal, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro k _
      by_cases hik : i = k
      · subst k
        simp [hij]
      · simp [hik]

theorem ReciprocalInvolution_sq {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ)
    (hZ : IsUnit (Matrix.det Z))
    (hd : ∀ i, d i = 1 ∨ d i = -1) :
    ReciprocalInvolution Z d *
        ReciprocalInvolution Z d = (1 : RSqMat n) := by
  let D := SignDiagonal d
  have hD : D * D = (1 : RSqMat n) := by
    simpa [D] using SignDiagonal_sq d hd
  have hZiZ : Z⁻¹ * Z = (1 : RSqMat n) := Matrix.nonsing_inv_mul Z hZ
  have hZZi : Z * Z⁻¹ = (1 : RSqMat n) := Matrix.mul_nonsing_inv Z hZ
  unfold ReciprocalInvolution
  change (Z * D * Z⁻¹) * (Z * D * Z⁻¹) = _
  calc
    (Z * D * Z⁻¹) * (Z * D * Z⁻¹) =
        Z * D * (Z⁻¹ * Z) * D * Z⁻¹ := by noncomm_ring
    _ = Z * D * D * Z⁻¹ := by rw [hZiZ]; simp
    _ = Z * (D * D) * Z⁻¹ := by noncomm_ring
    _ = Z * Z⁻¹ := by rw [hD]; simp
    _ = 1 := hZZi

theorem ReciprocalSPD_transpose {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ) :
    (reciprocalSPD Z d).transpose =
      reciprocalSPD Z d := by
  simp [reciprocalSPD, Matrix.transpose_mul]

theorem ReciprocalSPD_det_one {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ)
    (hZ : IsUnit (Matrix.det Z))
    (hd : ∀ i, d i = 1 ∨ d i = -1) :
    Matrix.det (reciprocalSPD Z d) = 1 := by
  let X := ReciprocalInvolution Z d
  have hXsq : X * X = (1 : RSqMat n) := by
    simpa [X] using ReciprocalInvolution_sq Z d hZ hd
  have hdetSq : Matrix.det X * Matrix.det X = 1 := by
    have := congrArg Matrix.det hXsq
    simpa [Matrix.det_mul] using this
  simp only [reciprocalSPD, Matrix.det_mul, Matrix.det_transpose]
  exact hdetSq

theorem ReciprocalSPD_quadratic_eq_sum_sq {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ) (v : RVec n) :
    (∑ i : Fin n, ∑ j : Fin n,
      v i * reciprocalSPD Z d i j * v j) =
      ∑ k : Fin n,
        (Matrix.mulVec (ReciprocalInvolution Z d) v k) ^ 2 := by
  let X := ReciprocalInvolution Z d
  change (∑ i : Fin n, ∑ j : Fin n,
      v i * (X.transpose * X) i j * v j) =
      ∑ k : Fin n, (Matrix.mulVec X v k) ^ 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        v i * (X k i * X k j) * v j) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
        v i * (X k i * X k j) * v j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
    _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        v i * (X k i * X k j) * v j := by
          rw [Finset.sum_comm]
    _ = ∑ k : Fin n, (∑ j : Fin n, X k j * v j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro k hk
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring

theorem ReciprocalInvolution_mulVec_injective {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ)
    (hZ : IsUnit (Matrix.det Z))
    (hd : ∀ i, d i = 1 ∨ d i = -1) :
    Function.Injective (Matrix.mulVec (ReciprocalInvolution Z d)) := by
  let X := ReciprocalInvolution Z d
  have hXsq : X * X = (1 : RSqMat n) := by
    simpa [X] using ReciprocalInvolution_sq Z d hZ hd
  intro v w hvw
  change Matrix.mulVec X v = Matrix.mulVec X w at hvw
  have := congrArg (Matrix.mulVec X) hvw
  simpa [Matrix.mulVec_mulVec, hXsq] using this

theorem ReciprocalSPD_quadratic_pos {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ)
    (hZ : IsUnit (Matrix.det Z))
    (hd : ∀ i, d i = 1 ∨ d i = -1)
    (v : RVec n) (hv : ∃ i, v i ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n,
      v i * reciprocalSPD Z d i j * v j := by
  rw [ReciprocalSPD_quadratic_eq_sum_sq]
  have hv0 : v ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hv
    exact hi (congrFun h i)
  let X := ReciprocalInvolution Z d
  have hXv0 : Matrix.mulVec X v ≠ 0 := by
    intro h
    exact hv0 ((ReciprocalInvolution_mulVec_injective Z d hZ hd)
      (h.trans (Matrix.mulVec_zero X).symm))
  have hex : ∃ i, Matrix.mulVec X v i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hXv0 (funext h)
  obtain ⟨i, hi⟩ := hex
  refine Finset.sum_pos' (fun k _ => sq_nonneg _) ?_
  exact ⟨i, Finset.mem_univ i,
    (sq_nonneg (Matrix.mulVec X v i)).lt_of_ne
      (Ne.symm (pow_ne_zero 2 hi))⟩

theorem ReciprocalSPD_isSymPosDef_explicit {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ)
    (hZ : IsUnit (Matrix.det Z))
    (hd : ∀ i, d i = 1 ∨ d i = -1) :
    (∀ i j : Fin n,
      reciprocalSPD Z d i j = reciprocalSPD Z d j i) ∧
      ∀ v : RVec n, (∃ i, v i ≠ 0) →
        0 < ∑ i : Fin n, ∑ j : Fin n,
          v i * reciprocalSPD Z d i j * v j := by
  constructor
  · intro i j
    have h := congrArg (fun M : RSqMat n => M i j)
      (ReciprocalSPD_transpose Z d)
    simpa [Matrix.transpose_apply] using h.symm
  · exact ReciprocalSPD_quadratic_pos Z d hZ hd

/-- Corrected row-scaling identity: left multiplication by the sign diagonal
preserves the Gram matrix defining `A`.  No triangularity is needed. -/
theorem ReciprocalSPD_row_sign_factorization {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ)
    (hd : ∀ i, d i = 1 ∨ d i = -1) :
    let R := SignDiagonal d *
      ReciprocalInvolution Z d
    R.transpose * R = reciprocalSPD Z d := by
  let D := SignDiagonal d
  let X := ReciprocalInvolution Z d
  have hDD : D * D = (1 : RSqMat n) := by
    simpa [D] using SignDiagonal_sq d hd
  have hDt : D.transpose = D := by
    simp [D, SignDiagonal]
  change (D * X).transpose * (D * X) = X.transpose * X
  rw [Matrix.transpose_mul, hDt]
  calc
    (X.transpose * D) * (D * X) = X.transpose * (D * D) * X := by
      noncomm_ring
    _ = X.transpose * X := by rw [hDD]; simp

/-- Equivalent transpose/column-scaling identity.  The valid right scaling is
of `Xᵀ`, not of `X`: `(Xᵀ D)(Xᵀ D)ᵀ = A`. -/
theorem ReciprocalSPD_transpose_column_sign_factorization {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ)
    (hd : ∀ i, d i = 1 ∨ d i = -1) :
    let L := (ReciprocalInvolution Z d).transpose *
      SignDiagonal d
    L * L.transpose = reciprocalSPD Z d := by
  let D := SignDiagonal d
  let X := ReciprocalInvolution Z d
  have hDD : D * D = (1 : RSqMat n) := by
    simpa [D] using SignDiagonal_sq d hd
  have hDt : D.transpose = D := by
    simp [D, SignDiagonal]
  change (X.transpose * D) * (X.transpose * D).transpose = X.transpose * X
  rw [Matrix.transpose_mul, hDt, Matrix.transpose_transpose]
  calc
    (X.transpose * D) * (D * X) = X.transpose * (D * D) * X := by
      noncomm_ring
    _ = X.transpose * X := by rw [hDD]; simp

noncomputable def ColumnScalingCounterZ : RSqMat 2 :=
  ![![(1 : ℝ), 0], ![1, 1]]

noncomputable def ColumnScalingCounterZInv : RSqMat 2 :=
  ![![(1 : ℝ), 0], ![-1, 1]]

noncomputable def ColumnScalingCounterSigns : Fin 2 → ℝ :=
  ![(1 : ℝ), -1]

noncomputable def ColumnScalingCounterX : RSqMat 2 :=
  ![![(1 : ℝ), 0], ![2, -1]]

theorem ColumnScalingCounterZ_lower :
    ∀ i j : Fin 2, i < j → ColumnScalingCounterZ i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [ColumnScalingCounterZ]

theorem ColumnScalingCounterZ_det_isUnit :
    IsUnit (Matrix.det ColumnScalingCounterZ) := by
  apply isUnit_iff_ne_zero.mpr
  norm_num [ColumnScalingCounterZ, Matrix.det_fin_two]

theorem ColumnScalingCounterSigns_pm_one :
    ∀ i, ColumnScalingCounterSigns i = 1 ∨
      ColumnScalingCounterSigns i = -1 := by
  intro i
  fin_cases i <;> simp [ColumnScalingCounterSigns]

theorem ColumnScalingCounterZ_inv :
    ColumnScalingCounterZ⁻¹ = ColumnScalingCounterZInv := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ColumnScalingCounterZ,
      ColumnScalingCounterZInv, Matrix.mul_apply, Fin.sum_univ_two]

theorem ColumnScalingCounter_involution :
    ReciprocalInvolution ColumnScalingCounterZ
      ColumnScalingCounterSigns = ColumnScalingCounterX := by
  unfold ReciprocalInvolution
  rw [ColumnScalingCounterZ_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SignDiagonal,
      ColumnScalingCounterZ, ColumnScalingCounterSigns,
      ColumnScalingCounterX, ColumnScalingCounterZInv,
      Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- Literal right/column scaling of `X` by the source sign diagonal changes the
off-diagonal signs of its Gram matrix in this nonsingular lower-triangular
example, so it is not a factorization of the printed `A = XᵀX`. -/
theorem ColumnScalingCounter_right_scaling_fails :
    let X := ReciprocalInvolution ColumnScalingCounterZ
      ColumnScalingCounterSigns
    let D := SignDiagonal ColumnScalingCounterSigns
    (X * D).transpose * (X * D) ≠
      reciprocalSPD ColumnScalingCounterZ
        ColumnScalingCounterSigns := by
  dsimp only
  intro h
  unfold reciprocalSPD at h
  rw [ColumnScalingCounter_involution] at h
  have h01 := congrArg (fun M : RSqMat 2 => M 0 1) h
  norm_num [SignDiagonal, ColumnScalingCounterSigns,
    ColumnScalingCounterX, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem ReciprocalSPD_reciprocal_eigenpair {n : ℕ}
    (Z : RSqMat n) (d : Fin n → ℝ)
    (hZ : IsUnit (Matrix.det Z))
    (hd : ∀ i, d i = 1 ∨ d i = -1)
    (lambda : ℝ) (v : RVec n)
    (hlambda : lambda ≠ 0) (hv : v ≠ 0)
    (heigen : Matrix.mulVec (reciprocalSPD Z d) v = lambda • v) :
    let w := Matrix.mulVec (ReciprocalInvolution Z d) v
    w ≠ 0 ∧
      Matrix.mulVec (reciprocalSPD Z d) w = lambda⁻¹ • w := by
  let X := ReciprocalInvolution Z d
  let A := reciprocalSPD Z d
  let B := X * X.transpose
  let w := Matrix.mulVec X v
  have hXsq : X * X = (1 : RSqMat n) := by
    simpa [X] using ReciprocalInvolution_sq Z d hZ hd
  have hAw : A * B = (1 : RSqMat n) := by
    change (X.transpose * X) * (X * X.transpose) = _
    calc
      (X.transpose * X) * (X * X.transpose) =
          X.transpose * (X * X) * X.transpose := by noncomm_ring
      _ = X.transpose * X.transpose := by rw [hXsq]; simp
      _ = (X * X).transpose := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [hXsq]; simp
  have hsim : X * A * X = B := by
    change X * (X.transpose * X) * X = X * X.transpose
    calc
      X * (X.transpose * X) * X = X * X.transpose * (X * X) := by
        noncomm_ring
      _ = X * X.transpose := by rw [hXsq]; simp
  have hXw : Matrix.mulVec X w = v := by
    rw [show w = Matrix.mulVec X v by rfl, Matrix.mulVec_mulVec, hXsq,
      Matrix.one_mulVec]
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    rw [← hXw, hw0]
    simp
  have heigenA : Matrix.mulVec A v = lambda • v := by
    simpa [A] using heigen
  have hBw : Matrix.mulVec B w = lambda • w := by
    calc
      Matrix.mulVec B w = Matrix.mulVec (X * A * X) w := by rw [hsim]
      _ = Matrix.mulVec (X * A) (Matrix.mulVec X w) := by
        exact (Matrix.mulVec_mulVec w (X * A) X).symm
      _ = Matrix.mulVec X (Matrix.mulVec A (Matrix.mulVec X w)) := by
        exact (Matrix.mulVec_mulVec (Matrix.mulVec X w) X A).symm
      _ = Matrix.mulVec X (Matrix.mulVec A v) := by rw [hXw]
      _ = Matrix.mulVec X (lambda • v) := by rw [heigenA]
      _ = lambda • w := by rw [Matrix.mulVec_smul]
  have happly := congrArg (Matrix.mulVec A) hBw
  have hscale : w = lambda • Matrix.mulVec A w := by
    simpa [Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul] using happly
  change w ≠ 0 ∧ Matrix.mulVec A w = lambda⁻¹ • w
  refine ⟨hw, ?_⟩
  funext i
  have hi := congrFun hscale i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  calc
    Matrix.mulVec A w i = lambda⁻¹ * (lambda * Matrix.mulVec A w i) := by
      field_simp
    _ = lambda⁻¹ * w i := by rw [← hi]
    _ = (lambda⁻¹ • w) i := by simp

end NumStability
