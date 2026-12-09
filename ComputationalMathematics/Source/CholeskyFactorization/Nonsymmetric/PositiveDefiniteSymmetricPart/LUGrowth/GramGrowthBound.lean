import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.Cholesky.CholeskyDemmel
import ComputationalMathematics.Algorithms.Cholesky.CholeskyFl
import ComputationalMathematics.Algorithms.Cholesky.CholeskyNonsym
import ComputationalMathematics.Algorithms.Cholesky.CholeskySpec
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.ErrorAnalysis.Certificates
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Perturbation.Basic
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.Basic
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.KahanMatrix
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.ScaledStage
import ComputationalMathematics.Analysis.MatrixNorms.EntrywiseAbsolute.Basic
import ComputationalMathematics.Analysis.MatrixNorms.SpectralExtrema.Basic
import ComputationalMathematics.Analysis.MatrixSpectral
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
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
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.AbsoluteFactorBounds.AbsoluteFactorNorm.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Nonsymmetric.Mathias.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Complex.ComplexPositiveDefinite.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PivotSequenceStability.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.SharpGrowthExamples.KahanSharpness.CompletePivotingBound
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.SharpGrowthExamples.KahanSharpness.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.PositiveSemidefinite.PositiveSemidefiniteEntries.Basic
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.UnpivotedGrowth.Basic
import ComputationalMathematics.Source.CholeskyFactorization.PositiveSemidefinite.LeadingMinorsCounterexample.Basic
import ComputationalMathematics.Source.CholeskyFactorization.Exact.Factorization.Basic
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.ErrorAnalysis.Basic
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Existence
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.SchurComplement
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Termination
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.WNormBound
import ComputationalMathematics.Source.CholeskyFactorization.Nonsymmetric.PositiveDefiniteSymmetricPart.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Nonsymmetric.PositiveDefiniteSymmetricPart.SymmetricPartDecomposition
import ComputationalMathematics.Source.CholeskyFactorization.Nonsymmetric.PositiveDefiniteSymmetricPart.SchurStages.Bounds
import ComputationalMathematics.Source.CholeskyFactorization.Rounded.RoundedCholesky.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Rounded.Success.FailureVacuity.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.ComponentwisePerturbation.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.NormwiseDiscrepancy.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.PsdErrorAnalysis

/-!
# Gram Growth Bound

Canonical destination for 3 declaration(s) relocated from
the related development during wave R04. Declaration names, kinds, signatures and
visibilities are unchanged; authored-private declarations keep their
names and change only their mangled module owner, per the reviewed
B0008 private-normalization map.
-/

/-!
# Gram Growth Bound

Historical path, retained so existing imports of the related development
keep resolving. Most of its declarations moved unchanged to the
canonical modules imported above.

The declarations still defined below are private declarations and
their users. Lean mangles a private name to
`_private.<module>.<n>.<name>`, so relocating one renames it and
breaks the frozen declaration graph; anything referring to one must
therefore stay with it. This module is a declaration-bearing facade,
not a pure import shim.
-/

open scoped BigOperators

namespace NumStability

/-- Strong-induction engine for the relation, with the symmetric-part inverse
threaded explicitly so the child-to-parent spectral inequality can be used. -/
theorem lu_growth_aux :
    ∀ (n : ℕ) (hn : 0 < n)
      (A Hinv : Fin n → Fin n → ℝ)
      (_hA : isNonsymPosDef n A)
      (hHinvSym : ∀ i j : Fin n, Hinv i j = Hinv j i)
      (_hHinvRight : IsRightInverse n (symmetricPart n A) Hinv)
      (_hHinvLeft : IsLeftInverse n (symmetricPart n A) Hinv),
      ∃ L U : Fin n → Fin n → ℝ,
        LUFactSpec n A L U ∧
        frobNorm (absLUProduct L U) ≤
          (n : ℝ) * finiteMaxEigenvalue hn
            (matMul n (matMul n (fun i j => A j i) Hinv) A)
            (gram_conj_isSymm Hinv A hHinvSym) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn A Hinv hA hHinvSym hHinvRight hHinvLeft
      cases n with
      | zero => omega
      | succ m =>
          have hpivot : A 0 0 ≠ 0 :=
            ne_of_gt (nonsymPosDef_diag_pos hA 0)
          let S : Fin m → Fin m → ℝ := luFirstSchurComplement A
          have hS : isNonsymPosDef m S := by
            simpa [S] using
              luFirstSchurComplement_isNonsymPosDef A hA
          by_cases hm0 : m = 0
          · subst m
            have hhn : hn = Nat.succ_pos 0 := Subsingleton.elim _ _
            subst hn
            let L₁ : Fin 0 → Fin 0 → ℝ := fun i => Fin.elim0 i
            let U₁ : Fin 0 → Fin 0 → ℝ := fun i => Fin.elim0 i
            have hLU₁ : LUFactSpec 0 S L₁ U₁ := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro i
                exact Fin.elim0 i
              · intro i
                exact Fin.elim0 i
              · intro i
                exact Fin.elim0 i
              · intro i
                exact Fin.elim0 i
            let L := luFirstStepL A L₁
            let U := luFirstStepU A U₁
            refine ⟨L, U,
              LUFactSpec.of_firstSchurComplement_explicit hpivot hLU₁, ?_⟩
            have hstep :=
              absLUProduct_firstStep_frobNorm_le A hpivot L₁ U₁
            have hfirst := firstRank_frob_le
              (Nat.succ_pos 0) A Hinv hA hHinvSym hHinvRight hHinvLeft
            have hzero : frobNorm (absLUProduct L₁ U₁) = 0 := by
              rw [frobNorm_eq_sqrt_frobNormSq]
              simp [frobNormSq]
            have hbound : frobNorm (absLUProduct L U) ≤
                finiteMaxEigenvalue (Nat.succ_pos 0)
                  (matMul 1 (matMul 1 (fun i j => A j i) Hinv) A)
                  (gram_conj_isSymm Hinv A hHinvSym) := by
              calc
                frobNorm (absLUProduct L U) ≤
                    frobNorm (fun i j => |A i 0 / A 0 0| * |A 0 j|) +
                      frobNorm (absLUProduct L₁ U₁) := by
                        simpa [L, U] using hstep
                _ = frobNorm (fun i j => |A i 0 / A 0 0| * |A 0 j|) := by
                      rw [hzero, add_zero]
                _ ≤ finiteMaxEigenvalue (Nat.succ_pos 0)
                      (matMul 1 (matMul 1 (fun i j => A j i) Hinv) A)
                      (gram_conj_isSymm Hinv A hHinvSym) := hfirst
            simpa using hbound
          · have hm : 0 < m := Nat.pos_of_ne_zero hm0
            obtain ⟨Hhatinv, hHhatinvSym, hHhatinvRight, hHhatinvLeft⟩ :=
              spd_inverse_exists (symmetricPart m S)
                ((choleskyNonsymPosDef_iff_symPartSPD m S).mp hS)
            obtain ⟨L₁, U₁, hLU₁, hchild⟩ :=
              ih m (Nat.lt_succ_self m) hm S Hhatinv hS hHhatinvSym
                hHhatinvRight hHhatinvLeft
            let L := luFirstStepL A L₁
            let U := luFirstStepU A U₁
            refine ⟨L, U,
              LUFactSpec.of_firstSchurComplement_explicit hpivot hLU₁, ?_⟩
            have hstep :=
              absLUProduct_firstStep_frobNorm_le A hpivot L₁ U₁
            have hfirst := firstRank_frob_le
              (Nat.succ_pos m) A Hinv hA hHinvSym hHinvRight hHinvLeft
            have hstage := stage_operator_le hm A hA Hinv Hhatinv
              hHinvSym hHhatinvSym hHinvRight hHhatinvRight
            calc
              frobNorm (absLUProduct L U) ≤
                  frobNorm (fun i j => |A i 0 / A 0 0| * |A 0 j|) +
                    frobNorm (absLUProduct L₁ U₁) := by
                      simpa [L, U] using hstep
              _ ≤ finiteMaxEigenvalue (Nat.succ_pos m)
                      (matMul (m + 1)
                        (matMul (m + 1) (fun i j => A j i) Hinv) A)
                      (gram_conj_isSymm Hinv A hHinvSym) +
                    (m : ℝ) * finiteMaxEigenvalue hm
                      (matMul m
                        (matMul m (fun i j => S j i) Hhatinv) S)
                      (gram_conj_isSymm Hhatinv S hHhatinvSym) :=
                add_le_add hfirst hchild
              _ ≤ finiteMaxEigenvalue (Nat.succ_pos m)
                      (matMul (m + 1)
                        (matMul (m + 1) (fun i j => A j i) Hinv) A)
                      (gram_conj_isSymm Hinv A hHinvSym) +
                    (m : ℝ) * finiteMaxEigenvalue (Nat.succ_pos m)
                      (matMul (m + 1)
                        (matMul (m + 1) (fun i j => A j i) Hinv) A)
                      (gram_conj_isSymm Hinv A hHinvSym) := by
                gcongr
              _ = ((m + 1 : ℕ) : ℝ) *
                    finiteMaxEigenvalue (Nat.succ_pos m)
                      (matMul (m + 1)
                        (matMul (m + 1) (fun i j => A j i) Hinv) A)
                      (gram_conj_isSymm Hinv A hHinvSym) := by
                push_cast
                ring

/--  in the equivalent parent-Gram form
`Aᵀ A_S⁻¹ A`.  The inverse is constructed from nonsymmetric positive
definiteness; the estimate holds for every exact unit-lower/upper LU
certificate. -/
theorem lu_growth_bound_gram (n : ℕ) (hn : 0 < n)
    (A L U : Fin n → Fin n → ℝ)
    (hA : isNonsymPosDef n A)
    (hLU : LUFactSpec n A L U) :
    ∃ (Hinv : Fin n → Fin n → ℝ)
      (hHinvSym : ∀ i j : Fin n, Hinv i j = Hinv j i),
      IsRightInverse n (symmetricPart n A) Hinv ∧
      IsLeftInverse n (symmetricPart n A) Hinv ∧
      frobNorm (absLUProduct L U) ≤
        (n : ℝ) * finiteMaxEigenvalue hn
          (matMul n (matMul n (fun i j => A j i) Hinv) A)
          (gram_conj_isSymm Hinv A hHinvSym) := by
  obtain ⟨Hinv, hHinvSym, hHinvRight, hHinvLeft⟩ :=
    spd_inverse_exists (symmetricPart n A)
      ((choleskyNonsymPosDef_iff_symPartSPD n A).mp hA)
  obtain ⟨L₀, U₀, hLU₀, hbound⟩ :=
    lu_growth_aux n hn A Hinv hA hHinvSym
      hHinvRight hHinvLeft
  have hdet := nonsymPosDef_det_ne_zero A hA
  have hUdiag : ∀ k : Fin n, U k k ≠ 0 :=
    hLU.det_ne_zero_iff_U_diag_ne_zero.mp hdet
  obtain ⟨hLeq, hUeq⟩ :=
    lu_unique_of_pivots_ne_zero hLU hLU₀ hUdiag
  subst L₀
  subst U₀
  exact ⟨Hinv, hHinvSym, hHinvRight, hHinvLeft, hbound⟩

/-- largest-eigenvalue intermediate.**

For a real matrix with positive-definite symmetric part and any exact
unit-lower/upper factorization `A = LU`, construct `A_S⁻¹` internally and prove

`‖ |L| |U| ‖_F ≤ n · λ_max(A_S + A_Kᵀ A_S⁻¹ A_K)`.

The source matrix is symmetric positive semidefinite (it is the congruence
`Aᵀ A_S⁻¹ A`).  `source_lu_growth_bound_opNorm2` in
`HighamMathiasSource` supplies the final equality with the operator 2-norm
printed. -/
theorem source_lu_growth_bound (n : ℕ) (hn : 0 < n)
    (A L U : Fin n → Fin n → ℝ)
    (hA : isNonsymPosDef n A)
    (hLU : LUFactSpec n A L U) :
    ∃ (Hinv : Fin n → Fin n → ℝ)
      (hHinvSym : ∀ i j : Fin n, Hinv i j = Hinv j i)
      (hHinvRight : IsRightInverse n (symmetricPart n A) Hinv)
      (hHinvLeft : IsLeftInverse n (symmetricPart n A) Hinv),
      frobNorm (absLUProduct L U) ≤
        (n : ℝ) * finiteMaxEigenvalue hn
          (sourceMatrix A Hinv)
          (sourceMatrix_isSymm A Hinv hHinvSym
            hHinvRight hHinvLeft) := by
  obtain ⟨Hinv, hHinvSym, hHinvRight, hHinvLeft, hbound⟩ :=
    lu_growth_bound_gram n hn A L U hA hLU
  refine ⟨Hinv, hHinvSym, hHinvRight, hHinvLeft, ?_⟩
  have hEq := gram_eq_sourceMatrix A Hinv
    hHinvRight hHinvLeft
  have hEig := finiteMaxEigenvalue_congr hn
    (matMul n (matMul n (fun i j => A j i) Hinv) A)
    (sourceMatrix A Hinv)
    (gram_conj_isSymm Hinv A hHinvSym)
    (sourceMatrix_isSymm A Hinv hHinvSym
      hHinvRight hHinvLeft) hEq
  exact hbound.trans_eq (congrArg (fun x => (n : ℝ) * x) hEig)

end NumStability
