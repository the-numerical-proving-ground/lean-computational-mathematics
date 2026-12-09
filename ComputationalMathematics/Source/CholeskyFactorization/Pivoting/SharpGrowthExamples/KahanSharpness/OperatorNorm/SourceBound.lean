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
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.KahanTelescope.Identity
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
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.SharpGrowthExamples.KahanSharpness.GramFamily
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.SharpGrowthExamples.KahanSharpness.Limit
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
import ComputationalMathematics.Source.CholeskyFactorization.Rounded.RoundedCholesky.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Rounded.Success.FailureVacuity.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.ComponentwisePerturbation.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.NormwiseDiscrepancy.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.PsdErrorAnalysis

/-!
# SourceBound

Canonical destination for 10 declaration(s) relocated from
`NumStability.Algorithms.KahanSharpnessSource` during wave R04. Declaration names, kinds, signatures and
visibilities are unchanged; authored-private declarations keep their
names and change only their mangled module owner, per the reviewed
B0008 private-normalization map.
-/

/-!
# KahanSharpnessSource (compatibility module)

Historical path, retained so existing imports of `NumStability.Algorithms.KahanSharpnessSource`
keep resolving. Most of its declarations moved unchanged to the
canonical modules imported above.

The declarations still defined below are private declarations and
their users. Lean mangles a private name to
`_private.<module>.<n>.<name>`, so relocating one renames it and
breaks the frozen declaration graph; anything referring to one must
therefore stay with it. This module is a declaration-bearing facade,
not a pure import shim.
-/

open scoped BigOperators Topology

namespace NumStability

private theorem Kahan_geometric_segment
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (k q : ℕ) :
    ∑ t ∈ Finset.range q, c ^ 2 * s ^ (2 * (k + t)) =
      s ^ (2 * k) - s ^ (2 * (k + q)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    have hc : c ^ 2 = 1 - s ^ 2 := by linarith
    have hs : s ^ (2 * (k + (q + 1))) =
        s ^ (2 * (k + q)) * s ^ 2 := by
      rw [show 2 * (k + (q + 1)) = 2 * (k + q) + 2 by ring, pow_add]
    rw [hc, hs]
    ring

/-- The Kahan factor satisfies the full complete-pivoting column-tail
inequality, including the border columns omitted by the square-part equality
lemma. -/
theorem KahanR_tail_le
    (r m : ℕ) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (k : Fin r) (j : Fin (r + m)) (hkj : k.val ≤ j.val) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin r => k.val ≤ i.val),
      kahanR r (r + m) c s i j ^ 2) ≤
      kahanR r (r + m) c s k ⟨k.val, by omega⟩ ^ 2 := by
  by_cases hj : j.val < r
  · rw [kahanR_tail_eq r (r + m) c s hcs (Nat.le_add_right r m)
      k j hkj hj]
  · have hjr : r ≤ j.val := Nat.le_of_not_gt hj
    have hentry : ∀ i : Fin r,
        kahanR r (r + m) c s i j ^ 2 =
          c ^ 2 * s ^ (2 * i.val) := by
      intro i
      rw [kahanR_above c s (lt_of_lt_of_le i.isLt hjr)]
      rw [mul_pow, neg_sq, ← pow_mul]
      ring
    have hsum :
        (∑ i ∈ Finset.univ.filter (fun i : Fin r => k.val ≤ i.val),
          c ^ 2 * s ^ (2 * i.val)) =
        ∑ t ∈ Finset.Ico 0 (r - k.val),
          c ^ 2 * s ^ (2 * (k.val + t)) := by
      rw [Finset.sum_filter]
      rw [Fin.sum_univ_eq_sum_range
        (fun v => if k.val ≤ v then c ^ 2 * s ^ (2 * v) else 0) r]
      rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le k.val) k.isLt.le]
      have hzero :
          ∑ v ∈ Finset.Ico 0 k.val,
            (if k.val ≤ v then c ^ 2 * s ^ (2 * v) else 0) = 0 :=
        Finset.sum_eq_zero fun v hv => by
          rw [ite_eq_right (by
            simp only [Finset.mem_Ico] at hv
            omega)]
      rw [hzero, zero_add]
      conv_lhs => rw [Finset.sum_Ico_eq_sum_range]
      conv_rhs => rw [← Finset.range_eq_Ico]
      apply Finset.sum_congr rfl
      intro t ht
      simp only [Finset.mem_range] at ht
      rw [ite_eq_left (by omega)]
    rw [Finset.sum_congr rfl (fun i _ => hentry i), hsum,
      ← Finset.range_eq_Ico,
      Kahan_geometric_segment c s hcs]
    have hdiag :
        kahanR r (r + m) c s k ⟨k.val, by omega⟩ ^ 2 =
          s ^ (2 * k.val) := by
      unfold kahanR
      rw [ite_eq_left rfl, ← pow_mul]
      congr 1
      omega
    rw [hdiag]
    rw [show k.val + (r - k.val) = r by omega]
    have hnonneg : 0 ≤ s ^ (2 * r) := by
      rw [show 2 * r = r + r by omega, pow_add]
      exact mul_self_nonneg _
    exact sub_le_self _ hnonneg

/-- Identity-order complete-pivoting certificate for the square zero-padded
Kahan factor. -/
theorem KahanFullR_tail_le
    (r m : ℕ) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∀ k j : Fin (r + m), k.val ≤ j.val →
      (∑ i ∈ Finset.univ.filter
        (fun i : Fin (r + m) => k.val ≤ i.val),
          KahanFullR r m c s i j ^ 2) ≤
        KahanFullR r m c s k k ^ 2 := by
  intro k j hkj
  by_cases hk : k.val < r
  · let k₀ : Fin r := ⟨k.val, hk⟩
    have hsum :
        (∑ i ∈ Finset.univ.filter
          (fun i : Fin (r + m) => k.val ≤ i.val),
            KahanFullR r m c s i j ^ 2) =
          ∑ i ∈ Finset.univ.filter
            (fun i : Fin r => k₀.val ≤ i.val),
              kahanR r (r + m) c s i j ^ 2 := by
      have hbottom :
          ∑ i : Fin m,
            (if k.val ≤ (Fin.natAdd r i).val then
              KahanFullR r m c s (Fin.natAdd r i) j ^ 2
            else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [KahanFullR]
      rw [Finset.sum_filter, Fin.sum_univ_add, hbottom, add_zero,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      simp [k₀, KahanFullR]
    rw [hsum]
    have htail := KahanR_tail_le r m c s hcs k₀ j hkj
    simpa [k₀, KahanFullR, hk] using htail
  · have hkr : r ≤ k.val := Nat.le_of_not_gt hk
    have hsumzero :
        (∑ i ∈ Finset.univ.filter
          (fun i : Fin (r + m) => k.val ≤ i.val),
            KahanFullR r m c s i j ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hki := (Finset.mem_filter.mp hi).2
      simp [KahanFullR, Nat.not_lt.mpr (hkr.trans hki)]
    rw [hsumzero]
    simp [KahanFullR, hk]

private theorem complexMatrixOp2_vecMulVec
    {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) :
    complexMatrixOp2
        ((Matrix.vecMulVec a (star b) : Matrix (Fin p) (Fin q) ℂ) :
          CMatrix p q) =
      ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin p))‖ *
        ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin q))‖ := by
  let aE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 a
  let bE : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 b
  have hrank := InnerProductSpace.symm_toEuclideanLin_rankOne aE bE
  rw [complexMatrixOp2, ← Matrix.l2_opNorm_def]
  rw [← hrank, Matrix.l2_opNorm_def]
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hclm :
      LinearMap.toContinuousLinearMap
          (InnerProductSpace.rankOne ℂ aE bE).toLinearMap =
        InnerProductSpace.rankOne ℂ aE bE := by
    ext z
    rfl
  rw [hclm]
  simp [aE, bE]

theorem KahanW_op2_eq_product
    (r m : ℕ) (c : ℝ) :
    complexMatrixOp2 (realRectToCMatrix (kahanW r m c)) =
      ‖(WithLp.toLp 2
          (fun i : Fin r =>
            ((-c * (1 + c) ^ (r - 1 - i.val) : ℝ) : ℂ)) :
          EuclideanSpace ℂ (Fin r))‖ *
        ‖(WithLp.toLp 2 (fun _ : Fin m => (1 : ℂ)) :
          EuclideanSpace ℂ (Fin m))‖ := by
  let a : Fin r → ℂ := fun i =>
    ((-c * (1 + c) ^ (r - 1 - i.val) : ℝ) : ℂ)
  let b : Fin m → ℂ := fun _ => 1
  have hmatrix :
      realRectToCMatrix (kahanW r m c) =
        ((Matrix.vecMulVec a (star b) : Matrix (Fin r) (Fin m) ℂ) :
          CMatrix r m) := by
    ext i j
    simp [realRectToCMatrix, kahanW, Matrix.vecMulVec, a, b]
  rw [hmatrix, complexMatrixOp2_vecMulVec a b]

theorem KahanW_op2_sq
    (r m : ℕ) (c : ℝ) :
    complexMatrixOp2 (realRectToCMatrix (kahanW r m c)) ^ 2 =
      KahanWFrobSq r m c := by
  rw [KahanW_op2_eq_product, mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  unfold KahanWFrobSq kahanW
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_one,
    one_pow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin]
  ring

theorem KahanW_op2_eq_frobenius
    (r m : ℕ) (c : ℝ) :
    complexMatrixOp2 (realRectToCMatrix (kahanW r m c)) =
      Real.sqrt (KahanWFrobSq r m c) := by
  apply (sq_eq_sq₀
    (complexMatrixOp2_nonneg _)
    (Real.sqrt_nonneg _)).mp
  rw [KahanW_op2_sq,
    Real.sq_sqrt (KahanWFrobSq_nonneg r m c)]

theorem kahan_theta_op2_tendsto (r m : ℕ) :
    Filter.Tendsto
      (fun θ : ℝ => complexMatrixOp2
        (realRectToCMatrix (kahanW r m (Real.cos θ))))
      (nhds 0)
      (nhds (Real.sqrt ((m : ℝ) * (((4 : ℝ) ^ r - 1) / 3)))) := by
  simpa only [KahanW_op2_eq_frobenius] using
    kahan_theta_frobenius_tendsto r m

theorem KahanSharpnessSourceCertificate.of_theta
    (r m : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (hθhalf : θ ≤ Real.pi / 2) :
    KahanSharpnessSourceCertificate r m θ := by
  have hθpi : θ < Real.pi := by
    have hhalfpi : Real.pi / 2 < Real.pi := by nlinarith [Real.pi_pos]
    exact lt_of_le_of_lt hθhalf hhalfpi
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq θ
  exact
    { factor := KahanFullR_pivotedCholeskySpec
        r m (Real.cos θ) (Real.sin θ) hs
      rank_eq := KahanA_rank
        r m (Real.cos θ) (Real.sin θ) hs
      complete_pivot_tail := KahanFullR_tail_le
        r m (Real.cos θ) (Real.sin θ) hcs
      w_eq_A11_inv_A12 := KahanW_eq_A11_inv_mul_A12
        r m (Real.cos θ) (Real.sin θ) hs }

/-- Literal sharpness package: the upper bound is
attained in the limit by rank-`r`, identity-complete-pivoted Gram matrices, in
both the operator `2`-norm and Frobenius norm. -/
theorem kahan_source_closed (r m : ℕ) :
    (∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 2 →
      KahanSharpnessSourceCertificate r m θ) ∧
    Filter.Tendsto
      (fun θ : ℝ => complexMatrixOp2
        (realRectToCMatrix (kahanW r m (Real.cos θ))))
      (nhds 0)
      (nhds (Real.sqrt ((m : ℝ) * (((4 : ℝ) ^ r - 1) / 3)))) ∧
    Filter.Tendsto
      (fun θ : ℝ => complexMatrixFrobenius
        (realRectToCMatrix (kahanW r m (Real.cos θ))))
      (nhds 0)
      (nhds (Real.sqrt ((m : ℝ) * (((4 : ℝ) ^ r - 1) / 3)))) := by
  exact ⟨fun θ hθ0 hθhalf =>
      KahanSharpnessSourceCertificate.of_theta r m θ hθ0 hθhalf,
    kahan_theta_op2_tendsto r m,
    kahan_theta_complexFrobenius_tendsto r m⟩

end NumStability
