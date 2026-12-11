import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Trace

/-!
# Metric self-adjoint square traces without a replacement norm

Spectral decomposition of an actual positive
semidefinite matrix proves positivity of its trace pairing with another actual
positive semidefinite matrix. The literal inverse-metric contraction is therefore
nonnegative. Actual metric self-adjointness identifies that contraction with
the square trace. All finite index types, including empty, retain their norms.
No inner-product instance, Hilbert-Schmidt-square oracle or supplied positivity
conclusion is introduced. The final basis statement is purely algebraic.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix
namespace NumStability.Analysis.InnerProductSpace.MetricSelfAdjointTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Genuine PSD spectral decomposition proves positivity of the trace
pairing; the product itself need not be symmetric or PSD. -/
theorem trace_mul_nonneg_of_posSemidef (C B : Matrix ι ι ℝ)
    (hC : C.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (C * B).trace := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let D : Matrix ι ι ℝ := Matrix.diagonal hC.isHermitian.eigenvalues
  have hs : C = U * D * U.conjTranspose := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp] using! hC.isHermitian.spectral_theorem
  have hQ : (U.conjTranspose * B * U).PosSemidef :=
    hB.conjTranspose_mul_mul_same U
  have ht : (C * B).trace = (D * (U.conjTranspose * B * U)).trace := by
    calc
      (C * B).trace = (U * (D * (U.conjTranspose * B))).trace := by
        rw [hs]
        simp only [Matrix.mul_assoc]
      _ = ((D * (U.conjTranspose * B)) * U).trace :=
        Matrix.trace_mul_comm U (D * (U.conjTranspose * B))
      _ = (D * (U.conjTranspose * B * U)).trace := by
        simp only [Matrix.mul_assoc]
  rw [ht]
  change 0 ≤ ∑ i, (D * (U.conjTranspose * B * U)) i i
  simp only [D, Matrix.diagonal_mul]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hC.eigenvalues_nonneg i) hQ.diag_nonneg)

/-- This is the literal metric-adjoint contraction, not a substitute norm. -/
theorem matrix_metric_contraction_nonneg (G A : Matrix ι ι ℝ) (hG : G.PosDef) :
    0 ≤ (G⁻¹ * (A.transpose * G * A)).trace := by
  have hB : (A.transpose * G * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG.posSemidef.conjTranspose_mul_mul_same A
  exact trace_mul_nonneg_of_posSemidef G⁻¹ _ hG.posSemidef.inv hB

/-- Actual metric self-adjointness makes the square trace equal to the
literal inverse-Gram metric contraction. -/
theorem matrix_square_trace_eq_metric_contraction (G A : Matrix ι ι ℝ)
    (hG : IsUnit G.det) (hself : A.transpose * G = G * A) :
    (A * A).trace = (G⁻¹ * (A.transpose * G * A)).trace := by
  have heq : G⁻¹ * (A.transpose * G * A) = A * A := by
    rw [hself]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G⁻¹ G (A * A), Matrix.nonsing_inv_mul G hG, Matrix.one_mul]
  rw [heq]

/-- A square of a genuinely metric self-adjoint matrix has nonnegative
trace without assuming Euclidean self-adjointness. -/
theorem matrix_square_trace_nonneg (G A : Matrix ι ι ℝ) (hG : G.PosDef)
    (hself : A.transpose * G = G * A) : 0 ≤ (A * A).trace := by
  rw [matrix_square_trace_eq_metric_contraction G A
    (isUnit_iff_ne_zero.mpr hG.det_pos.ne') hself]
  exact matrix_metric_contraction_nonneg G A hG

section ArbitraryBasis
variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Testing actual metric self-adjointness in a genuine basis yields the
literal matrix relation; the supplied Gram entries are ordinary basis data. -/
theorem matrix_selfAdjoint_of_gram (b : Module.Basis ι ℝ F)
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (G : Matrix ι ι ℝ)
    (hGram : ∀ i j, G i j = B (b i) (b j)) (A : F →ₗ[ℝ] F)
    (hself : ∀ u v, B (A u) v = B u (A v)) :
    (LinearMap.toMatrix b b A).transpose * G = G * LinearMap.toMatrix b b A := by
  ext i j
  have hleft : ((LinearMap.toMatrix b b A).transpose * G) i j = B (A (b i)) (b j) := by
    calc
      _ = ∑ k, b.repr (A (b i)) k * B (b k) (b j) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply, hGram]
      _ = B (A (b i)) (b j) := by
        simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul] using congrArg (fun x : F => B x (b j)) (b.sum_repr (A (b i)))
  have hright : (G * LinearMap.toMatrix b b A) i j = B (b i) (A (b j)) := by
    calc
      _ = ∑ k, B (b i) (b k) * b.repr (A (b j)) k := by
        simp only [Matrix.mul_apply, LinearMap.toMatrix_apply, hGram]
      _ = B (b i) (A (b j)) := by
        simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
          congrArg (fun x : F => B (b i) x) (b.sum_repr (A (b j)))
  rw [hleft, hright, hself]

/-- The same actual square trace, in every genuine finite basis, is the
metric-adjoint contraction. This supplies its basis-independent meaning. -/
theorem square_trace_eq_metric_contraction (b : Module.Basis ι ℝ F)
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (G : Matrix ι ι ℝ) (hG : G.PosDef)
    (hGram : ∀ i j, G i j = B (b i) (b j)) (A : F →ₗ[ℝ] F)
    (hself : ∀ u v, B (A u) v = B u (A v)) :
    LinearMap.trace ℝ F (A * A) =
      (G⁻¹ * ((LinearMap.toMatrix b b A).transpose * G * LinearMap.toMatrix b b A)).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_mul]
  exact matrix_square_trace_eq_metric_contraction G _
    (isUnit_iff_ne_zero.mpr hG.det_pos.ne') (matrix_selfAdjoint_of_gram b B G hGram A hself)

/-- Genuine metric self-adjointness and genuine positive Gram data prove
the basis-independent nonnegative square trace, including empty bases. -/
theorem square_trace_nonneg (b : Module.Basis ι ℝ F)
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (G : Matrix ι ι ℝ) (hG : G.PosDef)
    (hGram : ∀ i j, G i j = B (b i) (b j)) (A : F →ₗ[ℝ] F)
    (hself : ∀ u v, B (A u) v = B u (A v)) : 0 ≤ LinearMap.trace ℝ F (A * A) := by
  rw [square_trace_eq_metric_contraction b B G hG hGram A hself]
  exact matrix_metric_contraction_nonneg G _ hG

end ArbitraryBasis


end NumStability.Analysis.InnerProductSpace.MetricSelfAdjointTrace
