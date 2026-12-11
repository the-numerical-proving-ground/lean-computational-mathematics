import ComputationalMathematics.Analysis.Eigenvalues.CourantFischer
import ComputationalMathematics.HDP.Matrix.RealSpectral.FunctionalCalculus
import Mathlib.Tactic.Linarith

/-!
# Trace order for arbitrary increasing real spectral functions

Positive semidefinite matrix order compares all decreasingly ordered eigenvalues
by Courant–Fischer. Applying any nondecreasing real function and summing proves
trace order without commutation or regularity assumptions. Coordinate spectral
data built from any orthonormal eigenbasis supplies the ordered realization;
basis independence transfers the result to every valid spectral image.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace NumStability.HDP.Matrix.RealSpectral.TraceOrder

/-- An arbitrary complete orthonormal eigenbasis gives the full coordinate spectral data. -/
lemma data_of_eigenbasis {n : ℕ} {X : RealMatrix n} (hX : X.IsHermitian)
    (lam : Fin n → ℝ) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (heigen : ∀ i, X.toEuclideanLin (b i) = lam i • b i) :
    RawSpectralData X lam (fun r i => b i r) := by
  classical
  let U : RealMatrix n := fun r i => b i r
  have hcol (i j : Fin n) : (∑ r, U r i * U r j) = if i = j then 1 else 0 := by
    simpa [U, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
      (orthonormal_iff_ite.mp b.orthonormal i j)
  have hleft : star U * U = 1 := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hcol i j
  have hright : U * star U = 1 := mul_eq_one_comm.mp hleft
  have heq (r i : Fin n) : (∑ s, X r s * U s i) = lam i * U r i := by
    simpa only [U, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.smul_apply, smul_eq_mul] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v r) (heigen i)
  have hdiag : X * U = U * Matrix.diagonal lam := by
    ext r i
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm] using heq r i
  have hrec : X = U * Matrix.diagonal lam * star U := by
    calc
      X = X * (U * star U) := by rw [hright, mul_one]
      _ = (X * U) * star U := (mul_assoc _ _ _).symm
      _ = _ := by rw [hdiag]
  refine ⟨?_, hcol, ?_, ?_, heq⟩
  · intro r s
    simpa using hX.apply s r
  · intro r s
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
      congrArg (fun M : RealMatrix n => M r s) hright
  · intro r s
    have h := congrArg (fun M : RealMatrix n => M r s) hrec
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, mul_assoc,
      mul_comm, mul_left_comm] using h

/-- The decreasing canonical eigenvalue list admits valid coordinate spectral data. -/
lemma ordered_data {n : ℕ} {X : RealMatrix n} (hX : X.IsHermitian) :
    RawSpectralData X (NumStability.hermitianOrderedEigenvalue hX)
      (fun r i => NumStability.hermitianOrderedEigenbasis hX i r) :=
  data_of_eigenbasis hX _ _ (NumStability.hermitianOrderedEigenbasis_apply hX)

/-- The trace of a spectral image is the sum of the scalar function on its eigenvalues. -/
lemma trace_spectralSum {n : ℕ} {X : RealMatrix n} {lam : Fin n → ℝ}
    {U : RealMatrix n} (hd : RawSpectralData X lam U) (f : ℝ → ℝ) :
    Matrix.trace (RawSpectralSum f lam U) = ∑ i, f (lam i) := by
  simp only [Matrix.trace, Matrix.diag, RawSpectralSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ r, f (lam i) * U r i * U r i) = f (lam i) * ∑ r, U r i * U r i := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = f (lam i) := by rw [hd.2.1 i i, ite_eq_left rfl, mul_one]

/-- Positive semidefinite order compares the real Rayleigh forms on every vector. -/
lemma rayleigh_mono {n : ℕ} {X Y : RealMatrix n} (hXY : RawLE X Y)
    (v : EuclideanSpace ℝ (Fin n)) :
    NumStability.matrixRayleighForm X v ≤ NumStability.matrixRayleighForm Y v := by
  have hn : 0 ≤ NumStability.matrixRayleighForm (Y - X) v := by
    simpa [NumStability.matrixRayleighForm, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_sub_distrib, sub_mul, mul_sub, mul_assoc, mul_comm, mul_left_comm] using hXY.2 v
  have heq : NumStability.matrixRayleighForm Y v = NumStability.matrixRayleighForm X v +
      NumStability.matrixRayleighForm (Y - X) v := by
    simp [NumStability.matrixRayleighForm, Matrix.toLpLin_apply, inner_sub_right]
  linarith

/-- Positive semidefinite order compares every ordered eigenvalue, with multiplicities. -/
lemma ordered_eigenvalue_mono {n : ℕ} {X Y : RealMatrix n}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXY : RawLE X Y) (i : Fin n) :
    NumStability.hermitianOrderedEigenvalue hX i ≤ NumStability.hermitianOrderedEigenvalue hY i := by
  obtain ⟨E, hdim, hlower, _, _⟩ := NumStability.hermitian_courantFischer_maxMin X hX i
  obtain ⟨_, _, _, _, hupper⟩ := NumStability.hermitian_courantFischer_maxMin Y hY i
  obtain ⟨v, hv, hnorm, hYv⟩ := hupper E hdim
  exact (hlower v hv hnorm).trans ((rayleigh_mono hXY v).trans hYv)

/-- Every valid spectral image pair preserves scalar trace order for a nondecreasing function. -/
theorem trace_le_trace_of_monotone {n : ℕ} {X Y FX FY : RealMatrix n} {f : ℝ → ℝ}
    (hf : Monotone f) (hXY : RawLE X Y)
    (hFX : RawSpectralImage X f FX) (hFY : RawSpectralImage Y f FY) :
    Matrix.trace FX ≤ Matrix.trace FY := by
  obtain ⟨lam, U, hdX, rfl⟩ := hFX
  obtain ⟨mu, V, hdY, rfl⟩ := hFY
  have hX := raw_data_isHermitian hdX
  have hY := raw_data_isHermitian hdY
  rw [raw_spectralSum_basis_independent hdX (ordered_data hX) f,
    raw_spectralSum_basis_independent hdY (ordered_data hY) f,
    trace_spectralSum (ordered_data hX) f, trace_spectralSum (ordered_data hY) f]
  exact Finset.sum_le_sum fun i _ => hf (ordered_eigenvalue_mono hX hY hXY i)

end NumStability.HDP.Matrix.RealSpectral.TraceOrder
