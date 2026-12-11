import ComputationalMathematics.Analysis.MatrixBernstein.RealBernstein
import ComputationalMathematics.HDP.Matrix.RealSpectral.ExtremaContinuity
import Mathlib.LinearAlgebra.Eigenspace.Basic


/-!
# TraceExponential

Actual real eigenvalues under complexification and the single-trace exponential bound.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.RealSpectral
open NumStability
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.CGF
open NumStability.MatrixBernsteinGeneralLaw.SumMGF
open NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization
open NumStability.MatrixInequalities.GoldenThompson

/-- Real square matrices as a real normed space under the entrywise supremum norm. -/
local instance traceExponentialRealNS {n : ℕ} : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel measurable structure on real square matrices. -/
local instance traceExponentialRealMS {n : ℕ} : MeasurableSpace (RealMatrix n) := borel _
local instance traceExponentialRealBS {n : ℕ} : BorelSpace (RealMatrix n) := ⟨rfl⟩
/-- The Borel measurable structure on complex C⋆-matrices. -/
local instance traceExponentialComplexMS {n : ℕ} : MeasurableSpace (CStarMatrix (Fin n) (Fin n) ℂ) := borel _
local instance traceExponentialComplexBS {n : ℕ} : BorelSpace (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
local instance traceExponentialComplexFD {n : ℕ} : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ]
    CStarMatrix (Fin n) (Fin n) ℂ).toLinearEquiv.finiteDimensional
local instance traceExponentialRealFD {n : ℕ} : FiniteDimensional ℝ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  FiniteDimensional.trans ℝ ℂ _
/-- Complex C⋆-matrices as a normed algebra over `ℚ`, by restriction of scalars from `ℂ`. -/
local instance traceExponentialRatNA {n : ℕ} : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _


/-- Genuine real nonzero-vector eigenvalues survive entrywise complexification. -/
lemma real_eigenvalue_mem_complex_spectrum {n : ℕ} {A : RealMatrix n} {z : ℝ}
    (hz : z ∈ realEigenvalueSet A) :
    z ∈ spectrum ℝ (finiteComplexCStarMatrix A) := by
  classical
  obtain ⟨v, hv, he⟩ := hz
  let AC : Matrix (Fin n) (Fin n) ℂ := fun i j => (A i j : ℂ)
  let w : Fin n → ℂ := fun i => (v i : ℂ)
  have hw : w ≠ 0 := by
    intro h
    apply hv
    funext i
    have hi := congrFun h i
    change (v i : ℂ) = 0 at hi
    change v i = 0
    exact_mod_cast hi
  have heC : Matrix.toLinAlgEquiv' AC w = (z : ℂ) • w := by
    funext i
    change (∑ j, (A i j : ℂ) * (v j : ℂ)) = (z : ℂ) * (v i : ℂ)
    exact_mod_cast he i
  have hev : Module.End.HasEigenvector (Matrix.toLinAlgEquiv' AC) (z : ℂ) w :=
    ⟨Module.End.mem_eigenspace_iff.mpr heC, hw⟩
  have hs : (z : ℂ) ∈ spectrum ℂ AC := by
    rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' :
      Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ)) AC]
    exact (Module.End.hasEigenvalue_of_hasEigenvector hev).mem_spectrum
  have hr : z ∈ spectrum ℝ AC := spectrum.of_algebraMap_mem ℂ hs
  change z ∈ spectrum ℝ AC
  exact hr

/-- The actual largest real eigenvalue has one positive trace witness. -/
lemma exp_largest_le_trace {n : ℕ} (hn : 0 < n) {A : RealMatrix n}
    (hA : RawSymmetric A) (theta : ℝ) :
    Real.exp (theta * largestEigenvalue A) ≤
      trExp (theta • finiteComplexCStarMatrix A) := by
  have hs := real_eigenvalue_mem_complex_spectrum
    (raw_eigenvalue_set_properties hn A hA).2.2.2.1
  exact exp_le_trExp_of_mem_spectrum
    (finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric A hA) theta hs


/-- The actual raw-spectral maximum of the zero matrix is zero in every positive dimension. -/
lemma largest_zero {n : ℕ} (hn : 0 < n) : largestEigenvalue (0 : RealMatrix n) = 0 := by
  have hs : RawSymmetric (0 : RealMatrix n) := by intro i j; rfl
  obtain ⟨w, hw, he⟩ := (raw_eigenvalue_set_properties hn (0 : RealMatrix n) hs).2.2.2.1
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hp := he i
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_right hi


end NumStability.HDP.Matrix.RealSpectral
