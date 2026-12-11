import ComputationalMathematics.HDP.Matrix.RealSpectral.InverseOrder
import ComputationalMathematics.HDP.Matrix.RealSpectral.SpectralOrder
import ComputationalMathematics.Analysis.FunctionalCalculus.OperatorLog.Monotonicity
import ComputationalMathematics.Analysis.CStarMatrices.Trace.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-!
# Logarithms preserve positive definite matrix order

Real spectral calculus commutes with entrywise complexification. The standard
C-star logarithm order theorem then reflects to the ordinary real quadratic
PSD order. Inputs need not commute. Invertibility of the lower PSD matrix
implies invertibility of the upper matrix and existence of both spectral logs.
Every choice of valid spectral images satisfies the comparison.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.RealSpectral.LogOrder
open NumStability

/-- The standard entrywise complexification as a real star-algebra homomorphism. -/
def complexHom (n : ℕ) : RealMatrix n →⋆ₐ[ℝ] CStarMatrix (Fin n) (Fin n) ℂ :=
  { finiteComplexCStarMatrixRingHom with
    commutes' := by
      intro r
      ext i j
      by_cases hij : i=j <;>
        simp [Algebra.algebraMap_eq_smul_one, hij]
    map_star' := by
      intro A
      ext i j
      simp [Matrix.star_apply, CStarMatrix.star_apply] }

lemma complexHom_continuous (n : ℕ) : Continuous (complexHom n) :=
  finiteComplexCStarMatrixRingHom_continuous

/-- Complexification commutes with the actual real continuous spectral calculus. -/
lemma complex_cfc {n : ℕ} (A : RealMatrix n) (f : ℝ→ℝ) (hA : RawSymmetric A) :
    finiteComplexCStarMatrix (show RealMatrix n from cfc (p := IsSelfAdjoint) f A) = cfc (p := IsSelfAdjoint) f (finiteComplexCStarMatrix A) := by
  have ha : IsSelfAdjoint A := by
    apply Matrix.isHermitian_iff_isSelfAdjoint.mp
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i j
    simpa using hA j i
  have hb : IsSelfAdjoint (finiteComplexCStarMatrix A) :=
    finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric A hA
  exact (complexHom n).map_cfc (p := IsSelfAdjoint) f A (A.finite_real_spectrum.continuousOn f)
    (complexHom_continuous n) ha hb

lemma image_eq_cfc {n : ℕ} {A E : RealMatrix n} {f : ℝ→ℝ}
    (h : RawSpectralImage A f E) : E=cfc (p := IsSelfAdjoint) f A := by
  rcases h with ⟨a,U,hd,rfl⟩
  exact (native_cfc_eq_rawSpectralSum_of_data hd f).symm


/-- Nonnegativity reflects from the ordinary complexification to the real PSD form. -/
lemma rawPSD_of_complex_nonneg {n : ℕ} {A : RealMatrix n}
    (h : 0 ≤ finiteComplexCStarMatrix A) : RawPSD A := by
  classical
  have hh : (0 : Matrix (Fin n) (Fin n) ℂ) ≤
      (CStarMatrix.ofMatrixStarAlgEquiv : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ]
        CStarMatrix (Fin n) (Fin n) ℂ).symm (finiteComplexCStarMatrix A) :=
    map_nonneg _ h
  have hp : Matrix.PosSemidef (fun i j => (A i j : ℂ)) := by
    simpa [Matrix.nonneg_iff_posSemidef, CStarMatrix.ofMatrixStarAlgEquiv,
      finiteComplexCStarMatrix] using! hh
  refine ⟨?_, ?_⟩
  · intro i j
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i j).re) hp.isHermitian.eq
    simpa [Matrix.conjTranspose_apply] using he.symm
  · intro v
    have hq := hp.dotProduct_mulVec_nonneg (fun i => (v i : ℂ))
    have hr := hq.1
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
      Complex.mul_re, mul_assoc] using hr

lemma complex_nonneg_of_rawPSD {n : ℕ} {A : RealMatrix n} (h : RawPSD A) :
    0 ≤ finiteComplexCStarMatrix A :=
  finiteComplexCStarMatrix_nonneg_of_finitePSD A h.1
    (Matrix_posSemidef.to_finitePSD A ((rawPSD_iff_posSemidef A).1 h))

/-- Logarithms of every pair of genuine real spectral images preserve PSD order. -/
theorem log_images_order {n : ℕ} {X Y LX LY : RealMatrix n}
    (hX : RawPSD X) (hXY : RawLE X Y) (hu : IsUnit X)
    (hLX : RawSpectralImage X Real.log LX) (hLY : RawSpectralImage Y Real.log LY) :
    RawLE LX LY := by
  have hsx : IsStrictlyPositive (finiteComplexCStarMatrix X) :=
    (hu.map finiteComplexCStarMatrixRingHom).isStrictlyPositive
      (complex_nonneg_of_rawPSD hX)
  have horder : finiteComplexCStarMatrix X ≤ finiteComplexCStarMatrix Y := by
    have h := complex_nonneg_of_rawPSD hXY
    change 0 ≤ finiteComplexCStarMatrix (fun i j => Y i j - X i j) at h
    rw [finiteComplexCStarMatrix_sub Y X] at h
    exact sub_nonneg.mp h
  have hl := cstarMatrix_log_le_log _ _ horder hsx
  have hx := (rawPSD_iff_posSemidef X).1 hX
  have hy : RawPSD Y := by
    have hd := (rawPSD_iff_posSemidef (Y-X)).1 hXY
    apply (rawPSD_iff_posSemidef Y).2
    convert hx.add hd using 1; abel
  rw [image_eq_cfc hLX, image_eq_cfc hLY]
  apply rawPSD_of_complex_nonneg
  change 0 ≤ finiteComplexCStarMatrix (fun i j =>
    cfc (p := IsSelfAdjoint) Real.log Y i j - cfc (p := IsSelfAdjoint) Real.log X i j)
  rw [finiteComplexCStarMatrix_sub, complex_cfc Y Real.log hy.1,
    complex_cfc X Real.log hX.1]
  exact sub_nonneg.mpr hl

/-- All ordinary log images exist and compare whenever the lower PSD matrix is invertible. -/
theorem exists_log_images_and_order {n : ℕ} {X Y : RealMatrix n}
    (hX : RawPSD X) (hXY : RawLE X Y) (hu : IsUnit X) :
    IsUnit Y ∧ (∃ LX LY, RawSpectralImage X Real.log LX ∧ RawSpectralImage Y Real.log LY) ∧
      ∀ LX LY, RawSpectralImage X Real.log LX → RawSpectralImage Y Real.log LY → RawLE LX LY := by
  have hy : RawSymmetric Y := by
    intro i j
    have hd := hXY.1 i j
    change Y i j-X i j = Y j i-X j i at hd
    rw [hX.1 i j] at hd
    linarith
  obtain ⟨LX,hLX,_⟩ := existsUnique_spectralImage n X Real.log hX.1
  obtain ⟨LY,hLY,_⟩ := existsUnique_spectralImage n Y Real.log hy
  exact ⟨(isUnit_and_inverse_order_of_rawLE hX hXY hu).1, ⟨LX,LY,hLX,hLY⟩,
    fun _ _ hLX hLY => log_images_order hX hXY hu hLX hLY⟩

end NumStability.HDP.Matrix.RealSpectral.LogOrder
