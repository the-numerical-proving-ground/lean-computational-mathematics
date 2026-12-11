import ComputationalMathematics.Analysis.MatrixInequalities.LiebTrace.Concavity
import ComputationalMathematics.HDP.Matrix.RealSpectral.LogOrder
import ComputationalMathematics.HDP.Matrix.RealSpectral.GoldenThompson

/-!
# Lieb trace concavity on real symmetric positive definite matrices

Transport the existing complex C-star theorem through actual entrywise
complexification and the real spectral logarithm. No commutation is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.RealSpectral.LiebTrace
open NumStability

/-- The trace of `exp (H + log X)` for real matrices, with the logarithm taken by continuous
functional calculus. -/
def traceFunctional {n : ℕ} (H X : RealMatrix n) : ℝ :=
  Matrix.trace (NormedSpace.exp (H + cfc (p := IsSelfAdjoint) Real.log X))

lemma complex_functional_eq {n : ℕ} {H X : RealMatrix n}
    (hH : RawSymmetric H) (hX : RawSymmetric X) :
    liebTraceFunctional (finiteComplexCStarMatrix H) (finiteComplexCStarMatrix X) =
      traceFunctional H X := by
  rw [liebTraceFunctional_eq_normedSpace_exp
    (finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric H hH), CFC.log,
    ← LogOrder.complex_cfc X Real.log hX,
    ← finiteComplexCStarMatrix_add,
    cstarMatrixTrace_normed_exp_finiteComplexCStarMatrix_re]
  rfl

lemma complex_strictPositive {n : ℕ} {X : RealMatrix n}
    (hX : RawPSD X) (hu : IsUnit X) :
    IsStrictlyPositive (finiteComplexCStarMatrix X) :=
  (hu.map finiteComplexCStarMatrixRingHom).isStrictlyPositive
    (LogOrder.complex_nonneg_of_rawPSD hX)

/-- Scalar trace concavity for each fixed real symmetric parameter. -/
theorem trace_concavity {n : ℕ} {H X Y : RealMatrix n}
    (hH : RawSymmetric H) (hX : RawPSD X) (hXu : IsUnit X)
    (hY : RawPSD Y) (hYu : IsUnit Y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * traceFunctional H X + b * traceFunctional H Y ≤
      traceFunctional H (a • X + b • Y) := by
  have h := (liebTraceConcavityTarget_all
    (finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric H hH)).2
      (complex_strictPositive hX hXu) (complex_strictPositive hY hYu) ha hb hab
  have hs : RawSymmetric (a • X + b • Y) := by
    intro i j
    change a * X i j + b * Y i j = a * X j i + b * Y j i
    rw [hX.1 i j, hY.1 i j]
  have hm : finiteComplexCStarMatrix (a • X + b • Y) =
      a • finiteComplexCStarMatrix X + b • finiteComplexCStarMatrix Y := by
    change (LogOrder.complexHom n) (a • X + b • Y) =
      a • (LogOrder.complexHom n) X + b • (LogOrder.complexHom n) Y
    simp only [map_add, map_smul]
  rw [← hm, complex_functional_eq hH hX.1, complex_functional_eq hH hY.1,
    complex_functional_eq hH hs] at h
  exact h

/-- The trace formula is independent of every choice of real spectral data. -/
lemma image_trace_eq {n : ℕ} {H X LX E : RealMatrix n}
    (hL : RawSpectralImage X Real.log LX)
    (hE : RawSpectralImage (H + LX) Real.exp E) :
    Matrix.trace E = traceFunctional H X := by
  rw [rawSpectralImage_exp_eq_exp hE, LogOrder.image_eq_cfc hL]
  rfl

/-- Every valid spectral realization satisfies Lieb's trace comparison. -/
theorem spectral_images_concavity {n : ℕ} {H X Y LX LY LZ EX EY EZ : RealMatrix n}
    (hH : RawSymmetric H) (hX : RawPSD X) (hXu : IsUnit X)
    (hY : RawPSD Y) (hYu : IsUnit Y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hLX : RawSpectralImage X Real.log LX) (hLY : RawSpectralImage Y Real.log LY)
    (hLZ : RawSpectralImage (a • X + b • Y) Real.log LZ)
    (hEX : RawSpectralImage (H + LX) Real.exp EX)
    (hEY : RawSpectralImage (H + LY) Real.exp EY)
    (hEZ : RawSpectralImage (H + LZ) Real.exp EZ) :
    a * Matrix.trace EX + b * Matrix.trace EY ≤ Matrix.trace EZ := by
  rw [image_trace_eq hLX hEX, image_trace_eq hLY hEY, image_trace_eq hLZ hEZ]
  exact trace_concavity hH hX hXu hY hYu ha hb hab

/-- The positive definite real cone contains every convex combination. -/
lemma positive_definite_combination {n : ℕ} {X Y : RealMatrix n}
    (hX : RawPSD X) (hXu : IsUnit X) (hY : RawPSD Y) (hYu : IsUnit Y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RawPSD (a • X + b • Y) ∧ IsUnit (a • X + b • Y) := by
  have hx : Matrix.PosDef X := ((rawPSD_iff_posSemidef X).1 hX).posDef_iff_isUnit.mpr hXu
  have hy : Matrix.PosDef Y := ((rawPSD_iff_posSemidef Y).1 hY).posDef_iff_isUnit.mpr hYu
  have hp : Matrix.PosDef (a • X + b • Y) := by
    by_cases hz : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [hz, hb1] using hy
    · exact (hx.smul (lt_of_le_of_ne ha (Ne.symm hz))).add_posSemidef (hy.posSemidef.smul hb)
  exact ⟨(rawPSD_iff_posSemidef _).2 hp.posSemidef, hp.isUnit⟩

private lemma image_symmetric {n : ℕ} {X E : RealMatrix n} {f : ℝ → ℝ}
    (h : RawSpectralImage X f E) : RawSymmetric E := by
  rcases h with ⟨lam, U, _, rfl⟩
  exact rawSpectralSum_symmetric f lam U

/-- All six spectral images in the real trace comparison exist. -/
theorem exists_spectral_images {n : ℕ} {H X Y : RealMatrix n}
    (hH : RawSymmetric H) (hX : RawPSD X) (hY : RawPSD Y)
    (a b : ℝ) :
    ∃ LX LY LZ EX EY EZ : RealMatrix n,
      RawSpectralImage X Real.log LX ∧ RawSpectralImage Y Real.log LY ∧
      RawSpectralImage (a • X + b • Y) Real.log LZ ∧
      RawSpectralImage (H + LX) Real.exp EX ∧ RawSpectralImage (H + LY) Real.exp EY ∧
      RawSpectralImage (H + LZ) Real.exp EZ := by
  have hz : RawSymmetric (a • X + b • Y) := by
    intro i j
    change a * X i j + b * Y i j = a * X j i + b * Y j i
    rw [hX.1 i j, hY.1 i j]
  obtain ⟨LX, hLX, _⟩ := existsUnique_spectralImage n X Real.log hX.1
  obtain ⟨LY, hLY, _⟩ := existsUnique_spectralImage n Y Real.log hY.1
  obtain ⟨LZ, hLZ, _⟩ := existsUnique_spectralImage n (a • X + b • Y) Real.log hz
  have hs (M : RealMatrix n) (hM : RawSymmetric M) : RawSymmetric (H + M) := by
    intro i j
    change H i j + M i j = H j i + M j i
    rw [hH i j, hM i j]
  obtain ⟨EX, hEX, _⟩ := existsUnique_spectralImage n (H + LX) Real.exp (hs LX (image_symmetric hLX))
  obtain ⟨EY, hEY, _⟩ := existsUnique_spectralImage n (H + LY) Real.exp (hs LY (image_symmetric hLY))
  obtain ⟨EZ, hEZ, _⟩ := existsUnique_spectralImage n (H + LZ) Real.exp (hs LZ (image_symmetric hLZ))
  exact ⟨LX, LY, LZ, EX, EY, EZ, hLX, hLY, hLZ, hEX, hEY, hEZ⟩

end NumStability.HDP.Matrix.RealSpectral.LiebTrace
