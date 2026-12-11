import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.BernsteinTraceBoundOperatorNorm.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.LogMGF
import ComputationalMathematics.HDP.Matrix.RealSpectral.BernsteinBounds
import ComputationalMathematics.HDP.Matrix.RealSpectral.TraceOrder

/-!
# Proof of the matrix Bernstein trace bound

Boundedness gives integrability of all moments. The first inequality of the chain is the
matrix log-MGF bound. For the second, the random matrices are embedded into complex
`C⋆`-matrices, where `log 𝔼 exp(θ Xᵢ) ≤ g 𝔼 Xᵢ²` holds in the Loewner order; the resulting
order `∑ᵢ Lᵢ ≤ g Z` between real symmetric matrices is turned into a trace inequality by
monotonicity of `A ↦ tr exp(A)`. The remaining steps use a spectral decomposition of `Z`:
the eigenvalues of `exp(g Z)` are the exponentials of those of `g Z`, the trace is their sum,
and for a positive semidefinite matrix the largest eigenvalue equals the operator norm.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.BernsteinTraceBoundOperatorNorm
open NumStability
open NumStability.HDP.Matrix.RealSpectral
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.CGF
open NumStability.MatrixBernsteinGeneralLaw.SumMGF
open NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization

/-- Real `n × n` matrices as a normed real vector space (entrywise norm). -/
local instance realNS (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMS (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _
/-- Real `n × n` matrices with their Borel σ-algebra form a Borel space. -/
local instance realBS (n : ℕ) : BorelSpace (RealMatrix n) := ⟨rfl⟩
/-- The Borel σ-algebra on complex `n × n` `C⋆`-matrices. -/
local instance complexMS (n : ℕ) : MeasurableSpace (CStarMatrix (Fin n) (Fin n) ℂ) := borel _
/-- Complex `n × n` `C⋆`-matrices with their Borel σ-algebra form a Borel space. -/
local instance complexBS (n : ℕ) : BorelSpace (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
/-- Complex `n × n` `C⋆`-matrices form a finite-dimensional complex vector space. -/
local instance complexFD (n : ℕ) : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ]
    CStarMatrix (Fin n) (Fin n) ℂ).toLinearEquiv.finiteDimensional
/-- Complex `n × n` `C⋆`-matrices form a finite-dimensional real vector space. -/
local instance realFD (n : ℕ) : FiniteDimensional ℝ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  FiniteDimensional.trans ℝ ℂ _
/-- The normed `ℚ`-algebra structure on complex `C⋆`-matrices obtained by restricting
scalars from `ℂ`. -/
local instance ratNA (n : ℕ) : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private theorem complex_exp_smul {n : ℕ} (θ : ℝ) (A : RealMatrix n) :
    NormedSpace.exp (θ • finiteComplexCStarMatrix A) =
      finiteComplexCStarMatrix (finiteMatrixExp (θ • A)) := by
  have hs : finiteComplexCStarMatrix (θ • A) = θ • finiteComplexCStarMatrix A :=
    map_smul realMatrixComplexificationCLM θ A
  have he : finiteComplexCStarMatrix (finiteMatrixExp (θ • A)) =
      NormedSpace.exp (finiteComplexCStarMatrix (θ • A)) :=
    finiteComplexCStarMatrix_finiteMatrixExp (θ • A)
  rw [hs] at he
  exact he.symm

private theorem data_smul {n : ℕ} {A : RealMatrix n} {lam : Fin n → ℝ}
    {U : RealMatrix n} (h : RawSpectralData A lam U) (θ : ℝ) :
    RawSpectralData (θ • A) (fun i => θ * lam i) U := by
  refine ⟨?_, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro r s
    change θ * A r s = θ * A s r
    rw [h.1 r s]
  · intro r s
    change θ * A r s = ∑ i, (θ * lam i) * U r i * U s i
    rw [h.2.2.2.1 r s, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro r i
    change (∑ s, (θ * A r s) * U s i) = (θ * lam i) * U r i
    calc
      _ = θ * ∑ s, A r s * U s i := by simp only [Finset.mul_sum, mul_assoc]
      _ = _ := by rw [h.2.2.2.2 r i]; ring

private theorem data_image {n : ℕ} {A : RealMatrix n} {lam : Fin n → ℝ}
    {U : RealMatrix n} (h : RawSpectralData A lam U) (f : ℝ → ℝ) :
    RawSpectralData (RawSpectralSum f lam U) (fun i => f (lam i)) U := by
  refine ⟨rawSpectralSum_symmetric f lam U, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro r s
    rfl
  · intro r i
    have hm : RawSpectralSum f lam U * U = U * Matrix.diagonal (fun j => f (lam j)) := by
      rw [raw_sum_eq_conjugate, Matrix.mul_assoc, raw_columns_star_mul_self h, Matrix.mul_one]
    change (RawSpectralSum f lam U * U) r i = f (lam i) * U r i
    rw [hm, Matrix.mul_diagonal, mul_comm]

private theorem exponential_facts {n : ℕ} (hn : 0 < n) {A : RealMatrix n}
    (hA : RawSymmetric A) {θ : ℝ} (hθ : 0 ≤ θ) :
    NumStability.HDP.Matrix.RealSpectral.largestEigenvalue (matrixExp (θ • A)) =
        Real.exp (θ * NumStability.HDP.Matrix.RealSpectral.largestEigenvalue A) ∧
      0 ≤ Matrix.trace (matrixExp (θ • A)) ∧
      NumStability.HDP.Matrix.RealSpectral.largestEigenvalue (matrixExp (θ • A)) ≤
        Matrix.trace (matrixExp (θ • A)) ∧
      Matrix.trace (matrixExp (θ • A)) ≤
        (n : ℝ) * Real.exp (θ * NumStability.HDP.Matrix.RealSpectral.largestEigenvalue A) := by
  classical
  obtain ⟨lam, U, hd⟩ := exists_raw_data A hA
  have hθd := data_smul hd θ
  have heq : RawSpectralSum Real.exp (fun i => θ * lam i) U = matrixExp (θ • A) :=
    rawSpectralImage_exp_eq_exp ⟨_, _, hθd, rfl⟩
  have hE : RawSpectralData (matrixExp (θ • A)) (fun i => Real.exp (θ * lam i)) U := by
    rw [← heq]
    exact data_image hθd Real.exp
  have hmaxA := raw_list_max_properties hn hd
  have hmaxE := raw_list_max_properties hn hE
  have htrace : Matrix.trace (matrixExp (θ • A)) = ∑ i, Real.exp (θ * lam i) := by
    rw [← heq]
    exact TraceOrder.trace_spectralSum hθd Real.exp
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · obtain ⟨i, hi⟩ := hmaxE.1
      rw [← hi]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmaxA.2 i) hθ)
    · obtain ⟨i, hi⟩ := hmaxA.1
      rw [← hi]
      exact hmaxE.2 i
  · rw [htrace]
    exact Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
  · obtain ⟨i, hi⟩ := hmaxE.1
    rw [← hi, htrace]
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin n => Real.exp (θ * lam j))
      (fun j _ => (Real.exp_pos (θ * lam j)).le) (Finset.mem_univ i)
  · rw [htrace]
    calc
      _ ≤ ∑ _i : Fin n, Real.exp (θ * NumStability.HDP.Matrix.RealSpectral.largestEigenvalue A) :=
        Finset.sum_le_sum (fun i _ => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hmaxA.2 i) hθ))
      _ = _ := by simp

private theorem psd_largest_eq_norm {n : ℕ} (hn : 0 < n) {A : RealMatrix n}
    (hA : RawPSD A) : NumStability.HDP.Matrix.RealSpectral.largestEigenvalue A =
      realMatrixOperatorNorm A := by
  obtain ⟨lam, U, hd⟩ := exists_raw_data A hA.1
  have hnonneg := (rawPSD_iff_eigenvalues_nonnegative n A lam U hd).mp hA
  have he : (fun i => |lam i|) = lam := funext (fun i => abs_of_nonneg (hnonneg i))
  rw [euclidean_operator_norm_eq_sup_abs hn hd, he]
  exact largest_eigenvalue_eq_sup_range hd

theorem contract : bernsteinTraceBoundStatement.{u} := by
  intro n N hn
  dsimp only
  intro Ω _ μ _ X K hm hsym hmean hb hind hK θ hθ hwindow
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let Q : Fin N → Ω → CStarMatrix (Fin n) (Fin n) ℂ :=
    fun i o => finiteComplexCStarMatrix (X i o)
  let M : Fin N → RealMatrix n := fun i => ∫ o, matrixExp (θ • X i o) ∂μ
  let Z : RealMatrix n := ∑ i, ∫ o, (X i o)^2 ∂μ
  let g : ℝ := (θ^2/2) / (1 - |θ| * K / 3)
  have hwin : θ*K < 3 := (lt_div_iff₀ hK).mp hwindow
  have hg : 0 ≤ g := by
    change 0 ≤ (θ^2/2) / (1 - |θ| * K / 3)
    rw [abs_of_nonneg hθ]
    exact bernsteinG_nonneg hwin
  have hmom := actual_moments μ X hm hb
  have hmgf := LogMGF.real_log_mgf hn μ X K hm hsym hb hind θ hθ
  have hQm (i : Fin N) : Measurable (Q i) :=
    realMatrixComplexificationCLM.continuous.measurable.comp (hm i)
  have hQs (i : Fin N) : ∀ᵐ o ∂μ, IsSelfAdjoint (Q i o) :=
    (hsym i).mono (fun _ h => finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric _ h)
  have hQb (i : Fin N) : ∀ᵐ o ∂μ, ‖Q i o‖ ≤ K := by
    simpa only [Q, norm_complexification_eq_real_operatorNorm] using hb i
  have hQmean (i : Fin N) : (∫ o, Q i o ∂μ) = 0 := by
    change (∫ o, finiteComplexCStarMatrix (X i o) ∂μ) = 0
    rw [integral_complexification (hmom i).1, hmean i, complexification_matrix_zero]
  have hVar : (∑ i, ∫ o, Q i o * Q i o ∂μ) = finiteComplexCStarMatrix Z := by
    simpa only [Q, Z, pow_two] using variance_complexification μ X hm hK.le hb
  have hVarPos : 0 ≤ finiteComplexCStarMatrix Z := by
    rw [← hVar]
    apply Finset.sum_nonneg
    intro i _
    have hi := integrable_square_of_bound μ (hQm i).aestronglyMeasurable hK.le (hQb i)
    have ho := cstar_integral_mono_ae (integrable_const (0 : CStarMatrix (Fin n) (Fin n) ℂ)) hi
      (by filter_upwards [hQs i] with o ho; exact cstarMatrix_selfAdjoint_mul_self_nonneg ho)
    simpa only [integral_zero] using ho
  have hZ : RawPSD Z := LogOrder.rawPSD_of_complex_nonneg hVarPos
  have hZmaxCore : NumStability.HDP.Matrix.RealSpectral.largestEigenvalue Z = realMatrixOperatorNorm Z :=
    psd_largest_eq_norm hn hZ
  have hZmax : largestEigenvalue Z = realMatrixOperatorNorm Z := hZmaxCore
  have hMean (i : Fin N) :
      (∫ o, NormedSpace.exp (θ • Q i o) ∂μ) = finiteComplexCStarMatrix (M i) := by
    have heq (o : Ω) : NormedSpace.exp (θ • Q i o) = finiteComplexCStarMatrix (matrixExp (θ • X i o)) :=
      complex_exp_smul θ (X i o)
    simp_rw [heq]
    exact integral_complexification (hmgf.1 i)
  refine ⟨fun i => (hmom i).2, hmgf.1, hmgf.2.2.1, hZ, hZmax,
    hmgf.2.1, hmgf.2.2.2.1, ?_⟩
  intro L hLog
  have hLogC (i : Fin N) : CFC.log (∫ o, NormedSpace.exp (θ • Q i o) ∂μ) =
      finiteComplexCStarMatrix (L i) := by
    rw [hMean]
    change cfc (p := IsSelfAdjoint) Real.log (finiteComplexCStarMatrix (M i)) = _
    rw [← LogOrder.complex_cfc (M i) Real.log (hmgf.2.1 i).1.1,
      ← LogOrder.image_eq_cfc (hLog i)]
  have hLC : (∑ i, finiteComplexCStarMatrix (L i)) ≤
      bernsteinG θ K • (∑ i, ∫ o, Q i o * Q i o ∂μ) := by
    calc
      _ ≤ ∑ i, bernsteinG θ K • (∫ o, Q i o * Q i o ∂μ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← hLogC i]
        exact log_integral_exp_le_bernstein_variance μ (hQm i).aestronglyMeasurable
          (hQs i) (hQmean i) hθ hwin (hQb i)
      _ = _ := by rw [Finset.smul_sum]
  have hOrder : RawLE (∑ i, L i) (g • Z) := by
    apply LogOrder.rawPSD_of_complex_nonneg
    have hsub : finiteComplexCStarMatrix ((g • Z) - ∑ i, L i) =
        finiteComplexCStarMatrix (g • Z) - finiteComplexCStarMatrix (∑ i, L i) :=
      map_sub realMatrixComplexificationCLM _ _
    rw [hsub]
    have hs : finiteComplexCStarMatrix (∑ i, L i) = ∑ i, finiteComplexCStarMatrix (L i) :=
      map_sum realMatrixComplexificationCLM _ _
    have hsm : finiteComplexCStarMatrix (g • Z) = g • finiteComplexCStarMatrix Z :=
      map_smul realMatrixComplexificationCLM _ _
    rw [hs, hsm]
    apply sub_nonneg.mpr
    simpa only [hVar, bernsteinG, g, abs_of_nonneg hθ] using hLC
  have hLsym : RawSymmetric (∑ i, L i) := by
    have heach (i : Fin N) : RawSymmetric (L i) := by
      obtain ⟨lam, U, _, he⟩ := hLog i
      rw [he]
      exact rawSpectralSum_symmetric Real.log lam U
    intro r s
    simpa only [Matrix.sum_apply] using Finset.sum_congr rfl
      (fun i (_ : i ∈ Finset.univ) => heach i r s)
  have hgZsym : RawSymmetric (g • Z) := by
    intro r s
    change g * Z r s = g * Z s r
    rw [hZ.1 r s]
  have hImgL : RawSpectralImage (∑ i, L i) Real.exp (matrixExp (∑ i, L i)) := by
    obtain ⟨E, he, _⟩ := existsUnique_spectralImage n (∑ i, L i) Real.exp hLsym
    have heq : E = matrixExp (∑ i, L i) := rawSpectralImage_exp_eq_exp he
    rw [← heq]
    exact he
  have hImgZ : RawSpectralImage (g • Z) Real.exp (matrixExp (g • Z)) := by
    obtain ⟨E, he, _⟩ := existsUnique_spectralImage n (g • Z) Real.exp hgZsym
    have heq : E = matrixExp (g • Z) := rawSpectralImage_exp_eq_exp he
    rw [← heq]
    exact he
  have hTrace := TraceOrder.trace_le_trace_of_monotone Real.exp_monotone hOrder hImgL hImgZ
  have hFacts := exponential_facts hn hZ.1 hg
  have hThird : Matrix.trace (matrixExp (g • Z)) ≤
      (n : ℝ) * largestEigenvalue (matrixExp (g • Z)) := by
    change Matrix.trace (matrixExp (g • Z)) ≤
      (n : ℝ) * NumStability.HDP.Matrix.RealSpectral.largestEigenvalue (matrixExp (g • Z))
    rw [hFacts.1]
    exact hFacts.2.2.2
  have hFirst := hmgf.2.2.2.2 L hLog
  refine ⟨hFirst, hTrace, hThird, congrArg ((n : ℝ) * ·) hFacts.1, ?_, ?_⟩
  · rw [hZmax]
  · have hLast : Matrix.trace (matrixExp (g • Z)) ≤ (n : ℝ) * Real.exp (g * realMatrixOperatorNorm Z) := by
      calc
        _ ≤ (n : ℝ) * Real.exp (g * NumStability.HDP.Matrix.RealSpectral.largestEigenvalue Z) := hFacts.2.2.2
        _ = _ := by rw [hZmaxCore]
    exact hFirst.trans (hTrace.trans hLast)

end NumStability.HDP.Contract.BernsteinTraceBoundOperatorNorm
