import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalChordalHerbst
import ComputationalMathematics.HDP.Scalar.SubGaussian.MGF

/-!
# Actual Haar-law transport and intrinsic psi2 bound for SO observables

This module imports the genuine all-dimensional actual
Haar centered-Laplace theorem. The law hypothesis is equality of the actual
pushforward measure with the canonical actual SO Haar probability. Genuine
map-integral and integrability equalities transfer the mean and centered law
to every measurable realization. The resulting HasSubgaussianMGF proxy is
16L²/n, and the existing intrinsic PsiTwoNorm theorem yields the literal
constant (16384*exp 1)L/sqrt n, including L=0. No caller MGF/entropy profile,
new probability model, or corrected Lipschitz-infimum contract is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarLawSubgaussian
open OrthogonalLinearization Frobenius OrthogonalChordalPolynomialApproximation
  OrthogonalChordalHerbst NumStability.HDP.Scalar.SubGaussian
/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

/-- The named Frobenius chordal premise gives genuine compact-Haar integrability. -/
theorem haar_chordal_integrable {n : ℕ} (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A-f B| ≤ (L : ℝ)*frobeniusDistance n A B) :
    Integrable f (probabilityHaar n) :=
  (chordal_lipschitz_continuous f L hLip).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)

/-- Actual pushforward equality gives actual equality of continuous-observable integrals. -/
theorem integral_comp_eq_haar {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (X : Ω → SpecialOrthogonal n) (hX : Measurable X)
    (hLaw : μ.map X = probabilityHaar n) (g : SpecialOrthogonal n → ℝ) (hg : Continuous g) :
    (∫ ω, g (X ω) ∂μ) = ∫ A, g A ∂probabilityHaar n := by
  have hm : AEStronglyMeasurable g (μ.map X) := by
    rw [hLaw]
    exact hg.aestronglyMeasurable
  have h := integral_map hX.aemeasurable hm
  rw [hLaw] at h
  exact h.symm

/-- The same actual law transports integrability to every measurable realization. -/
theorem chordal_comp_integrable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (X : Ω → SpecialOrthogonal n) (hX : Measurable X)
    (hLaw : μ.map X = probabilityHaar n) (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A-f B| ≤ (L : ℝ)*frobeniusDistance n A B) :
    Integrable (fun ω => f (X ω)) μ := by
  have hi : Integrable f (μ.map X) := by
    rw [hLaw]
    exact haar_chordal_integrable f L hLip
  exact (integrable_map_measure hi.aestronglyMeasurable hX.aemeasurable).mp hi

/-- The actual universal Haar Laplace bound gives the actual centered
HasSubgaussianMGF bound on every measurable full-law realization. -/
@[nolint unusedArguments]
theorem chordal_centered_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (X : Ω → SpecialOrthogonal n) (hX : Measurable X)
    (hLaw : μ.map X = probabilityHaar n) (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A-f B| ≤ (L : ℝ)*frobeniusDistance n A B) :
    HasSubgaussianMGF (fun ω => f (X ω)-∫ z, f (X z) ∂μ)
      (16*L^2/(n : ℝ≥0)) μ := by
  let c : ℝ≥0 := 16*L^2/(n : ℝ≥0)
  have hc : (c : ℝ) = 16*(L : ℝ)^2/(n : ℝ) := by simp [c]
  have hfc := chordal_lipschitz_continuous f L hLip
  have hHaar : HasSubgaussianMGF (fun A => f A-∫ B, f B ∂probabilityHaar n)
      c (probabilityHaar n) := by
    constructor
    · intro t
      have hcont : Continuous (fun A => Real.exp (t*(f A-∫ B, f B ∂probabilityHaar n))) :=
        Real.continuous_exp.comp (continuous_const.mul (hfc.sub continuous_const))
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · intro t
      change (∫ A, Real.exp (t*(f A-∫ B, f B ∂probabilityHaar n)) ∂probabilityHaar n) ≤
        Real.exp ((c : ℝ)*t^2/2)
      apply (integral_exp_centered_le_all_dimensions hn f L hLip t).trans_eq
      congr 1
      rw [hc]
      ring
  have hm := integral_comp_eq_haar μ X hX hLaw f hfc
  have hmap : HasSubgaussianMGF (fun A => f A-∫ B, f B ∂probabilityHaar n) c (μ.map X) := by
    rw [hLaw]
    exact hHaar
  have h := HasSubgaussianMGF.of_map hX.aemeasurable hmap
  change HasSubgaussianMGF (fun ω => f (X ω)-∫ B, f B ∂probabilityHaar n) c μ at h
  rw [← hm] at h
  exact h

/-- The existing intrinsic PsiTwoNorm estimate, with its genuine zero-proxy
branch, gives the same actual full-law bound when L=0. -/
theorem chordal_centered_psiTwoNorm_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (X : Ω → SpecialOrthogonal n) (hX : Measurable X)
    (hLaw : μ.map X = probabilityHaar n) (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A-f B| ≤ (L : ℝ)*frobeniusDistance n A B) :
    PsiTwoNorm μ (fun ω => f (X ω)-∫ z, f (X z) ∂μ) ≤
      ENNReal.ofReal ((16384*Real.exp 1)*(L : ℝ)/Real.sqrt (n : ℝ)) := by
  have hi := chordal_comp_integrable μ X hX hLaw f L hLip
  have hm : (∫ ω, (f (X ω)-∫ z, f (X z) ∂μ) ∂μ) = 0 := by
    rw [integral_sub hi (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hmeas : Measurable (fun ω => f (X ω)-∫ z, f (X z) ∂μ) :=
    ((chordal_lipschitz_continuous f L hLip).measurable.comp hX).sub measurable_const
  have hb := psiTwoNorm_le_of_centered_mgf hmeas
    (chordal_centered_hasSubgaussianMGF μ hn X hX hLaw f L hLip) hm
  have hc : ((16*L^2/(n : ℝ≥0) : ℝ≥0) : ℝ) = 16*(L : ℝ)^2/(n : ℝ) := by simp
  have hs : Real.sqrt ((16*L^2/(n : ℝ≥0) : ℝ≥0) : ℝ) =
      4*(L : ℝ)/Real.sqrt (n : ℝ) := by
    rw [hc, Real.sqrt_div (by positivity)]
    have heq : 16*(L : ℝ)^2 = (4*(L : ℝ))^2 := by ring
    rw [heq, Real.sqrt_sq (by positivity : 0 ≤ 4*(L : ℝ))]
  rw [hs] at hb
  have hconstant : (4096*Real.exp 1)*(4*(L : ℝ)/Real.sqrt (n : ℝ)) =
      (16384*Real.exp 1)*(L : ℝ)/Real.sqrt (n : ℝ) := by ring
  rw [hconstant] at hb
  exact hb

/-- Integrability, genuine sub-Gaussianity and the intrinsic norm bound are
conclusions for arbitrary measurable realizations of the actual Haar law. -/
theorem chordal_realization_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (X : Ω → SpecialOrthogonal n) (hX : Measurable X)
    (hLaw : μ.map X = probabilityHaar n) (f : SpecialOrthogonal n → ℝ) (L : ℝ≥0)
    (hLip : ∀ A B, |f A-f B| ≤ (L : ℝ)*frobeniusDistance n A B) :
    Integrable (fun ω => f (X ω)) μ ∧
      IsSubGaussian μ (fun ω => f (X ω)-∫ z, f (X z) ∂μ) ∧
      PsiTwoNorm μ (fun ω => f (X ω)-∫ z, f (X z) ∂μ) ≤
        ENNReal.ofReal ((16384*Real.exp 1)*(L : ℝ)/Real.sqrt (n : ℝ)) := by
  have hb := chordal_centered_psiTwoNorm_le μ hn X hX hLaw f L hLip
  refine ⟨chordal_comp_integrable μ X hX hLaw f L hLip, ?_, hb⟩
  exact isSubGaussian_iff_psiTwoNorm_finite.mpr (hb.trans_lt ENNReal.ofReal_lt_top)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarLawSubgaussian
