import ComputationalMathematics.Source.MeasureConcentration.GaussianSpace.GaussianLinearFunctionals.Signature
import ComputationalMathematics.Source.RandomVectors.VectorLaws.StandardGaussianLinearMarginal.Contract
import ComputationalMathematics.HDP.Scalar.GaussianTails
import Mathlib.Tactic

/-!
# Linear functionals of a standard Gaussian vector: proof

The coefficient vector of a linear functional comes from the Riesz representation. Its image
law is the centered normal law with variance `‖u‖²`, which gives integrability, mean zero and
the degenerate case `u = 0`. Dividing by `‖u‖` gives a standard normal variable, to which
the standard normal tail bounds apply; rescaling transfers them to `f(X)` at scale `‖u‖`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace NumStability.HDP.Contract.GaussianLinearFunctionals

open NumStability.HDP.Contract NumStability.HDP.Scalar.GaussianTails

/-- The standard normal tail bounds for a tail function `p`: for `t > 0`,
`(1/t - 1/t³) φ(t) ≤ p t ≤ φ(t) / t`, and `p t ≤ φ(t)` for `t ≥ 1`, where
`φ(t) = e^{-t²/2} / √(2π)` is the standard normal density. -/
def standardGaussianUpperTailPackage (p : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t →
    (1 / t - 1 / t ^ 3) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(t ^ 2) / 2) ≤ p t ∧
    p t ≤ (1 / t) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(t ^ 2) / 2)) ∧
  (∀ t : ℝ, 1 ≤ t → p t ≤
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))

/-- The same tail bounds at scale `σ > 0`: for `r > 0`,
`(σ/r - σ³/r³) ψ(r) ≤ p r ≤ (σ/r) ψ(r)`, and `p r ≤ ψ(r)` for `r ≥ σ`, where
`ψ(r) = e^{-r²/(2σ²)} / √(2π)`. -/
def scaledGaussianUpperTailPackage (σ : ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ r : ℝ, 0 < r →
    (σ / r - σ ^ 3 / r ^ 3) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(r ^ 2) / (2 * σ ^ 2)) ≤ p r ∧
    p r ≤ (σ / r) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(r ^ 2) / (2 * σ ^ 2))) ∧
  (∀ r : ℝ, σ ≤ r → p r ≤
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2) / (2 * σ ^ 2)))


lemma tail_real_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {ν : Measure ℝ} (h : HasLaw Y ν μ) (t : ℝ) :
    μ.real {ω | t ≤ Y ω} = ν.real (Set.Ici t) := by
  unfold Measure.real
  rw [← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Ici]
  rfl

lemma standard_package {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (h : HasLaw Y (gaussianReal 0 1) μ) :
    standardGaussianUpperTailPackage (fun t => μ.real {ω | t ≤ Y ω}) := by
  constructor
  · intro t ht
    dsimp only
    rw [tail_real_eq h]
    simpa only [NumStability.HDP.Scalar.LimitTheorems.standardNormalLaw,
      mul_assoc, mul_comm, mul_left_comm] using standardNormalTail_bounds t ht
  · intro t ht
    dsimp only
    rw [tail_real_eq h]
    exact standardNormalTail_le_density t ht

lemma representation {n : ℕ} (f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin n), ∀ x, f x = ∑ i, x i * u i := by
  let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    f.toContinuousLinearMap
  refine ⟨u, ?_⟩
  intro x
  change f.toContinuousLinearMap x = _
  rw [← InnerProductSpace.toDual_symm_apply]
  change inner ℝ u x = _
  rfl

lemma basic_image {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ)
    (hX : NumStability.HDP.Vector.Gaussian.IsStandardNormal μ X)
    (f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin n),
      (∀ x, f x = ∑ i, x i * u i) ∧
      HasLaw (fun ω => f (WithLp.toLp 2 (fun i => X i ω)))
        (gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩) μ ∧
      Integrable (fun ω => f (WithLp.toLp 2 (fun i => X i ω))) μ ∧
      (∫ ω, f (WithLp.toLp 2 (fun i => X i ω)) ∂μ) = 0 ∧
      (‖u‖ = 0 → ∀ᵐ ω ∂μ, f (WithLp.toLp 2 (fun i => X i ω)) = 0) := by
  obtain ⟨u, hu⟩ := representation f
  have hl : HasLaw (fun ω => f (WithLp.toLp 2 (fun i => X i ω)))
      (gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩) μ := by
    convert standard_gaussian_linear_marginal μ X u hX using 1
    ext ω
    exact hu _
  refine ⟨u, hu, hl, hl.hasGaussianLaw.integrable, ?_, ?_⟩
  · rw [hl.integral_eq, integral_id_gaussianReal]
  · intro hnorm
    have hz : u = 0 := norm_eq_zero.mp hnorm
    filter_upwards [] with ω
    rw [hu, hz]
    simp

lemma standardized_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hl : HasLaw Y (gaussianReal 0 ⟨σ ^ 2, sq_nonneg _⟩) μ) :
    HasLaw (fun ω => Y ω / σ) (gaussianReal 0 1) μ := by
  have hv : NNReal.mk (σ⁻¹ ^ 2) (sq_nonneg _) * ⟨σ ^ 2, sq_nonneg _⟩ = 1 := by
    apply NNReal.eq
    change σ⁻¹ ^ 2 * σ ^ 2 = (1 : ℝ)
    field_simp [hσ.ne']
  simpa only [mul_zero, hv, div_eq_mul_inv] using ProbabilityTheory.gaussianReal_mul_const hl σ⁻¹

lemma scaled_package {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hs : standardGaussianUpperTailPackage
      (fun t => μ.real {ω | t ≤ Y ω / σ})) :
    scaledGaussianUpperTailPackage σ (fun r => μ.real {ω | r ≤ Y ω}) := by
  have hevent (r : ℝ) : {ω | r / σ ≤ Y ω / σ} = {ω | r ≤ Y ω} := by
    ext ω
    exact div_le_div_iff_of_pos_right hσ
  have he (r : ℝ) : -((r / σ) ^ 2) / 2 = -(r ^ 2) / (2 * σ ^ 2) := by
    field_simp
  constructor
  · intro r hr
    have h := hs.1 (r / σ) (div_pos hr hσ)
    dsimp only at h ⊢
    rw [hevent, he] at h
    have h1 : 1 / (r / σ) = σ / r := by field_simp
    have h3 : 1 / (r / σ) ^ 3 = σ ^ 3 / r ^ 3 := by field_simp
    simpa only [h1, h3] using h
  · intro r hr
    have ht : 1 ≤ r / σ := (le_div_iff₀ hσ).2 (by simpa using hr)
    have h := hs.2 (r / σ) ht
    dsimp only at h ⊢
    rw [hevent, he] at h
    exact h

theorem gaussianLinearConcentration : gaussianLinearFunctionalsStatement := by
  intro n Ω _ μ _ X hX f
  obtain ⟨u, hu, hl, hi, hm, hz⟩ := basic_image μ X hX f
  refine ⟨u, hu, hl, hi, hm, hz, ?_⟩
  intro hσ
  have hs := standard_package (standardized_law hσ hl)
  exact ⟨hs, scaled_package hσ hs⟩

end NumStability.HDP.Contract.GaussianLinearFunctionals

namespace NumStability.HDP.Contract
/-- Linear functionals of a standard Gaussian vector in every dimension: the normal image law,
the degenerate case of zero variance, and the Gaussian tail bounds. -/
theorem gaussian_linear_functionals : gaussianLinearFunctionalsStatement :=
  GaussianLinearFunctionals.gaussianLinearConcentration
end NumStability.HDP.Contract
