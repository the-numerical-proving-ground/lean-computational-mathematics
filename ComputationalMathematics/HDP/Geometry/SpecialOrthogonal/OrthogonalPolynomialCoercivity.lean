import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalDirichletDefiniteness
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialGamma
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatInterpolation
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Qualitative finite-polynomial Dirichlet coercivity in the original sup norm

Actual polynomial product and Gamma bilinear maps, followed by actual Haar
integration, give the literal Dirichlet and L2 energies on their diagonal.
Finite dimensionality makes these actual forms continuous under the SAME
sup norm used by the finite heat flow. The actual Haar-mean kernel inherits
that norm. A compact-unit-sphere argument derives some positive coercivity
constant from proved positivity; the trivial mean-zero space is handled
explicitly. No gap constant or heat convergence/profile is assumed.
This degree-dependent qualitative constant is not a universal concentration rate.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialCoercivity

section CompactQuadratic
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

-- Derived from the actual compact unit sphere of the supplied, unchanged norm.
private theorem finite_positive_quadratic_coercivity (D E : F → ℝ)
    (hD : Continuous D) (hE : Continuous E)
    (hDs : ∀ (c : ℝ) f, D (c • f) = c ^ 2 * D f)
    (hEs : ∀ (c : ℝ) f, E (c • f) = c ^ 2 * E f)
    (hpos : ∀ f, f ≠ 0 → 0 < D f) :
    ∃ a : ℝ, 0 < a ∧ ∀ f, a * E f ≤ D f := by
  have hD0 : D 0 = 0 := by simpa using hDs 0 (0 : F)
  have hE0 : E 0 = 0 := by simpa using hEs 0 (0 : F)
  rcases subsingleton_or_nontrivial F with hF | hF
  · let := hF
    refine ⟨1, zero_lt_one, ?_⟩
    intro f
    have hf : f = 0 := Subsingleton.elim _ _
    simp only [hf, hD0, hE0, mul_zero, le_refl]
  · let := hF
    obtain ⟨v, hv⟩ := exists_ne (0 : F)
    have hne : (sphere (0 : F) 1).Nonempty :=
      ⟨(‖v‖⁻¹ : ℝ) • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩
    obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : F) 1).exists_isMinOn hne hD.continuousOn
    obtain ⟨y, hy, hmax⟩ := (isCompact_sphere (0 : F) 1).exists_isMaxOn hne hE.continuousOn
    have hx0 : x ≠ 0 := by
      intro hz
      have hh := mem_sphere_zero_iff_norm.mp hx
      simp only [hz, norm_zero] at hh
      norm_num at hh
    have hdpos : 0 < D x := hpos x hx0
    let M : ℝ := |E y| + 1
    have hM : 0 < M := by dsimp only [M]; positivity
    have ha : 0 < D x / M := div_pos hdpos hM
    refine ⟨D x / M, ha, ?_⟩
    intro f
    by_cases hf : f = 0
    · simp only [hf, hD0, hE0, mul_zero, le_refl]
    · let w : F := (‖f‖⁻¹ : ℝ) • f
      have hw : w ∈ sphere (0 : F) 1 := mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hf)
      have hew : E w ≤ M := by
        exact (hmax hw).trans ((le_abs_self (E y)).trans (by dsimp only [M]; linarith))
      have hnorm : (D x / M) * E w ≤ D w := by
        calc
          _ ≤ (D x / M) * M := mul_le_mul_of_nonneg_left hew ha.le
          _ = D x := div_mul_cancel₀ _ hM.ne'
          _ ≤ D w := hmin hw
      change (D x / M) * E ((‖f‖⁻¹ : ℝ) • f) ≤ D ((‖f‖⁻¹ : ℝ) • f) at hnorm
      rw [hEs, hDs] at hnorm
      have hq : 0 < (‖f‖⁻¹ : ℝ) ^ 2 := sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hf))
      have hcomm : (D x / M) * ((‖f‖⁻¹ : ℝ) ^ 2 * E f) =
          (‖f‖⁻¹ : ℝ) ^ 2 * ((D x / M) * E f) := by ring
      rw [hcomm] at hnorm
      exact le_of_mul_le_mul_left hnorm hq

private def realBilinearCLM (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) : F →L[ℝ] F →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (F →L[ℝ] ℝ)).toLinearMap.comp B)

private theorem realBilinear_continuous_diag (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) :
    Continuous (fun f => B f f) :=
  (realBilinearCLM B).continuous.clm_apply continuous_id

omit [FiniteDimensional ℝ F] in
private theorem realBilinear_smul_diag (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (c : ℝ) (f : F) :
    B (c • f) (c • f) = c ^ 2 * B f f := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pow_two]
  ring
end CompactQuadratic

open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFiniteSmoothHeat
  OrthogonalFiniteHeatProperties OrthogonalPolynomialFunctions OrthogonalPolynomialGamma
  OrthogonalPolynomialHeatInterpolation SpecialOrthogonalDirichletDefiniteness
/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen charted-space structure on the special orthogonal group, modelled on
skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The special orthogonal group carries the Borel σ-algebra of the Frobenius topology. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
-- The four original finite-function norm witnesses, with no replacement on E or its kernel.
/-- The supremum norm on a subspace `E` of smooth real functions on the special orthogonal group. -/
local instance finiteSpaceNorm {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedAddCommGroup E :=
  finiteSmoothNormedGroup E
/-- The real normed space structure on `E` induced by its inclusion into continuous functions. -/
local instance finiteSpaceNormed {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedSpace ℝ E :=
  NormedSpace.induced ℝ E C(SpecialOrthogonal n, ℝ) (continuousInclusion E)
local instance finiteSpaceComplete {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] :
    CompleteSpace E := FiniteDimensional.completeSpace ℝ E
/-- The rational normed algebra structure on continuous linear endomorphisms of `E`, by
restriction of scalars from `ℝ`. -/
local instance finiteEndRat {n : ℕ} (E : Submodule ℝ (Smooth n)) :
    NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

/-- Actual polynomial multiplication into the identical doubled-degree image. -/
def polynomialProductBilinear (n d : ℕ) :
    polynomialSpace n d →ₗ[ℝ] polynomialSpace n d →ₗ[ℝ] polynomialSpace n (d+d) :=
  LinearMap.mk₂ ℝ
    (fun f g => ⟨f.val * g.val, polynomialSpace_mul_mem f.val g.val f.property g.property⟩)
    (by intro f g h; apply Subtype.ext; exact add_mul f.val g.val h.val)
    (by intro c f g; apply Subtype.ext; exact smul_mul_assoc c f.val g.val)
    (by intro f g h; apply Subtype.ext; exact mul_add f.val g.val h.val)
    (by
      intro c f g
      apply Subtype.ext
      apply ContMDiffMap.ext
      intro A
      change f.val A * (c * g.val A) = c * (f.val A * g.val A)
      ring)

/-- Actual polarized Gamma followed by actual Haar integration. -/
def polynomialDirichletBilinear (n d : ℕ) :
    polynomialSpace n d →ₗ[ℝ] polynomialSpace n d →ₗ[ℝ] ℝ :=
  (polynomialGammaBilinear n d).compr₂ (haarMeanLinear (polynomialSpace n (d+d)))

/-- Actual polynomial product followed by actual Haar integration. -/
def polynomialL2Bilinear (n d : ℕ) :
    polynomialSpace n d →ₗ[ℝ] polynomialSpace n d →ₗ[ℝ] ℝ :=
  (polynomialProductBilinear n d).compr₂ (haarMeanLinear (polynomialSpace n (d+d)))

theorem polynomialDirichletBilinear_diag {n d : ℕ} (f : polynomialSpace n d) :
    polynomialDirichletBilinear n d f f = dirichletEnergy f.val := by
  change (∫ A, crossGamma n f.val f.val A ∂probabilityHaar n) = _
  rw [crossGamma_self]
  rfl

theorem polynomialL2Bilinear_diag {n d : ℕ} (f : polynomialSpace n d) :
    polynomialL2Bilinear n d f f = l2Energy f.val := by
  change (∫ A, f.val A * f.val A ∂probabilityHaar n) = ∫ A, (f.val A) ^ 2 ∂probabilityHaar n
  simp only [pow_two]

/-- Continuity is derived from the actual finite-dimensional bilinear form
under the original pulled-back sup norm. -/
theorem dirichletEnergy_continuous (n d : ℕ) :
    Continuous (fun f : polynomialSpace n d => dirichletEnergy f.val) := by
  have h := realBilinear_continuous_diag (polynomialDirichletBilinear n d)
  have heq : (fun f : polynomialSpace n d => polynomialDirichletBilinear n d f f) =
      (fun f : polynomialSpace n d => dirichletEnergy f.val) :=
    funext polynomialDirichletBilinear_diag
  rw [heq] at h
  exact h

theorem l2Energy_continuous (n d : ℕ) :
    Continuous (fun f : polynomialSpace n d => l2Energy f.val) := by
  have h := realBilinear_continuous_diag (polynomialL2Bilinear n d)
  have heq : (fun f : polynomialSpace n d => polynomialL2Bilinear n d f f) =
      (fun f : polynomialSpace n d => l2Energy f.val) := funext polynomialL2Bilinear_diag
  rw [heq] at h
  exact h

theorem dirichletEnergy_smul {n d : ℕ} (c : ℝ) (f : polynomialSpace n d) :
    dirichletEnergy (c • f).val = c ^ 2 * dirichletEnergy f.val := by
  rw [← polynomialDirichletBilinear_diag (c • f), ← polynomialDirichletBilinear_diag f]
  exact realBilinear_smul_diag (polynomialDirichletBilinear n d) c f

theorem l2Energy_smul {n d : ℕ} (c : ℝ) (f : polynomialSpace n d) :
    l2Energy (c • f).val = c ^ 2 * l2Energy f.val := by
  rw [← polynomialL2Bilinear_diag (c • f), ← polynomialL2Bilinear_diag f]
  exact realBilinear_smul_diag (polynomialL2Bilinear n d) c f

/-- Some strictly positive, degree-dependent coercivity constant exists on
the ACTUAL Haar-mean-zero space. Its inherited sup norm was never replaced.
The trivial-space branch is explicit in the compact-sphere proof. -/
theorem exists_positive_dirichlet_coercivity (n d : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ f : polynomialMeanZero n d,
      a * l2Energy f.val.val ≤ dirichletEnergy f.val.val := by
  apply finite_positive_quadratic_coercivity
    (fun f : polynomialMeanZero n d => dirichletEnergy f.val.val)
    (fun f : polynomialMeanZero n d => l2Energy f.val.val)
  · exact (dirichletEnergy_continuous n d).comp continuous_subtype_val
  · exact (l2Energy_continuous n d).comp continuous_subtype_val
  · intro c f
    exact dirichletEnergy_smul c f.val
  · intro c f
    exact l2Energy_smul c f.val
  · exact fun f hf => dirichletEnergy_pos_meanZero f hf

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialCoercivity
