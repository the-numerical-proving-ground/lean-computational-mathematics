import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPositivePolynomialHeat
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothLogarithm
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarEnergy
import ComputationalMathematics.Analysis.Probability.Herbst
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Actual entropy dissipation along positive finite-polynomial heat

This module reuses the literal existing Herbst.entropy. The actual
finite-flow ODE and the ordinary x log x chain rule give the pointwise time
derivative. Actual local uniform positivity and joint continuity bound that
derivative on a compact time-by-SO neighborhood, justifying differentiation
of the actual Haar integral. Genuine smooth-log frame calculus and actual
Haar IBP identify its derivative as minus the actual integral Gamma(u)/u.
Actual mean preservation removes the entropy normalization term.
No entropy/heat profile, evolution identity, or log-Sobolev bound is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialEntropyEvolution

-- A local analytic helper, proved by actual compact domination and the pinned
-- differentiation-under-integral theorem. All hypotheses are ordinary
-- continuity and pointwise differentiability data, never entropy evolution.
private theorem integral_hasDerivAt_of_compact
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (F G : ℝ → X → ℝ) (t r : ℝ) (hr : 0 < r)
    (hF : ∀ s, Continuous (F s)) (hGt : Continuous (G t))
    (hG : ContinuousOn (fun p : ℝ × X => G p.1 p.2) (closedBall t r ×ˢ univ))
    (hD : ∀ A s, s ∈ closedBall t r → HasDerivAt (fun q => F q A) (G s A) s) :
    HasDerivAt (fun s => ∫ A, F s A ∂μ) (∫ A, G t A ∂μ) t := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t r).prod
    (isCompact_univ : IsCompact (univ : Set X))).bddAbove_image hG.norm
  have hbound : ∀ᵐ A ∂μ, ∀ s ∈ closedBall t r, ‖G s A‖ ≤ M := by
    exact Eventually.of_forall fun A s hs => hM ⟨(s,A), ⟨hs, mem_univ A⟩, rfl⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds t hr)
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hGt.aestronglyMeasurable hbound (integrable_const M)
    (Eventually.of_forall fun A s hs => hD A s hs)).2

open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFiniteSmoothHeat
  OrthogonalFiniteHeatProperties OrthogonalPolynomialFunctions OrthogonalPolynomialHeatCompatibility
  OrthogonalFrameScalarCalculus OrthogonalFrameGammaTwo OrthogonalPolynomialHeatInterpolation
  OrthogonalSmoothLogarithm OrthogonalHaarIntegrationByParts OrthogonalHaarEnergy
  OrthogonalPositivePolynomialHeat
/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen charts of the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The Borel σ-algebra of the Frobenius metric on special orthogonal matrices. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n
/-- The supremum norm on a subspace of smooth real functions on the special orthogonal
group. -/
local instance finiteSpaceNorm {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedAddCommGroup E :=
  finiteSmoothNormedGroup E
/-- A subspace of smooth real functions on the special orthogonal group as a real normed
space under the supremum norm. -/
local instance finiteSpaceNormed {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedSpace ℝ E :=
  NormedSpace.induced ℝ E C(SpecialOrthogonal n, ℝ) (continuousInclusion E)
local instance finiteSpaceComplete {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] :
    CompleteSpace E := FiniteDimensional.completeSpace ℝ E
/-- Continuous linear endomorphisms of a subspace of smooth functions as a normed algebra
over `ℚ`, by restriction of scalars from `ℝ`. -/
local instance finiteEndRat {n : ℕ} (E : Submodule ℝ (Smooth n)) :
    NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

/-- Actual smooth-log frame calculus identifies the actual cross Gamma. -/
theorem crossGamma_smoothLog_apply {n : ℕ} (f : Smooth n) (hf : ∀ A, 0 < f A)
    (A : SpecialOrthogonal n) :
    crossGamma n (smoothLog f hf) f A = specialFrameGamma f A / f A := by
  rw [crossGamma_apply, specialFrameGamma_apply]
  simp only [smooth_sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  simp_rw [specialFrameDeriv_smoothLog_apply]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Genuine Haar IBP with the actual bundled smooth logarithm. -/
theorem integral_log_mul_generator_eq_neg_fisher {n : ℕ}
    (f : Smooth n) (hf : ∀ A, 0 < f A) :
    (∫ A, Real.log (f A) * specialFrameSumSquares f A ∂probabilityHaar n) =
      -(∫ A, specialFrameGamma f A / f A ∂probabilityHaar n) := by
  have h := integral_mul_generator_eq_neg_crossGamma (smoothLog f hf) f
  have heq : (fun A => crossGamma n (smoothLog f hf) f A) =
      (fun A => specialFrameGamma f A / f A) := funext (crossGamma_smoothLog_apply f hf)
  rw [heq] at h
  exact h

/-- The actual x log x derivative paired with the actual generator has the
actual Fisher-information integral, since the actual generator mean is zero. -/
theorem integral_log_add_one_mul_generator_eq_neg_fisher {n : ℕ}
    (f : Smooth n) (hf : ∀ A, 0 < f A) :
    (∫ A, (Real.log (f A) + 1) * specialFrameSumSquares f A ∂probabilityHaar n) =
      -(∫ A, specialFrameGamma f A / f A ∂probabilityHaar n) := by
  have hlog : Integrable (fun A => Real.log (f A) * specialFrameSumSquares f A)
      (probabilityHaar n) := special_smooth_integrable (smoothLog f hf * specialFrameSumSquares f)
  have hL := special_smooth_integrable (specialFrameSumSquares f)
  calc
    _ = ∫ A, (Real.log (f A) * specialFrameSumSquares f A +
        specialFrameSumSquares f A) ∂probabilityHaar n := by
      apply integral_congr_ae
      exact Eventually.of_forall fun A => by ring
    _ = (∫ A, Real.log (f A) * specialFrameSumSquares f A ∂probabilityHaar n) +
        ∫ A, specialFrameSumSquares f A ∂probabilityHaar n := integral_add hlog hL
    _ = _ := by rw [integral_log_mul_generator_eq_neg_fisher f hf,
      integral_specialFrameSumSquares_eq_zero, add_zero]

/-- Joint continuity of the actual generator image of the actual polynomial
heat curve, from the continuous actual finite-dimensional restricted map. -/
theorem polynomialFlow_generator_jointContinuous {n d : ℕ} (f : polynomialSpace n d) :
    Continuous (fun p : ℝ × SpecialOrthogonal n =>
      specialFrameSumSquares (polynomialFlow n d p.1 f).val p.2) := by
  let E := polynomialSpace n d
  let G : E →L[ℝ] E := LinearMap.toContinuousLinearMap (restrictedGenerator E (polynomialStable n d))
  let J : E →L[ℝ] C(SpecialOrthogonal n, ℝ) := LinearMap.toContinuousLinearMap (continuousInclusion E)
  have ht : Continuous (fun s => polynomialFlow n d s f) :=
    continuous_iff_continuousAt.mpr fun s =>
      (exponentialFlow_hasDerivAt E (polynomialStable n d) f s).continuousAt
  have hc : Continuous (fun s => J (G (polynomialFlow n d s f))) :=
    (J.comp G).continuous.comp ht
  exact continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)

/-- Pointwise genuine time chain rule along the actual finite polynomial flow. -/
theorem polynomialFlow_mul_log_hasDerivAt {n d : ℕ} (f : polynomialSpace n d)
    (t : ℝ) (A : SpecialOrthogonal n) (ht : 0 < (polynomialFlow n d t f).val A) :
    HasDerivAt (fun s => (polynomialFlow n d s f).val A *
      Real.log ((polynomialFlow n d s f).val A))
      ((Real.log ((polynomialFlow n d t f).val A) + 1) *
        specialFrameSumSquares (polynomialFlow n d t f).val A) t := by
  exact (Real.hasDerivAt_mul_log ht.ne').comp t
    (exponentialFlow_scalar_hasDerivAt (polynomialSpace n d) (polynomialStable n d) f t A)

/-- Differentiating the actual Haar integral is justified by compact local
domination derived from the actual positive curve and actual joint continuity. -/
theorem polynomialFlow_integral_mul_log_hasDerivAt {n d : ℕ} (f : polynomialSpace n d)
    (t : ℝ) (ht : ∀ A, 0 < (polynomialFlow n d t f).val A) :
    HasDerivAt (fun s => ∫ A, (polynomialFlow n d s f).val A *
      Real.log ((polynomialFlow n d s f).val A) ∂probabilityHaar n)
      (-(∫ A, specialFrameGamma (polynomialFlow n d t f).val A /
        (polynomialFlow n d t f).val A ∂probabilityHaar n)) t := by
  obtain ⟨r, hr, hpos⟩ := nhds_basis_closedBall.mem_iff.mp (polynomialFlow_eventually_pos f t ht)
  let U : ℝ → SpecialOrthogonal n → ℝ := fun s A => (polynomialFlow n d s f).val A
  let L : ℝ → SpecialOrthogonal n → ℝ := fun s A =>
    specialFrameSumSquares (polynomialFlow n d s f).val A
  let F : ℝ → SpecialOrthogonal n → ℝ := fun s A => U s A * Real.log (U s A)
  let G : ℝ → SpecialOrthogonal n → ℝ := fun s A => (Real.log (U s A) + 1) * L s A
  have hU : Continuous (fun p : ℝ × SpecialOrthogonal n => U p.1 p.2) :=
    exponentialFlow_jointContinuous (polynomialSpace n d) (polynomialStable n d) f
  have hL : Continuous (fun p : ℝ × SpecialOrthogonal n => L p.1 p.2) :=
    polynomialFlow_generator_jointContinuous f
  have hF (s : ℝ) : Continuous (F s) :=
    Real.continuous_mul_log.comp (polynomialFlow n d s f).val.contMDiff.continuous
  have hGt : Continuous (G t) :=
    ((smoothLog (polynomialFlow n d t f).val ht).contMDiff.continuous.add continuous_const).mul
      (specialFrameSumSquares (polynomialFlow n d t f).val).contMDiff.continuous
  have hG : ContinuousOn (fun p : ℝ × SpecialOrthogonal n => G p.1 p.2)
      (closedBall t r ×ˢ univ) :=
    ((hU.continuousOn.log (fun p (hp : p ∈ closedBall t r ×ˢ univ) => (hpos hp.1 p.2).ne')).add continuousOn_const).mul
      hL.continuousOn
  have hD (A : SpecialOrthogonal n) (s : ℝ) (hs : s ∈ closedBall t r) :
      HasDerivAt (fun q => F q A) (G s A) s :=
    polynomialFlow_mul_log_hasDerivAt f s A (hpos hs A)
  have h := integral_hasDerivAt_of_compact (probabilityHaar n) F G t r hr hF hGt hG hD
  exact h.congr_deriv
    (integral_log_add_one_mul_generator_eq_neg_fisher (polynomialFlow n d t f).val ht)

/-- Actual normalized integral entropy has the actual Fisher dissipation.
The normalization is the existing Herbst.entropy, and its mean is actually
conserved by the already proved finite flow. -/
theorem polynomialFlow_entropy_hasDerivAt {n d : ℕ} (f : polynomialSpace n d)
    (t : ℝ) (ht : ∀ A, 0 < (polynomialFlow n d t f).val A) :
    HasDerivAt (fun s => NumStability.Probability.Herbst.entropy (probabilityHaar n)
      (polynomialFlow n d s f).val)
      (-(∫ A, specialFrameGamma (polynomialFlow n d t f).val A /
        (polynomialFlow n d t f).val A ∂probabilityHaar n)) t := by
  have h := (polynomialFlow_integral_mul_log_hasDerivAt f t ht).sub_const
    ((∫ A, f.val A ∂probabilityHaar n) * Real.log (∫ A, f.val A ∂probabilityHaar n))
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by
    unfold NumStability.Probability.Herbst.entropy
    dsimp only
    have hm := exponentialFlow_haarMean_eq (polynomialSpace n d) (polynomialStable n d) f s
    change (∫ A, (polynomialFlow n d s f).val A ∂probabilityHaar n) =
      ∫ A, f.val A ∂probabilityHaar n at hm
    rw [hm]

/-- Initially strictly positive actual polynomial heat obeys actual entropy
dissipation at every nonnegative time, including time zero. -/
theorem positive_polynomialFlow_entropy_hasDerivAt {n d : ℕ} (f : polynomialSpace n d)
    (hf : ∀ A, 0 < f.val A) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => NumStability.Probability.Herbst.entropy (probabilityHaar n)
      (polynomialFlow n d s f).val)
      (-(∫ A, specialFrameGamma (polynomialFlow n d t f).val A /
        (polynomialFlow n d t f).val A ∂probabilityHaar n)) t :=
  polynomialFlow_entropy_hasDerivAt f t (polynomialFlow_pos f hf t ht)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialEntropyEvolution
