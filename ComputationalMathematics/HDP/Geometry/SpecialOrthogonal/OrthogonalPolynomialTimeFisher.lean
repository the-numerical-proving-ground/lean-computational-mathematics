import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPositivePolynomialHeat
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatInterpolation
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSpatialFisherIdentity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Actual time differentiation of polynomial Fisher information

The actual finite flow ODE and polynomial Gamma bilinear map give the
numerator derivative. A compact positive time-by-SO window and continuous
derivative give local integrable domination. Differentiation of the literal
quotient integral yields spatialFisherVariation. Its spatial Gamma2 reduction
is not used in this time-differentiation argument.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialTimeFisher

/-- Only local slice continuity is required: a quotient can be singular outside the window. -/
private theorem integral_hasDerivAt_compact_local
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (F G : ℝ → X → ℝ) (t r : ℝ) (hr : 0 < r)
    (hF : ∀ s ∈ closedBall t r, Continuous (F s)) (hGt : Continuous (G t))
    (hG : ContinuousOn (fun p : ℝ × X => G p.1 p.2) (closedBall t r ×ˢ univ))
    (hD : ∀ A s, s ∈ closedBall t r → HasDerivAt (fun q => F q A) (G s A) s) :
    HasDerivAt (fun s => ∫ A, F s A ∂μ) (∫ A, G t A ∂μ) t := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t r).prod
    (isCompact_univ : IsCompact (univ : Set X))).bddAbove_image hG.norm
  have hbound : ∀ᵐ A ∂μ, ∀ s ∈ closedBall t r, ‖G s A‖ ≤ M :=
    Eventually.of_forall fun A s hs => hM ⟨(s,A), ⟨hs, mem_univ A⟩, rfl⟩
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [closedBall_mem_nhds t hr] with s hs
    exact (hF s hs).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (closedBall_mem_nhds t hr) hmeas
    ((hF t (mem_closedBall_self hr.le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    hGt.aestronglyMeasurable hbound (integrable_const M)
    (Eventually.of_forall fun A s hs => hD A s hs)).2

open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalFiniteSmoothHeat OrthogonalPolynomialHeatCompatibility
  OrthogonalFrameScalarCalculus OrthogonalFrameGammaTwo OrthogonalPolynomialHeatInterpolation
  OrthogonalPositivePolynomialHeat OrthogonalSpatialFisherIdentity
/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The charted-space structure on the special orthogonal group, modelled on skew-symmetric
matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n
-- Literally the same four function-space witnesses as the existing actual finite flow.
/-- The supremum norm on a subspace `E` of smooth functions on the special orthogonal group. -/
local instance finiteSpaceNorm {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedAddCommGroup E :=
  finiteSmoothNormedGroup E
/-- The real normed-space structure on `E` induced by its inclusion into continuous functions. -/
local instance finiteSpaceNormed {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedSpace ℝ E :=
  NormedSpace.induced ℝ E C(SpecialOrthogonal n, ℝ) (continuousInclusion E)
local instance finiteSpaceComplete {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] :
    CompleteSpace E := FiniteDimensional.completeSpace ℝ E
/-- Continuous linear endomorphisms of `E` as a normed algebra over `ℚ`, by restriction of
scalars. -/
local instance finiteEndRat {n : ℕ} (E : Submodule ℝ (Smooth n)) :
    NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)

@[nolint unusedArguments]
private theorem finite_gamma_curve_hasDerivAt {n : ℕ}
    (E H : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    (hE : ∀ g ∈ E, specialFrameSumSquares g ∈ E) (Q : E →L[ℝ] E →L[ℝ] H)
    (f : E) (t : ℝ) :
    let u := exponentialFlow E hE t f
    HasDerivAt (fun s => Q (exponentialFlow E hE s f) (exponentialFlow E hE s f))
      (Q u (restrictedGenerator E hE u) + Q (restrictedGenerator E hE u) u) t := by
  dsimp only
  have hu := exponentialFlow_hasDerivAt E hE f t
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := Q) (fun _ => hu) (fun _ => hu)

private theorem finite_linear_jointContinuous {n : ℕ}
    (E H : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    (hE : ∀ g ∈ E, specialFrameSumSquares g ∈ E) (T : E →L[ℝ] H) (f : E) :
    Continuous (fun p : ℝ × SpecialOrthogonal n => (T (exponentialFlow E hE p.1 f)).val p.2) := by
  let J : H →L[ℝ] C(SpecialOrthogonal n, ℝ) := LinearMap.toContinuousLinearMap (continuousInclusion H)
  have ht : Continuous (fun s => exponentialFlow E hE s f) :=
    continuous_iff_continuousAt.mpr fun s => (exponentialFlow_hasDerivAt E hE f s).continuousAt
  have hc := (J.comp T).continuous.comp ht
  exact continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)

private theorem finite_bilinear_jointContinuous {n : ℕ}
    (E H : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    (hE : ∀ g ∈ E, specialFrameSumSquares g ∈ E) (Q : E →L[ℝ] E →L[ℝ] H)
    (T : E →L[ℝ] E) (f : E) :
    Continuous (fun p : ℝ × SpecialOrthogonal n =>
      (Q (exponentialFlow E hE p.1 f) (T (exponentialFlow E hE p.1 f))).val p.2) := by
  let J : H →L[ℝ] C(SpecialOrthogonal n, ℝ) := LinearMap.toContinuousLinearMap (continuousInclusion H)
  have ht : Continuous (fun s => exponentialFlow E hE s f) :=
    continuous_iff_continuousAt.mpr fun s => (exponentialFlow_hasDerivAt E hE f s).continuousAt
  have hq : Continuous (fun s => Q (exponentialFlow E hE s f) (T (exponentialFlow E hE s f))) :=
    (Q.continuous.comp ht).clm_apply (T.continuous.comp ht)
  have hc := J.continuous.comp hq
  exact continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)

local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

/-- The numerator derivative is proved by the actual finite Gamma bilinear map and actual ODE. -/
theorem polynomialFlow_gamma_hasDerivAt {n d : ℕ} (f : polynomialSpace n d) (t : ℝ)
    (A : SpecialOrthogonal n) :
    HasDerivAt (fun s => specialFrameGamma (polynomialFlow n d s f).val A)
      (2 * crossGamma n (polynomialFlow n d t f).val
        (specialFrameSumSquares (polynomialFlow n d t f).val) A) t := by
  let E := polynomialSpace n d
  let H := polynomialSpace n (d+d)
  let Q := polynomialGammaCLM n d
  have h := finite_gamma_curve_hasDerivAt E H (polynomialStable n d) Q f t
  dsimp only at h
  have he := (evaluation H A).hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun s => crossGamma n (polynomialFlow n d s f).val
      (polynomialFlow n d s f).val A)
    (crossGamma n (polynomialFlow n d t f).val (specialFrameSumSquares (polynomialFlow n d t f).val) A +
      crossGamma n (specialFrameSumSquares (polynomialFlow n d t f).val)
        (polynomialFlow n d t f).val A) t at he
  rw [crossGamma_symm (specialFrameSumSquares (polynomialFlow n d t f).val)
    (polynomialFlow n d t f).val] at he
  simpa only [crossGamma_self, two_mul] using he

/-- The actual pointwise quotient chain rule gives the literal spatial Fisher density. -/
theorem polynomialFlow_fisherDensity_hasDerivAt {n d : ℕ} (f : polynomialSpace n d) (t : ℝ)
    (A : SpecialOrthogonal n) (ht : 0 < (polynomialFlow n d t f).val A) :
    HasDerivAt (fun s => specialFrameGamma (polynomialFlow n d s f).val A /
      (polynomialFlow n d s f).val A)
      (2 * (crossGamma n (polynomialFlow n d t f).val
          (specialFrameSumSquares (polynomialFlow n d t f).val) A / (polynomialFlow n d t f).val A) -
        specialFrameGamma (polynomialFlow n d t f).val A *
          specialFrameSumSquares (polynomialFlow n d t f).val A / ((polynomialFlow n d t f).val A)^2) t := by
  have hu : HasDerivAt (fun s : ℝ => (polynomialFlow n d s f).val A)
      (specialFrameSumSquares (polynomialFlow n d t f).val A) t :=
    exponentialFlow_scalar_hasDerivAt (polynomialSpace n d) (polynomialStable n d) f t A
  have h := (polynomialFlow_gamma_hasDerivAt f t A).div hu ht.ne'
  apply h.congr_deriv
  field_simp [ht.ne']

/-- Actual compact time-by-SO positivity yields a quantitative lower bound, not a supplied profile. -/
theorem polynomialFlow_compact_positive_window {n d : ℕ} (f : polynomialSpace n d) (t : ℝ)
    (ht : ∀ A, 0 < (polynomialFlow n d t f).val A) :
    ∃ r : ℝ, 0 < r ∧ ∃ a : ℝ, 0 < a ∧
      ∀ s ∈ closedBall t r, ∀ A, a ≤ (polynomialFlow n d s f).val A := by
  obtain ⟨r, hr, hpos⟩ := nhds_basis_closedBall.mem_iff.mp (polynomialFlow_eventually_pos f t ht)
  have hU : Continuous (fun p : ℝ × SpecialOrthogonal n => (polynomialFlow n d p.1 f).val p.2) :=
    exponentialFlow_jointContinuous (polynomialSpace n d) (polynomialStable n d) f
  obtain ⟨p, hp, hmin⟩ := ((isCompact_closedBall t r).prod
    (isCompact_univ : IsCompact (univ : Set (SpecialOrthogonal n)))).exists_isMinOn
      ⟨(t,1), ⟨mem_closedBall_self hr.le, mem_univ _⟩⟩ hU.continuousOn
  exact ⟨r, hr, (polynomialFlow n d p.1 f).val p.2, hpos hp.1 p.2,
    fun s hs A => (isMinOn_iff.mp hmin) (s,A) ⟨hs, mem_univ A⟩⟩

/-- The literal actual Fisher integral along the actual finite polynomial flow. -/
def polynomialFisher {n d : ℕ} (f : polynomialSpace n d) (t : ℝ) : ℝ :=
  ∫ A, specialFrameGamma (polynomialFlow n d t f).val A / (polynomialFlow n d t f).val A
    ∂probabilityHaar n

/-- Actual compact local domination justifies the genuine time derivative I'=J. -/
theorem polynomialFlow_fisher_hasDerivAt {n d : ℕ} (f : polynomialSpace n d) (t : ℝ)
    (ht : ∀ A, 0 < (polynomialFlow n d t f).val A) :
    HasDerivAt (polynomialFisher f)
      (spatialFisherVariation (polynomialFlow n d t f).val) t := by
  obtain ⟨r, hr, a, ha, hlow⟩ := polynomialFlow_compact_positive_window f t ht
  let E := polynomialSpace n d
  let H := polynomialSpace n (d+d)
  let Q := polynomialGammaCLM n d
  let T : E →L[ℝ] E := LinearMap.toContinuousLinearMap (restrictedGenerator E (polynomialStable n d))
  let U := fun s A => (polynomialFlow n d s f).val A
  let L := fun s A => specialFrameSumSquares (polynomialFlow n d s f).val A
  let G := fun s A => specialFrameGamma (polynomialFlow n d s f).val A
  let C := fun s A => crossGamma n (polynomialFlow n d s f).val
    (specialFrameSumSquares (polynomialFlow n d s f).val) A
  let F := fun s A => G s A / U s A
  let D := fun s A => 2 * (C s A / U s A) - G s A * L s A / (U s A)^2
  have hU : Continuous (fun p : ℝ × SpecialOrthogonal n => U p.1 p.2) :=
    exponentialFlow_jointContinuous E (polynomialStable n d) f
  have hL : Continuous (fun p : ℝ × SpecialOrthogonal n => L p.1 p.2) :=
    finite_linear_jointContinuous E E (polynomialStable n d) T f
  have hG : Continuous (fun p : ℝ × SpecialOrthogonal n => G p.1 p.2) := by
    have h := finite_bilinear_jointContinuous E H (polynomialStable n d) Q
      (ContinuousLinearMap.id ℝ E) f
    change Continuous (fun p : ℝ × SpecialOrthogonal n =>
      crossGamma n (polynomialFlow n d p.1 f).val (polynomialFlow n d p.1 f).val p.2) at h
    simpa only [crossGamma_self] using h
  have hC : Continuous (fun p : ℝ × SpecialOrthogonal n => C p.1 p.2) :=
    finite_bilinear_jointContinuous E H (polynomialStable n d) Q T f
  have hnonzero : ∀ p ∈ closedBall t r ×ˢ (univ : Set (SpecialOrthogonal n)), U p.1 p.2 ≠ 0 :=
    fun p hp => ne_of_gt (ha.trans_le (hlow p.1 hp.1 p.2))
  have hF (s : ℝ) (hs : s ∈ closedBall t r) : Continuous (F s) :=
    (specialFrameGamma (polynomialFlow n d s f).val).contMDiff.continuous.div
      (polynomialFlow n d s f).val.contMDiff.continuous
      (fun A => ne_of_gt (ha.trans_le (hlow s hs A)))
  have hD : ContinuousOn (fun p : ℝ × SpecialOrthogonal n => D p.1 p.2)
      (closedBall t r ×ˢ univ) :=
    (continuousOn_const.mul (hC.continuousOn.div hU.continuousOn hnonzero)).sub
      ((hG.continuousOn.mul hL.continuousOn).div (hU.continuousOn.pow 2)
        (fun p hp => pow_ne_zero 2 (hnonzero p hp)))
  have hDt : Continuous (D t) := by
    have hUt := (polynomialFlow n d t f).val.contMDiff.continuous
    have hLt := (specialFrameSumSquares (polynomialFlow n d t f).val).contMDiff.continuous
    have hGt := (specialFrameGamma (polynomialFlow n d t f).val).contMDiff.continuous
    have hCt := (crossGamma n (polynomialFlow n d t f).val
      (specialFrameSumSquares (polynomialFlow n d t f).val)).contMDiff.continuous
    exact (continuous_const.mul (hCt.div hUt (fun A => (ht A).ne'))).sub
      ((hGt.mul hLt).div (hUt.pow 2) (fun A => pow_ne_zero 2 (ht A).ne'))
  have hpoint (A : SpecialOrthogonal n) (s : ℝ) (hs : s ∈ closedBall t r) :
      HasDerivAt (fun q => F q A) (D s A) s :=
    polynomialFlow_fisherDensity_hasDerivAt f s A (ha.trans_le (hlow s hs A))
  exact integral_hasDerivAt_compact_local (probabilityHaar n) F D t r hr hF hDt hD hpoint

/-- Positive initial data supplies the genuine positivity premise at every nonnegative time. -/
theorem polynomialFlow_fisher_hasDerivAt_of_positive_initial {n d : ℕ} (f : polynomialSpace n d)
    (hf : ∀ A, 0 < f.val A) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (polynomialFisher f)
      (spatialFisherVariation (polynomialFlow n d t f).val) t :=
  polynomialFlow_fisher_hasDerivAt f t (polynomialFlow_pos f hf t ht)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialTimeFisher
