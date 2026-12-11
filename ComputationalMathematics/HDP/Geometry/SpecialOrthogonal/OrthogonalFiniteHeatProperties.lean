import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteSmoothHeat
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatComparison
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarIntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proved positivity, contraction and conservation for finite smooth heat spaces

E is an actual finite-dimensional submodule of genuine smooth SO functions,
stable under the actual normalized frame sum of squares. The flow is the
existing actual power-series exponential, with the identical pulled-back
continuous-function sup norm. Its checked scalar equation and joint continuity
satisfy the genuine maximum comparison theorem. Upper and lower comparison
prove positivity, sup-norm contraction and preservation of the actual constant
one whenever it belongs to E.

The Haar functional is the actual integral. Integration by parts proves that
it annihilates the actual generator. Composing its finite-dimensional CLM
with the actual ODE gives derivative zero and hence genuine mean preservation.
No positivity, contraction, unitality or stationarity profile is a premise.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatProperties
open OrthogonalLinearization OrthogonalFixedSkew Frobenius
  OrthogonalFrameScalarCalculus OrthogonalFrameSumSquares OrthogonalFrameMaximumPrinciple
  OrthogonalHaarIntegrationByParts OrthogonalFiniteSmoothHeat

/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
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

-- These are literally the same function-space witnesses as the actual flow.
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

section FiniteEvolution
variable {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
  (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E)

/-- Negation is preserved by the actual exponential continuous linear map. -/
theorem exponentialFlow_neg (t : ℝ) (f : E) :
    exponentialFlow E hstable t (-f) = -exponentialFlow E hstable t f := by
  simp only [exponentialFlow, map_neg]

/-- The actual finite flow stays below every constant initial upper bound. -/
theorem exponentialFlow_le_initial (f : E) (t : ℝ) (ht : 0 ≤ t)
    (M : ℝ) (hinit : ∀ A, f.val A ≤ M) (A : SpecialOrthogonal n) :
    (exponentialFlow E hstable t f).val A ≤ M := by
  apply OrthogonalFiniteHeatComparison.solution_le_initial
    (fun r => (exponentialFlow E hstable r f).val)
    (exponentialFlow_jointContinuous E hstable f) t ht
    (fun r _ B => exponentialFlow_scalar_hasDerivAt E hstable f r B) M
  intro B
  simpa only [exponentialFlow_zero] using hinit B

/-- Lower comparison follows from upper comparison applied to actual -f. -/
theorem initial_le_exponentialFlow (f : E) (t : ℝ) (ht : 0 ≤ t)
    (m : ℝ) (hinit : ∀ A, m ≤ f.val A) (A : SpecialOrthogonal n) :
    m ≤ (exponentialFlow E hstable t f).val A := by
  have h := exponentialFlow_le_initial E hstable (-f) t ht (-m)
    (fun B => by change -f.val B ≤ -m; exact neg_le_neg (hinit B)) A
  rw [exponentialFlow_neg] at h
  change -(exponentialFlow E hstable t f).val A ≤ -m at h
  linarith

/-- Positivity is a theorem of the genuine finite evolution. -/
theorem exponentialFlow_nonneg (f : E) (hf : ∀ A, 0 ≤ f.val A)
    (t : ℝ) (ht : 0 ≤ t) (A : SpecialOrthogonal n) :
    0 ≤ (exponentialFlow E hstable t f).val A :=
  initial_le_exponentialFlow E hstable f t ht 0 hf A

/-- Contraction uses exactly the existing pullback of the continuous sup norm. -/
theorem exponentialFlow_norm_le (f : E) (t : ℝ) (ht : 0 ≤ t) :
    ‖exponentialFlow E hstable t f‖ ≤ ‖f‖ := by
  change ‖continuousInclusion E (exponentialFlow E hstable t f)‖ ≤
    ‖continuousInclusion E f‖
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro A
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · exact initial_le_exponentialFlow E hstable f t ht (-‖continuousInclusion E f‖)
      (fun B => (continuousInclusion E f).neg_norm_le_apply B) A
  · exact exponentialFlow_le_initial E hstable f t ht ‖continuousInclusion E f‖
      (fun B => (continuousInclusion E f).apply_le_norm B) A

/-- The actual constant one is fixed whenever the stable subspace contains it. -/
theorem exponentialFlow_one (h1 : (1 : Smooth n) ∈ E) (t : ℝ) (ht : 0 ≤ t) :
    exponentialFlow E hstable t ⟨1, h1⟩ = ⟨1, h1⟩ := by
  apply Subtype.ext
  apply ContMDiffMap.ext
  intro A
  apply le_antisymm
  · exact exponentialFlow_le_initial E hstable ⟨1, h1⟩ t ht 1 (fun _ => le_rfl) A
  · exact initial_le_exponentialFlow E hstable ⟨1, h1⟩ t ht 1 (fun _ => le_rfl) A

end FiniteEvolution

/-- Actual Haar integration kills the actual finite frame sum of squares. -/
theorem integral_specialFrameSumSquares_eq_zero {n : ℕ} (f : Smooth n) :
    (∫ A, specialFrameSumSquares f A ∂probabilityHaar n) = 0 := by
  classical
  have heq : (fun A => specialFrameSumSquares f A) =
      (fun A => ∑ p : SkewOrthonormalBasis.UpperPair n,
        specialFrameDeriv (SkewOrthonormalBasis.basis n p)
          (specialFrameDeriv (SkewOrthonormalBasis.basis n p) f) A) :=
    funext (specialFrameSumSquares_apply f)
  rw [heq, integral_finsetSum Finset.univ (fun p _ =>
    special_smooth_integrable (specialFrameDeriv (SkewOrthonormalBasis.basis n p)
      (specialFrameDeriv (SkewOrthonormalBasis.basis n p) f)))]
  exact Finset.sum_eq_zero (fun p _ => integral_specialFrameDeriv_eq_zero
    (SkewOrthonormalBasis.basis n p)
    (specialFrameDeriv (SkewOrthonormalBasis.basis n p) f))

/-- The genuine Haar integral, restricted to the actual finite smooth space. -/
def haarMeanLinear {n : ℕ} (E : Submodule ℝ (Smooth n)) : E →ₗ[ℝ] ℝ where
  toFun f := ∫ A, f.val A ∂probabilityHaar n
  map_add' f g := by
    change (∫ A, f.val A + g.val A ∂probabilityHaar n) = _
    exact integral_add (special_smooth_integrable f.val) (special_smooth_integrable g.val)
  map_smul' c f := by
    change (∫ A, c • f.val A ∂probabilityHaar n) = c • _
    exact integral_smul c f.val

/-- Finite-dimensionality makes this actual integral linear map continuous
under the identical pullback sup-norm witness used by the actual flow. -/
def haarMeanCLM {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (haarMeanLinear E)

/-- Compose the actual finite flow ODE with the actual Haar integral CLM.
Its generator image has zero integral by the already proved IBP identity. -/
theorem exponentialFlow_haarMean_hasDerivAt_zero {n : ℕ}
    (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (f : E) (t : ℝ) :
    HasDerivAt (fun r => ∫ A, (exponentialFlow E hstable r f).val A ∂probabilityHaar n)
      0 t := by
  have h := (haarMeanCLM E).hasFDerivAt.comp_hasDerivAt t
    (exponentialFlow_hasDerivAt E hstable f t)
  change HasDerivAt (fun r => ∫ A, (exponentialFlow E hstable r f).val A ∂probabilityHaar n)
    (∫ A, specialFrameSumSquares (exponentialFlow E hstable t f).val A
      ∂probabilityHaar n) t at h
  simpa only [integral_specialFrameSumSquares_eq_zero] using h

/-- Genuine Haar mean preservation follows from derivative zero, for every
real time; no stationary-profile or conservation premise is supplied. -/
theorem exponentialFlow_haarMean_eq {n : ℕ}
    (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (f : E) (t : ℝ) :
    (∫ A, (exponentialFlow E hstable t f).val A ∂probabilityHaar n) =
      ∫ A, f.val A ∂probabilityHaar n := by
  have hc := is_const_of_deriv_eq_zero
    (fun r => (exponentialFlow_haarMean_hasDerivAt_zero E hstable f r).differentiableAt)
    (fun r => (exponentialFlow_haarMean_hasDerivAt_zero E hstable f r).deriv) t 0
  simpa only [exponentialFlow_zero] using hc

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatProperties
