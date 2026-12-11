import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialCoercivity
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatCompatibility
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialGradientDecay

/-!
# Actual finite-polynomial heat energy evolution

This module uses the existing bounded-degree polynomial flow, the
literal Haar L2 bilinear form, and the actual integration-by-parts identity.
The actual finite-flow ODE gives the energy derivative. Actual Haar mean
preservation keeps the original mean-zero subspace invariant. The proved
degree-dependent Dirichlet coercivity then gives qualitative exponential L2
energy decay and convergence of that energy to zero. No norm is replaced,
and no convergence, spectral profile, or universal rate is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialEnergyEvolution
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFiniteSmoothHeat
  OrthogonalFiniteHeatProperties OrthogonalPolynomialFunctions
  OrthogonalPolynomialHeatCompatibility OrthogonalPolynomialCoercivity
  SpecialOrthogonalDirichletDefiniteness OrthogonalPolynomialGradientDecay

/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The smooth atlas of the special orthogonal group, with charts valued in `Skew n`. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The Borel σ-algebra of the Frobenius metric on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
/-- The normed group structure on `E` pulled back from the sup norm of continuous functions. -/
local instance finiteSpaceNorm {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedAddCommGroup E :=
  finiteSmoothNormedGroup E
/-- The real normed space structure on `E` induced by its inclusion into continuous functions. -/
local instance finiteSpaceNormed {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedSpace ℝ E :=
  NormedSpace.induced ℝ E C(SpecialOrthogonal n, ℝ) (continuousInclusion E)
local instance finiteSpaceComplete {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] :
    CompleteSpace E := FiniteDimensional.completeSpace ℝ E
/-- The normed `ℚ`-algebra on continuous linear endomorphisms of `E`, by restricting scalars. -/
local instance finiteEndRat {n : ℕ} (E : Submodule ℝ (Smooth n)) :
    NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

private def l2BilinearCLM (n d : ℕ) :
    polynomialSpace n d →L[ℝ] polynomialSpace n d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (polynomialSpace n d →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (polynomialSpace n d →L[ℝ] ℝ)).toLinearMap.comp
      (polynomialL2Bilinear n d))

/-- Symmetry of the actual Haar integral of the pointwise product. -/
theorem polynomialL2Bilinear_symm {n d : ℕ} (f g : polynomialSpace n d) :
    polynomialL2Bilinear n d f g = polynomialL2Bilinear n d g f := by
  change (∫ A, f.val A * g.val A ∂probabilityHaar n) =
    ∫ A, g.val A * f.val A ∂probabilityHaar n
  simp only [mul_comm]

/-- The actual restricted generator paired with its input is minus the
literal actual Dirichlet energy, by the proved Haar IBP identity. -/
theorem polynomialL2Bilinear_generator {n d : ℕ} (f : polynomialSpace n d) :
    polynomialL2Bilinear n d f
      (restrictedGenerator (polynomialSpace n d) (polynomialStable n d) f) =
      -dirichletEnergy f.val := by
  change (∫ A, f.val A *
    OrthogonalFrameScalarCalculus.specialFrameSumSquares f.val A ∂probabilityHaar n) =
    -(∫ A, OrthogonalFrameGammaTwo.specialFrameGamma f.val A ∂probabilityHaar n)
  exact OrthogonalHaarEnergy.integral_mul_generator_eq_neg_gamma f.val

/-- Actual energy differentiation follows from the actual flow ODE and the
continuous actual L2 bilinear form. It holds at every real time. -/
theorem polynomialFlow_l2Energy_hasDerivAt {n d : ℕ} (f : polynomialSpace n d) (t : ℝ) :
    HasDerivAt (fun r => l2Energy (polynomialFlow n d r f).val)
      (-2 * dirichletEnergy (polynomialFlow n d t f).val) t := by
  let u : polynomialSpace n d := polynomialFlow n d t f
  let Lu : polynomialSpace n d :=
    restrictedGenerator (polynomialSpace n d) (polynomialStable n d) u
  have hu : HasDerivAt (fun r => polynomialFlow n d r f) Lu t :=
    exponentialFlow_hasDerivAt (polynomialSpace n d) (polynomialStable n d) f t
  have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := l2BilinearCLM n d)
    (fun _ => hu) (fun _ => hu)
  have hvalue : l2BilinearCLM n d u Lu + l2BilinearCLM n d Lu u =
      -2 * dirichletEnergy u.val := by
    change polynomialL2Bilinear n d u Lu + polynomialL2Bilinear n d Lu u = _
    rw [polynomialL2Bilinear_symm Lu u]
    dsimp only [Lu]
    simp only [polynomialL2Bilinear_generator]
    ring
  apply (h.congr_deriv hvalue).congr_of_eventuallyEq
  exact Eventually.of_forall fun r =>
    (polynomialL2Bilinear_diag (polynomialFlow n d r f)).symm

/-- The existing polynomial flow preserves the actual Haar-mean kernel at
all real times; this is a consequence of proved mean preservation. -/
theorem polynomialFlow_mem_meanZero {n d : ℕ} (f : polynomialMeanZero n d) (t : ℝ) :
    polynomialFlow n d t f.val ∈ polynomialMeanZero n d := by
  change (∫ A, (polynomialFlow n d t f.val).val A ∂probabilityHaar n) = 0
  rw [polynomialFlow, exponentialFlow_haarMean_eq]
  exact f.property

/-- A strictly positive degree-dependent rate is derived from actual
coercivity. This is a qualitative finite-space conclusion, not a supplied
heat profile or a universal concentration constant. -/
theorem exists_positive_polynomialFlow_l2Energy_decay (n d : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (f : polynomialMeanZero n d) (t : ℝ), 0 ≤ t →
      l2Energy (polynomialFlow n d t f.val).val ≤
        Real.exp (-(2*a)*t) * l2Energy f.val.val := by
  obtain ⟨a, ha, hcoercive⟩ := exists_positive_dirichlet_coercivity n d
  refine ⟨a, ha, ?_⟩
  intro f t ht
  let F : ℝ → ℝ := fun s => -l2Energy (polynomialFlow n d s f.val).val
  let F' : ℝ → ℝ := fun s => 2 * dirichletEnergy (polynomialFlow n d s f.val).val
  have hF (s : ℝ) : HasDerivAt F (F' s) s := by
    have h := (polynomialFlow_l2Energy_hasDerivAt f.val s).neg
    simpa only [F, F', neg_mul, neg_neg] using! h
  have hle (s : ℝ) (_hs : s ∈ Icc 0 t) : (-(2*a)) * F s ≤ F' s := by
    let u : polynomialMeanZero n d :=
      ⟨polynomialFlow n d s f.val, polynomialFlow_mem_meanZero f s⟩
    have hc := hcoercive u
    change a * l2Energy (polynomialFlow n d s f.val).val ≤
      dirichletEnergy (polynomialFlow n d s f.val).val at hc
    dsimp only [F, F']
    nlinarith
  have h := integrating_factor_endpoint_bound F F' (-(2*a)) t ht hF hle
  dsimp only [F] at h
  rw [polynomialFlow, exponentialFlow_zero] at h
  have hweighted : Real.exp ((2*a)*t) *
      l2Energy (polynomialFlow n d t f.val).val ≤ l2Energy f.val.val := by
    simpa only [neg_neg, mul_neg, neg_le_neg_iff] using h
  have hm := mul_le_mul_of_nonneg_left hweighted (Real.exp_nonneg (-(2*a)*t))
  have he : Real.exp (-(2*a)*t) * Real.exp ((2*a)*t) = 1 := by
    have hz : -(2*a)*t + (2*a)*t = 0 := by ring
    rw [← Real.exp_add, hz, Real.exp_zero]
  simpa only [← mul_assoc, he, one_mul] using hm

/-- Actual mean-zero finite-polynomial heat has L2 energy tending to zero.
This conclusion uses the derived rate and actual nonnegativity. -/
theorem polynomialFlow_l2Energy_tendsto_zero {n d : ℕ} (f : polynomialMeanZero n d) :
    Tendsto (fun t : ℝ => l2Energy (polynomialFlow n d t f.val).val) atTop (𝓝 0) := by
  obtain ⟨a, ha, hdecay⟩ := exists_positive_polynomialFlow_l2Energy_decay n d
  have htime : Tendsto (fun t : ℝ => (2*a)*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity : 0 < 2*a)
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(2*a)*t)) atTop (𝓝 0) := by
    simpa only [neg_mul] using! Real.tendsto_exp_neg_atTop_nhds_zero.comp htime
  have hbound : Tendsto (fun t : ℝ =>
      Real.exp (-(2*a)*t) * l2Energy f.val.val) atTop (𝓝 0) := by
    simpa only [zero_mul] using hexp.mul_const (l2Energy f.val.val)
  apply squeeze_zero' (Eventually.of_forall fun t => l2Energy_nonneg _) ?_ hbound
  exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => hdecay f t ht

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialEnergyEvolution
