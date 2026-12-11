import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameSumSquares
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Finite-dimensional restrictions of the canonical frame operator

The carrier E is an actual submodule of smooth SO scalar functions stable under
the existing frame sum of squares. Its local norm is pulled back from the sup
norm on continuous functions through an explicit injective linear inclusion.
The restricted generator is a continuous linear endomorphism on finite E.

The power-series exponential exp(tA) has the initial value f, satisfies the
actual finite-dimensional evolution equation, and yields the actual scalar
equation after evaluation at each SO point. Its evaluated family is jointly
continuous in time and the group point.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteSmoothHeat
open OrthogonalLinearization OrthogonalFixedSkew Frobenius
  OrthogonalFrameScalarCalculus OrthogonalFrameSumSquares
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- The real-valued smooth functions on the special orthogonal group. -/
abbrev Smooth (n : ℕ) :=
  ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞

/-- The existing actual sum of squares bundled as a real linear endomorphism. -/
def generator (n : ℕ) : Module.End ℝ (Smooth n) :=
  ∑ p : SkewOrthonormalBasis.UpperPair n,
    specialFrameDerivation n (SkewOrthonormalBasis.basis n p) *
      specialFrameDerivation n (SkewOrthonormalBasis.basis n p)

theorem generator_apply {n : ℕ} (f : Smooth n) :
    generator n f = specialFrameSumSquares f := by
  simp only [generator, specialFrameSumSquares, LinearMap.sum_apply,
    mul_apply_eq_comp, specialFrameDerivation_apply]

/-- An actual L-stable smooth-function subspace has an actual restricted generator. -/
def restrictedGenerator {n : ℕ} (E : Submodule ℝ (Smooth n))
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) : Module.End ℝ E where
  toFun f := ⟨specialFrameSumSquares f.val, hstable f.val f.property⟩
  map_add' f g := by
    apply Subtype.ext
    simpa only [generator_apply] using! (generator n).map_add f.val g.val
  map_smul' c f := by
    apply Subtype.ext
    simpa only [generator_apply] using! (generator n).map_smul c f.val

theorem restrictedGenerator_apply {n : ℕ} (E : Submodule ℝ (Smooth n))
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (f : E) (A : SpecialOrthogonal n) :
    (restrictedGenerator E hstable f).val A = specialFrameSumSquares f.val A := rfl

/-- The actual underlying function, bundled continuously; no new SO topology. -/
def continuousInclusion {n : ℕ} (E : Submodule ℝ (Smooth n)) : E →ₗ[ℝ] C(SpecialOrthogonal n, ℝ) where
  toFun f := ⟨f.val, f.val.contMDiff.continuous⟩
  map_add' f g := by ext A; rfl
  map_smul' c f := by ext A; rfl

theorem continuousInclusion_injective {n : ℕ} (E : Submodule ℝ (Smooth n)) :
    Function.Injective (continuousInclusion E) := by
  intro f g h
  apply Subtype.ext
  apply ContMDiffMap.ext
  intro A
  exact congrArg (fun q : C(SpecialOrthogonal n, ℝ) => q A) h

/-- The auxiliary function-space norm is the pullback of the actual sup norm. -/
@[instance_reducible]
def finiteSmoothNormedGroup {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedAddCommGroup E :=
  NormedAddCommGroup.induced E C(SpecialOrthogonal n, ℝ)
    (continuousInclusion E).toAddMonoidHom (continuousInclusion_injective E)

/-- The norm on a subspace `E` of smooth functions induced by the sup norm of the underlying
continuous functions. -/
local instance finiteSpaceNorm {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedAddCommGroup E :=
  finiteSmoothNormedGroup E
/-- The real normed space structure on a subspace `E` of smooth functions induced by the sup norm of
the underlying continuous functions. -/
local instance finiteSpaceNormed {n : ℕ} (E : Submodule ℝ (Smooth n)) : NormedSpace ℝ E :=
  NormedSpace.induced ℝ E C(SpecialOrthogonal n, ℝ) (continuousInclusion E)
local instance finiteSpaceComplete {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] :
    CompleteSpace E := FiniteDimensional.completeSpace ℝ E
/-- The rational normed algebra structure on continuous linear endomorphisms of `E`, by restriction
of scalars from `ℝ`. -/
local instance finiteEndRat {n : ℕ} (E : Submodule ℝ (Smooth n)) :
    NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)

/-- Actual exp(tA) on the actual finite smooth-function subspace. -/
def exponentialFlow {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (t : ℝ) (f : E) : E :=
  NormedSpace.exp (t • (LinearMap.toContinuousLinearMap (restrictedGenerator E hstable))) f

theorem exponentialFlow_zero {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (f : E) :
    exponentialFlow E hstable 0 f = f := by
  simp [exponentialFlow, NormedSpace.exp_zero]

/-- This is the actual finite-dimensional ODE, not a supplied heat-flow law. -/
theorem exponentialFlow_hasDerivAt {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (f : E) (t : ℝ) :
    HasDerivAt (fun r => exponentialFlow E hstable r f)
      (restrictedGenerator E hstable (exponentialFlow E hstable t f)) t := by
  let A : E →L[ℝ] E := (LinearMap.toContinuousLinearMap (restrictedGenerator E hstable))
  have h := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t f)
  change HasDerivAt (fun r => NormedSpace.exp (r • A) f)
    (A (NormedSpace.exp (t • A) f)) t
  simpa only [mul_apply_eq_comp, map_zero, add_zero] using h

/-- Actual point evaluation, automatically continuous on the finite subspace. -/
def evaluation {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (A : SpecialOrthogonal n) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f : E => f.val A
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }

theorem exponentialFlow_scalar_hasDerivAt {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (f : E) (t : ℝ)
    (A : SpecialOrthogonal n) :
    HasDerivAt (fun r => (exponentialFlow E hstable r f).val A)
      (specialFrameSumSquares (exponentialFlow E hstable t f).val A) t :=
  (evaluation E A).hasFDerivAt.comp_hasDerivAt t (exponentialFlow_hasDerivAt E hstable f t)

/-- The actual evaluation family is jointly continuous in time and the group point. -/
theorem exponentialFlow_jointContinuous {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (f : E) :
    Continuous (fun p : ℝ × SpecialOrthogonal n => (exponentialFlow E hstable p.1 f).val p.2) := by
  have ht : Continuous (fun t : ℝ => exponentialFlow E hstable t f) :=
    continuous_iff_continuousAt.mpr fun t => (exponentialFlow_hasDerivAt E hstable f t).continuousAt
  have hc : Continuous (fun t : ℝ => continuousInclusion E (exponentialFlow E hstable t f)) :=
    (LinearMap.toContinuousLinearMap (continuousInclusion E)).continuous.comp ht
  exact continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteSmoothHeat
