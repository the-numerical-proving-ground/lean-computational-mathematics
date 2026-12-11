import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteSmoothHeat

/-!
# Actual finite exponential heat semigroup identities

On an actual finite-dimensional smooth-function space invariant under the
original frame sum of squares, the existing restricted-generator exponential
is real linear and satisfies the actual time-addition law. The proofs use the
same auxiliary finite function norms as the original flow and the power-series
exponential addition theorem. These finite-space identities hold for all real
times and in every natural dimension, including zero.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatSemigroup
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFrameScalarCalculus
  OrthogonalFiniteSmoothHeat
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

/-- Real additivity of the actual finite exponential. -/
theorem exponentialFlow_map_add {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (t : ℝ) (f g : E) :
    exponentialFlow E hstable t (f+g) = exponentialFlow E hstable t f + exponentialFlow E hstable t g := by
  unfold exponentialFlow
  exact map_add _ f g

/-- Real homogeneity of the actual finite exponential. -/
theorem exponentialFlow_map_smul {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (t c : ℝ) (f : E) :
    exponentialFlow E hstable t (c • f) = c • exponentialFlow E hstable t f := by
  unfold exponentialFlow
  exact map_smul _ c f

/-- The actual exponential addition law yields the finite semigroup identity. -/
theorem exponentialFlow_add {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (s t : ℝ) (f : E) :
    exponentialFlow E hstable (s+t) f = exponentialFlow E hstable s (exponentialFlow E hstable t f) := by
  let A : E →L[ℝ] E := LinearMap.toContinuousLinearMap (restrictedGenerator E hstable)
  change NormedSpace.exp ((s+t) • A) f = NormedSpace.exp (s • A) (NormedSpace.exp (t • A) f)
  have hc : Commute (s • A) (t • A) := by
    change s • A * (t • A) = t • A * (s • A)
    ext x : 1
    simp only [mul_apply_eq_comp, smul_apply, map_smul]
    exact smul_comm t s (A (A x))
  rw [show (s + t) • A = s • A + t • A from add_smul s t A, NormedSpace.exp_add_of_commute hc]
  rfl

/-- The same actual semigroup identity at every actual group point. -/
theorem exponentialFlow_add_apply {n : ℕ} (E : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E]
    (hstable : ∀ f ∈ E, specialFrameSumSquares f ∈ E) (s t : ℝ) (f : E) (B : SpecialOrthogonal n) :
    (exponentialFlow E hstable (s+t) f).val B =
      (exponentialFlow E hstable s (exponentialFlow E hstable t f)).val B :=
  congrArg (fun u : E => u.val B) (exponentialFlow_add E hstable s t f)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatSemigroup
