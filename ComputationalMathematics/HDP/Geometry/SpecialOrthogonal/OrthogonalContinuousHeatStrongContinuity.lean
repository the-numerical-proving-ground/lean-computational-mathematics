import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalContinuousHeatExtension
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Strong continuity of the constructed continuous polynomial-flow extension

Finite exponential joint continuity gives norm continuity of every actual
polynomial-core orbit. The proved uniform contraction bound makes every time
slice one-Lipschitz. Dense-section continuity gives joint continuity in time
and the full continuous-function input, hence strong continuity of the
constructed operators.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold NNReal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalContinuousHeatStrongContinuity
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFrameScalarCalculus
  OrthogonalPolynomialFunctions OrthogonalPolynomialDensity OrthogonalPolynomialHeatCompatibility
  OrthogonalFiniteSmoothHeat OrthogonalPolynomialCoreHeat OrthogonalContinuousHeatExtension
/-- A generic fixed-second section avoids expanding a concrete continuous-function topology. -/
private theorem continuous_fixedSecond {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (F : X × Y → Z) (hF : Continuous F) (y : Y) :
    Continuous (fun x : X => F (x, y)) := by
  have hp : Continuous (fun x : X => (x, y)) := continuous_id.prodMk continuous_const
  exact hF.comp hp

/-- The generic continuity-to-filter implication uses exactly the supplied topologies. -/
private theorem tendsto_at_of_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (F : X → Y) (hF : Continuous F) (x : X) :
    Filter.Tendsto F (𝓝 x) (𝓝 (F x)) := hF.continuousAt.tendsto

/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The smooth atlas of the special orthogonal group, with charts valued in `Skew n`. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

/-- Actual finite joint continuity implies continuity into the canonical sup-norm space. -/
theorem polynomialFlow_continuous (n d : ℕ) (f : polynomialSpace n d) :
    Continuous (fun t : ℝ => continuousInclusion (polynomialSpace n d)
      (polynomialFlow n d t f)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact exponentialFlow_jointContinuous (polynomialSpace n d) (polynomialStable n d) f

/-- Every chosen actual polynomial representative has a norm-continuous actual core orbit. -/
theorem rawFlow_continuous {n : ℕ} (f : Core n) :
    Continuous (fun t : ℝ≥0 => rawFlow t f) := by
  change Continuous (fun t : ℝ≥0 => continuousInclusion
    (polynomialSpace n (representative f).1)
    (polynomialFlow n (representative f).1 (t : ℝ) (representative f).2))
  exact (polynomialFlow_continuous n (representative f).1 (representative f).2).comp
    continuous_subtype_val

/-- The already proved operator-norm contraction gives the uniform Lipschitz constant. -/
theorem continuousAction_lipschitz (n : ℕ) (t : ℝ≥0) :
    LipschitzWith 1 (continuousAction n t) := by
  apply ContinuousLinearMap.lipschitzWith_of_opNorm_le
  simpa only [NNReal.coe_one] using norm_continuousAction_le_one n t

/-- Actual dense-core continuity and the uniform contraction prove joint continuity. -/
theorem continuousAction_jointContinuous (n : ℕ) :
    Continuous (fun p : ℝ≥0 × C(SpecialOrthogonal n, ℝ) => continuousAction n p.1 p.2) := by
  apply continuous_prod_of_dense_continuous_lipschitzWith'
    (fun p : ℝ≥0 × C(SpecialOrthogonal n, ℝ) => continuousAction n p.1 p.2)
    1 (core_dense n)
  · intro t
    exact continuousAction_lipschitz n t
  · intro f hf
    exact (rawFlow_continuous (⟨f, hf⟩ : Core n)).congr fun t =>
      (continuousAction_apply_core n t (⟨f, hf⟩ : Core n)).symm

/-- Every actual continuous initial function has a norm-continuous time orbit. -/
theorem continuousAction_stronglyContinuous (n : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    Continuous (fun t : ℝ≥0 => continuousAction n t f) :=
  continuous_fixedSecond
    (fun p : ℝ≥0 × C(SpecialOrthogonal n, ℝ) => continuousAction n p.1 p.2)
    (continuousAction_jointContinuous n) f

/-- Strong continuity at every nonnegative time for the actual constructed maps. -/
theorem continuousAction_tendsto (n : ℕ) (f : C(SpecialOrthogonal n, ℝ)) (t : ℝ≥0) :
    Filter.Tendsto (fun s : ℝ≥0 => continuousAction n s f) (𝓝 t)
      (𝓝 (continuousAction n t f)) :=
  tendsto_at_of_continuous (fun s : ℝ≥0 => continuousAction n s f)
    (continuousAction_stronglyContinuous n f) t

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalContinuousHeatStrongContinuity
