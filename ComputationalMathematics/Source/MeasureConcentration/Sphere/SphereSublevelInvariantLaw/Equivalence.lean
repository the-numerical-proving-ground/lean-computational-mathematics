import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphereSublevelInvariantLaw.Signature
import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphereSublevelNeighborhood.Signature
import ComputationalMathematics.HDP.Metric.Sphere.CoordinateLaw
import Mathlib.Tactic

/-!
# Orthogonally invariant coordinates characterize the uniform law on the sphere

A random point of the sphere of radius `√n` in `ℝⁿ`, `n ≥ 1`, has normalized
coordinates with an orthogonally invariant law iff its law is the normalized area
`sqrtDimensionArea n hn`. Consequently the sublevel neighborhood bound for random
points with invariant coordinates is equivalent to the bound for random points with
the uniform law.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants
namespace NumStability.HDP.Contract.SphereSublevelInvariantLaw


theorem invariant_iff_hasLaw_sqrtDimensionArea {Ω : Type u} [MeasurableSpace Ω]
    (n : ℕ) (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)) (hX : Measurable X) :
    Invariant n μ X ↔ HasLaw X (sqrtDimensionArea n hn) μ := by
  let R : ℝ := Real.sqrt n
  have hR : 0 < R := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  let e := @radiusScale (Euclidean n) _ _ R hR
  let Y : Ω → RadiusSphere (Euclidean n) 1 := fun ω => e.symm (X ω)
  have hY : Measurable Y := e.symm.measurable.comp hX
  let Z : Ω → Fin n → ℝ :=
    fun ω => NumStability.HDP.Metric.Sphere.Coordinates.coordinates n (Y ω).val
  have hZ : Measurable Z :=
    (NumStability.HDP.Metric.Sphere.Coordinates.measurable_coordinates_norm n).comp hY
  have hunit : ∀ ω, NumStability.HDP.Metric.Sphere.Coordinates.Unit n (Z ω) :=
    fun ω => NumStability.HDP.Metric.Sphere.Coordinates.normSphere_coordinates_unit n (Y ω)
  have hcoords (ω : Ω) : Coordinates n (X ω) = Z ω := by
    ext i
    rfl
  have hinv : Invariant n μ X ↔
      NumStability.HDP.Metric.Sphere.Coordinates.Invariant n μ Z := by
    simp only [Invariant, NumStability.HDP.Metric.Sphere.Coordinates.Invariant, hcoords]
    rfl
  have hscale : HasLaw e (sqrtDimensionArea n hn) (unitArea n) :=
    ⟨e.measurable.aemeasurable, rfl⟩
  have hsymm : HasLaw e.symm (unitArea n) (sqrtDimensionArea n hn) := by
    refine ⟨e.symm.measurable.aemeasurable, ?_⟩
    change Measure.map e.symm (Measure.map e (unitArea n)) = unitArea n
    rw [Measure.map_map e.symm.measurable e.measurable]
    simpa only [Function.comp_def, e.symm_apply_apply] using!
      (Measure.map_id (μ := unitArea n))
  constructor
  · intro h
    have hf := NumStability.HDP.Metric.Sphere.Coordinates.norm_lift_hasLaw_of_invariant
      n hn μ Z hZ hunit (hinv.mp h)
    have hylaw : HasLaw Y (unitArea n) μ := by
      simpa only [Z,
        NumStability.HDP.Metric.Sphere.Coordinates.toNormSphere_coordinates] using hf
    have hresult := hscale.comp hylaw
    simpa only [Y, Function.comp_def, e.apply_symm_apply] using hresult
  · intro h
    have hylaw : HasLaw Y (unitArea n) μ := hsymm.comp h
    exact hinv.mpr
      (NumStability.HDP.Metric.Sphere.Coordinates.invariant_coordinates_of_hasLaw
        n μ Y hY hylaw)

theorem statement_equivalence : Statement.{u} ↔
    NumStability.HDP.Contract.SphereSublevelNeighborhood.Statement.{u} := by
  constructor
  · intro h n hn Ω mΩ μ hμ X hX hLaw
    exact h n hn Ω μ X hX ((invariant_iff_hasLaw_sqrtDimensionArea n hn μ X hX).mpr hLaw)
  · intro h n hn Ω mΩ μ hμ X hX hInv
    exact h n hn Ω μ X hX ((invariant_iff_hasLaw_sqrtDimensionArea n hn μ X hX).mp hInv)

end NumStability.HDP.Contract.SphereSublevelInvariantLaw
