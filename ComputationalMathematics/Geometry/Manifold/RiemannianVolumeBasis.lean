import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeGluing
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Compensation of actual metric density and basis-normalized Haar measure

For two model bases on the same finite index
type, the actual metric density scales by the absolute basis determinant,
while the basis-normalized Haar measures scale oppositely. Thus the actual
chart-weighted measures, their actual finite-cover gluing, the selected measure,
and its literal normalization are independent of this basis choice. Reindexing
then gives the same conclusions for bases with arbitrary finite index types.
The two factors are derived from pinned bilinear-matrix and Haar uniqueness
theorems, not supplied as geometric profiles. All finite dimensions including
zero are allowed; no tangent norm is installed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal NNReal
namespace NumStability.Geometry.Manifold.RiemannianVolumeBasis

open MetricChartDensity ChartGramTransition ChartDensityChangeOfVariables RiemannianVolumeGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  {ι : Type*} [Fintype ι] [DecidableEq ι]

private def inverseChartBilinear (a p : M) : LinearMap.BilinForm ℝ E :=
  LinearMap.BilinForm.comp
    ((ContinuousLinearMap.coeLM ℝ).comp (g.inner p : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap)
    (inverseChartDerivative (E := E) a p).toLinearMap
    (inverseChartDerivative (E := E) a p).toLinearMap

omit [FiniteDimensional ℝ E] in
private theorem metricChartGram_toMatrix (e : Module.Basis ι ℝ E) (a p : M) :
    metricChartGram g e a p = LinearMap.BilinForm.toMatrix e (inverseChartBilinear g a p) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Actual Gram basis change from the existing general bilinear matrix API. -/
theorem metricChartGram_basis_change (e e' : Module.Basis ι ℝ E) (a p : M) :
    metricChartGram g e' a p =
      (e.toMatrix e').transpose * metricChartGram g e a p * e.toMatrix e' := by
  rw [metricChartGram_toMatrix g e' a p, metricChartGram_toMatrix g e a p]
  exact (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e e' (inverseChartBilinear g a p)).symm

omit [FiniteDimensional ℝ E] in
/-- The actual local metric density scales by the actual basis determinant. -/
theorem metricChartDensity_basis_change (e e' : Module.Basis ι ℝ E) (a p : M) :
    metricChartDensity g e' a p = |e.det e'| * metricChartDensity g e a p := by
  change Real.sqrt (metricChartGram g e' a p).det =
    |e.det e'| * Real.sqrt (metricChartGram g e a p).det
  rw [metricChartGram_basis_change g e e' a p,
    Analysis.InnerProductSpace.GramDensity.sqrt_det_congruence, ← e.det_apply]

section Measures
variable [MeasurableSpace E] [BorelSpace E]

omit [IsManifold (𝓘(ℝ, E)) ∞ M] in
/-- Actual basis-normalized Haar compensation, derived from the measure of
the actual basis parallelepiped and Haar uniqueness. -/
theorem basis_addHaar_scale (e e' : Module.Basis ι ℝ E) :
    e.addHaar = ENNReal.ofReal |e.det e'| • e'.addHaar := by
  let r : ℝ≥0 := ⟨|e.det e'|, abs_nonneg _⟩
  have habs : |e.det e'| * |e'.det e| = 1 := by
    rw [← abs_mul, e.det_mul_det e' e, e.det_self, abs_one]
  have hscaled : e.addHaar = r • e'.addHaar := by
    apply (e.addHaar_eq_iff (r • e'.addHaar)).2
    rw [smul_apply, Module.Basis.coe_parallelepiped,
      MeasureTheory.Measure.addHaar_parallelepiped]
    change (r : ℝ≥0∞) * ENNReal.ofReal |e'.det e| = 1
    rw [← (ENNReal.ofReal_coe_nnreal (p := r))]
    change ENNReal.ofReal |e.det e'| * ENNReal.ofReal |e'.det e| = 1
    rw [← ENNReal.ofReal_mul (abs_nonneg _), habs, ENNReal.ofReal_one]
  rw [ENNReal.smul_def] at hscaled
  have hr : (r : ℝ≥0∞) = ENNReal.ofReal |e.det e'| := by
    rw [← (ENNReal.ofReal_coe_nnreal (p := r))]
    rfl
  simpa only [hr] using hscaled

variable [MeasurableSpace M] [BorelSpace M]

omit [BorelSpace M] in
/-- The actual two scaling factors cancel inside the literal local measure. -/
theorem localChartMeasure_basis_independent (e e' : Module.Basis ι ℝ E) (a : M) :
    localChartMeasure g e a = localChartMeasure g e' a := by
  unfold localChartMeasure
  congr 1
  rw [basis_addHaar_scale e e', Measure.restrict_smul, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  change ENNReal.ofReal |e.det e'| * ENNReal.ofReal (coordinateDensity g e a y) =
    ENNReal.ofReal (coordinateDensity g e' a y)
  dsimp only [coordinateDensity]
  rw [metricChartDensity_basis_change g e e' a ((chartAt E a).symm y),
    ENNReal.ofReal_mul (abs_nonneg _)]

omit [BorelSpace M] in
/-- Actual finite chart gluing is independent of the finite model basis. -/
theorem chartVolume_basis_independent (e e' : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) : chartVolume g e C = chartVolume g e' C := by
  unfold chartVolume
  congr 1
  funext i
  exact localChartMeasure_basis_independent g e e' (C.center i)

omit [BorelSpace M] in
/-- In particular the actual selected-cover construction has this independence. -/
theorem selectedChartVolume_basis_independent [CompactSpace M]
    (e e' : Module.Basis ι ℝ E) : selectedChartVolume g e = selectedChartVolume g e' :=
  chartVolume_basis_independent g e e' _

omit [BorelSpace M] in
/-- Literal mass normalization preserves the actual basis independence. -/
theorem normalizedChartVolume_basis_independent [CompactSpace M]
    (e e' : Module.Basis ι ℝ E) : normalizedChartVolume g e = normalizedChartVolume g e' := by
  unfold normalizedChartVolume
  rw [selectedChartVolume_basis_independent g e e']

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The actual metric density is invariant under model-basis reindexing. -/
theorem metricChartDensity_reindex (e : Module.Basis ι ℝ E) (σ : ι ≃ κ) (a p : M) :
    metricChartDensity g (e.reindex σ) a p = metricChartDensity g e a p := by
  have hG : metricChartGram g (e.reindex σ) a p =
      Matrix.reindex σ σ (metricChartGram g e a p) := by
    ext i j
    simp only [metricChartGram, Matrix.of_apply, Module.Basis.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  unfold metricChartDensity
  rw [hG, Matrix.det_reindex_self]

omit [FiniteDimensional ℝ E] [BorelSpace M] in
/-- Basis-Haar reindexing and actual metric-density reindexing cancel
literally in the actual local measure definition. -/
theorem localChartMeasure_reindex (e : Module.Basis ι ℝ E) (σ : ι ≃ κ) (a : M) :
    localChartMeasure g (e.reindex σ) a = localChartMeasure g e a := by
  unfold localChartMeasure
  rw [Module.Basis.addHaar_reindex]
  congr 1
  congr 1
  funext y
  simp only [coordinateDensity, metricChartDensity_reindex]

omit [BorelSpace M] in
/-- Actual local-measure independence for arbitrary finite model-basis
index types, not only a preselected common index type. -/
theorem localChartMeasure_basis_independent_general (e : Module.Basis ι ℝ E)
    (e' : Module.Basis κ ℝ E) (a : M) : localChartMeasure g e a = localChartMeasure g e' a := by
  let σ : ι ≃ κ := e.indexEquiv e'
  exact (localChartMeasure_reindex g e σ a).symm.trans
    (localChartMeasure_basis_independent g (e.reindex σ) e' a)

omit [BorelSpace M] in
/-- Actual finite-cover measure independence for arbitrary finite bases. -/
theorem chartVolume_basis_independent_general (e : Module.Basis ι ℝ E)
    (e' : Module.Basis κ ℝ E) (C : FiniteChartCover (E := E) (M := M)) :
    chartVolume g e C = chartVolume g e' C := by
  unfold chartVolume
  congr 1
  funext i
  exact localChartMeasure_basis_independent_general g e e' (C.center i)

omit [BorelSpace M] in
/-- Selected actual measure independence for arbitrary finite bases. -/
theorem selectedChartVolume_basis_independent_general [CompactSpace M]
    (e : Module.Basis ι ℝ E) (e' : Module.Basis κ ℝ E) :
    selectedChartVolume g e = selectedChartVolume g e' :=
  chartVolume_basis_independent_general g e e' _

omit [BorelSpace M] in
/-- Literal normalization is independent of every finite model-basis choice. -/
theorem normalizedChartVolume_basis_independent_general [CompactSpace M]
    (e : Module.Basis ι ℝ E) (e' : Module.Basis κ ℝ E) :
    normalizedChartVolume g e = normalizedChartVolume g e' := by
  unfold normalizedChartVolume
  rw [selectedChartVolume_basis_independent_general g e e']

end Measures
end NumStability.Geometry.Manifold.RiemannianVolumeBasis
