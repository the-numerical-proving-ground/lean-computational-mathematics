import ComputationalMathematics.Geometry.Manifold.Sphere.OrthonormalCoordinates
import ComputationalMathematics.Analysis.Geometry.StereographicCoordinateCurvature
import ComputationalMathematics.Geometry.Manifold.FiniteModelRicciContraction
import ComputationalMathematics.Geometry.Manifold.FiniteModelUnitTangentCompactness

/-!
# Actual Ricci curvature of the round unit sphere

The actual manifold trace is bound to the actual coordinate trace through
the proved connection-curvature conjugacy. The genuine orthonormal basis and
actual chart coefficients discharge every coordinate hypothesis. In positive
intrinsic dimension the actual unit-Ricci value set is a genuine singleton.
No curvature, infimum or concentration profile is a caller premise.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators
namespace NumStability.Geometry.Sphere.RoundRicci
open NumStability.Geometry.Manifold.BasisChartCoordinates
open NumStability.Geometry.Manifold.FiniteModelRicciContraction
open NumStability.Geometry.Manifold.FiniteModelRicciLowerInfimum
open NumStability.Geometry.Manifold.FiniteModelUnitTangentCompactness
open NumStability.Analysis.Geometry.CoordinateRicciContraction
open NumStability.Analysis.Geometry.StereographicConformalMatrix
open NumStability.Analysis.Geometry.StereographicCoordinateCurvature
open NumStability.Geometry.Sphere.RoundMetric OrthonormalCoordinates

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d + 1)]

/-- Actual pointwise Ricci tensor in any genuine orthonormal model basis. -/
theorem ricci_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (a : Metric.sphere (0 : V) 1) (v w : TangentSpace (𝓡 d) a) :
    ricci (roundMetric (V := V) (d := d)) a v w =
      ((Fintype.card ι : ℝ) - 1) * (roundMetric (V := V) (d := d)).inner a v w := by
  let g := roundMetric (V := V) (d := d)
  let A := inverseBasisMap e
  let rV := basisReadout e.toBasis a a v
  let rW := basisReadout e.toBasis a a w
  have hG : basisCoordinateMetric g e.toBasis a = matrixMetric A :=
    OrthonormalCoordinates.basisCoordinateMetric_eq e a
  have hsrc : a ∈ (chartAt (EuclideanSpace ℝ (Fin d)) a).source := mem_chart_source _ a
  have ht := coordinateRicci_origin A (inverseBasisMap_inner e) Set.univ isOpen_univ
    (Set.mem_univ (0 : ι → ℝ)) rV rW
  have hr : ricci g a v w = ((Fintype.card ι : ℝ) - 1) * (rV ⬝ᵥ rW) := by
    refine Eq.trans ?_ ht
    rw [ricci_eq_coordinateRicci g e.toBasis a a hsrc v w,
      coordinateRicci_eq_sum, coordinateRicci_eq_sum]
    simp only [hG, OrthonormalCoordinates.chartAt_self, map_zero]
    rfl
  have hm := metric_pairing_basisCoordinates g e.toBasis a a hsrc v w
  have hm' : g.inner a v w = rV ⬝ᵥ rW := by
    simpa only [hG, OrthonormalCoordinates.chartAt_self, map_zero,
      matrixMetric_zero, Matrix.one_mulVec] using hm
  exact hr.trans (congrArg (fun r : ℝ => ((Fintype.card ι : ℝ) - 1) * r) hm'.symm)

/-- The actual unaveraged Ricci tensor of the actual round unit sphere. -/
theorem ricci_eq_dimension (a : Metric.sphere (0 : V) 1) (v w : TangentSpace (𝓡 d) a) :
    ricci (roundMetric (V := V) (d := d)) a v w =
      ((d : ℝ) - 1) * (roundMetric (V := V) (d := d)).inner a v w := by
  let e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have h := ricci_eq_card e a v w
  simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using h

theorem ricci_of_unit (a : Metric.sphere (0 : V) 1) (v : TangentSpace (𝓡 d) a)
    (hv : (roundMetric (V := V) (d := d)).inner a v v = 1) :
    ricci (roundMetric (V := V) (d := d)) a v v = (d : ℝ) - 1 := by
  rw [ricci_eq_dimension (d := d) a v v, hv, mul_one]

section Infimum
variable [FiniteDimensional ℝ V]

/-- Positive actual ambient dimension provides a genuine unit-sphere point. -/
theorem nonempty_unitSphere (hpos : 0 < Module.finrank ℝ V) :
    Nonempty (Metric.sphere (0 : V) 1) := by
  let e := stdOrthonormalBasis ℝ V
  let i : Fin (Module.finrank ℝ V) := ⟨0, hpos⟩
  refine ⟨⟨e i, ?_⟩⟩
  simp only [Metric.mem_sphere, dist_zero_right]
  exact e.orthonormal.norm_eq_one i

/-- In positive intrinsic dimension the actual unit-Ricci infimum is d-1.
The circle d=1 is retained and its actual value is zero. -/
theorem completedRicciLowerConstant_eq (hd : 0 < d) :
    completedRicciLowerConstant (roundMetric (V := V) (d := d)) = (d : ℝ) - 1 := by
  let : Nonempty (Metric.sphere (0 : V) 1) := nonempty_unitSphere (V := V) (by
    have hdim : Module.finrank ℝ V = d + 1 := Fact.out
    omega)
  let g := roundMetric (V := V) (d := d)
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa only [finrank_euclideanSpace_fin] using hd
  have hne := unitRicciValues_nonempty g hdim
  have hval : ∀ r ∈ unitRicciValues g, r = (d : ℝ) - 1 := by
    intro r hr
    rcases hr with ⟨t, ht, rfl⟩
    change ricci g t.proj t.snd t.snd = (d : ℝ) - 1
    exact ricci_of_unit (d := d) t.proj t.snd ht
  have hc : (d : ℝ) - 1 ∈ unitRicciValues g := by
    obtain ⟨r, hr⟩ := hne
    simpa only [hval r hr] using hr
  have hset : unitRicciValues g = {(d : ℝ) - 1} :=
    Set.Subset.antisymm (fun r hr => Set.mem_singleton_iff.mpr (hval r hr))
      (Set.singleton_subset_iff.mpr hc)
  rw [completedRicciLowerConstant_of_finrank_pos g hdim]
  change sInf (unitRicciValues g) = (d : ℝ) - 1
  rw [hset, csInf_singleton]
end Infimum

end NumStability.Geometry.Sphere.RoundRicci
