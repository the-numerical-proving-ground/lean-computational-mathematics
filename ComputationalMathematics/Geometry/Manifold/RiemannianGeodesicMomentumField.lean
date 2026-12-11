import ComputationalMathematics.Geometry.Manifold.RiemannianSegmentC1Coordinates

/-!
# Actual smooth coupled position--momentum field

The velocity is literally one half of the actual inverse
Gram applied to momentum, and the force is the actual position differential
of the original kinetic energy. Their coupled field is derived from the
actual supplied smooth Riemannian metric, its actual charts and its actual
finite basis. Inverse entries are proved smooth by scalar determinant and
adjugate polynomials, never by introducing a matrix norm. Force uses actual
scalar-entry Frechet derivatives. Original Pi/model/tangent norms and all
finite dimensions including zero are retained. Identifying the actual
metric segment as a solution is a separate subsequent theorem, not a field
or callback supplied to this construction.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianGeodesicMomentumField

open BasisChartCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- Actual velocity from the literal metric momentum, in the original Pi. -/
def momentumVelocity (e : Module.Basis ι ℝ E) (a : M)
    (z p : ι → ℝ) : ι → ℝ := fun i =>
  (1 / 2 : ℝ) * ∑ j, (basisCoordinateMetric g e a z)⁻¹ i j * p j

/-- Actual kinetic force, without an assumed force or Christoffel profile. -/
def kineticForce (e : Module.Basis ι ℝ E) (a : M)
    (z v : ι → ℝ) : ι → ℝ := fun i =>
  ∑ j, ∑ k, v j * (fderiv ℝ (fun z => basisCoordinateMetric g e a z j k) z
    (Pi.single i (1 : ℝ) : ι → ℝ)) * v k

/-- The actual coupled field Q'=half G(Q)^-1 p, p'=kineticForce(Q,Q'). -/
def momentumField (e : Module.Basis ι ℝ E) (a : M)
    (w : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (momentumVelocity g e a w.1 w.2,
    kineticForce g e a w.1 (momentumVelocity g e a w.1 w.2))

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
private theorem metricEntry_contDiffOn (e : Module.Basis ι ℝ E) (a : M) (i j : ι) :
    ContDiffOn ℝ ∞ (fun z => basisCoordinateMetric g e a z i j) (basisChartTarget e a) := by
  have hm := MetricChartDensity.metricChartGram_entry_contMDiffOn g e a i j
  have hi : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (chartAt E a).symm (chartAt E a).target := contMDiffOn_chart_symm (I := 𝓘(ℝ, E))
  have heSmooth : ContDiff ℝ ∞ (e.equivFunL.symm : (ι → ℝ) → E) := e.equivFunL.symm.contDiff
  have he : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := heSmooth.contMDiff.contMDiffOn
  exact (hm.comp (hi.comp he (fun z hz => hz))
    (fun z hz => (chartAt E a).map_target hz)).contDiffOn

private theorem determinant_contDiffOn_of_entries
    (A : (ι → ℝ) → Matrix ι ι ℝ) (S : Set (ι → ℝ))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) S) :
    ContDiffOn ℝ ∞ (fun z => (A z).det) S := by
  simp_rw [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  apply contDiffOn_prod
  intro i _
  exact hA (σ i) i

/-- Genuine scalar inverse-entry smoothness on the actual chart target;
there is no whole-matrix norm or differentiability requirement. -/
theorem inverseGram_entry_contDiffOn (e : Module.Basis ι ℝ E) (a : M) (i j : ι) :
    ContDiffOn ℝ ∞ (fun z => (basisCoordinateMetric g e a z)⁻¹ i j)
      (basisChartTarget e a) := by
  let G := basisCoordinateMetric g e a
  let S := basisChartTarget e a
  have hdet := determinant_contDiffOn_of_entries G S (metricEntry_contDiffOn g e a)
  have hinv := hdet.inv (fun z hz => (basisCoordinateMetric_posDef g e a z hz).det_pos.ne')
  have hadj : ContDiffOn ℝ ∞ (fun z => (G z).adjugate i j) S := by
    have hrow := determinant_contDiffOn_of_entries
      (fun z => (G z).updateRow j (Pi.single i (1 : ℝ) : ι → ℝ)) S (by
        intro k l
        by_cases hk : k = j
        · simpa only [Matrix.updateRow_apply, hk, ite_true] using
            (contDiffOn_const (c := ((Pi.single i (1 : ℝ) : ι → ℝ) l)) :
              ContDiffOn ℝ ∞ (fun _ : ι → ℝ => ((Pi.single i (1 : ℝ) : ι → ℝ) l)) S)
        · simpa only [Matrix.updateRow_apply, hk, ite_false] using metricEntry_contDiffOn g e a k l)
    simpa only [Matrix.adjugate_apply] using hrow
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using!
    hinv.mul hadj

private theorem momentumVelocity_contDiffOn (e : Module.Basis ι ℝ E) (a : M) :
    ContDiffOn ℝ ∞ (fun w : (ι → ℝ) × (ι → ℝ) => momentumVelocity g e a w.1 w.2)
      (basisChartTarget e a ×ˢ (univ : Set (ι → ℝ))) := by
  apply contDiffOn_pi.mpr
  intro i
  change ContDiffOn ℝ ∞ (fun w : (ι → ℝ) × (ι → ℝ) =>
    (1 / 2 : ℝ) * ∑ j, (basisCoordinateMetric g e a w.1)⁻¹ i j * w.2 j)
    (basisChartTarget e a ×ˢ (univ : Set (ι → ℝ)))
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro j _
  exact ((inverseGram_entry_contDiffOn g e a i j).comp
    (contDiffOn_fst (s := basisChartTarget e a ×ˢ (univ : Set (ι → ℝ)))) (fun _ hw => hw.1)).mul
    (contDiffOn_pi.mp contDiffOn_snd j)

private theorem kineticForce_contDiffOn (e : Module.Basis ι ℝ E) (a : M) :
    ContDiffOn ℝ ∞ (fun w : (ι → ℝ) × (ι → ℝ) => kineticForce g e a w.1 w.2)
      (basisChartTarget e a ×ˢ (univ : Set (ι → ℝ))) := by
  apply contDiffOn_pi.mpr
  intro i
  change ContDiffOn ℝ ∞ (fun w : (ι → ℝ) × (ι → ℝ) =>
    ∑ j, ∑ k, w.2 j * (fderiv ℝ (fun z => basisCoordinateMetric g e a z j k) w.1
      (Pi.single i (1 : ℝ) : ι → ℝ)) * w.2 k)
    (basisChartTarget e a ×ˢ (univ : Set (ι → ℝ)))
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro k _
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (fun z => basisCoordinateMetric g e a z j k))
      (basisChartTarget e a) :=
    (metricEntry_contDiffOn g e a j k).fderiv_of_isOpen
      (basisChartTarget_isOpen e a) (by simp)
  have hc : ContDiffOn ℝ ∞
      (fun w : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (fun z => basisCoordinateMetric g e a z j k) w.1)
      (basisChartTarget e a ×ˢ (univ : Set (ι → ℝ))) :=
    hd.comp contDiffOn_fst (fun _ hw => hw.1)
  have hcoef : ContDiffOn ℝ ∞
      (fun w : (ι → ℝ) × (ι → ℝ) =>
        fderiv ℝ (fun z => basisCoordinateMetric g e a z j k) w.1
          (Pi.single i (1 : ℝ) : ι → ℝ))
      (basisChartTarget e a ×ˢ (univ : Set (ι → ℝ))) :=
    hc.clm_apply (contDiffOn_const (c := (Pi.single i (1 : ℝ) : ι → ℝ)))
  exact ((contDiffOn_pi.mp contDiffOn_snd j).mul hcoef).mul
    (contDiffOn_pi.mp contDiffOn_snd k)

/-- Actual metric-derived coupled field is smooth in the original finite
position--momentum coordinates, including the empty coordinate space. -/
theorem momentumField_contDiffOn (e : Module.Basis ι ℝ E) (a : M) :
    ContDiffOn ℝ ∞ (momentumField g e a)
      (basisChartTarget e a ×ˢ (univ : Set (ι → ℝ))) := by
  have hv := momentumVelocity_contDiffOn g e a
  have hp := contDiffOn_fst.prodMk hv
  have hforce := (kineticForce_contDiffOn g e a).comp hp (fun w hw => ⟨hw.1, mem_univ _⟩)
  exact hv.prodMk hforce

end NumStability.Geometry.Manifold.RiemannianGeodesicMomentumField
