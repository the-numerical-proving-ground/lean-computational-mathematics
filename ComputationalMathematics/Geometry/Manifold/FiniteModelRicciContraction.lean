import ComputationalMathematics.Geometry.Manifold.FiniteModelCurvatureTensor
import ComputationalMathematics.Analysis.Geometry.CoordinateRicciContraction

/-!
# Literal Ricci trace of the actual tangent curvature

The actual canonical metric connection curvature is bundled into its genuine tangent
endomorphism u ↦ R(u,v)w, and Ricci is literally its basis-independent trace.
The actual tangent readout conjugacy identifies that endomorphism with Root's
proved coordinate construction; trace conjugacy proves the actual atlas Ricci
formula. Bilinearity comes from actual trilinearity. No curvature/Ricci/profile
or caller connection is supplied. No tangent norm or new global instance is
installed; all finite original model dimensions including zero are retained.
No Ricci symmetry/lower bound, Bochner, heat or Source claim is asserted here.
-/
noncomputable section
set_option autoImplicit false
open Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelRicciContraction

open ChartGramTransition BasisChartCoordinates FiniteModelCurvaturePointValues FiniteModelCurvatureTensor
open NumStability.Analysis.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- The actual tangent endomorphism u ↦ R(u,v)w, using the actual connection
curvature tensor and its proved first-slot linearity. -/
def curvatureEndomorphism (p : M) (v w : TangentSpace (𝓘(ℝ, E)) p) :
    TangentSpace (𝓘(ℝ, E)) p →ₗ[ℝ] TangentSpace (𝓘(ℝ, E)) p where
  toFun u := curvatureTrilinear g p u v w
  map_add' u u' := by simp only [map_add, LinearMap.add_apply]
  map_smul' r u := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

@[simp] theorem curvatureEndomorphism_apply (p : M) (u v w : TangentSpace (𝓘(ℝ, E)) p) :
    curvatureEndomorphism g p v w u = curvatureAt g p u v w := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Literal binding of the actual tangent endomorphism to the actual
canonical metric connection curvature on genuine smooth tangent fields. -/
theorem riemannianCurvature_eq_curvatureEndomorphism
    (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    FiniteModelRiemannianCurvature.riemannianCurvature g U V W p =
      curvatureEndomorphism g p (V p) (W p) (U p) :=
  riemannianCurvature_eq_curvatureAt g U V W p

/-- Unaveraged Ricci is the literal basis-independent trace of the actual
tangent curvature endomorphism. No norm is needed on this actual fiber. -/
def ricci (p : M) (v w : TangentSpace (𝓘(ℝ, E)) p) : ℝ :=
  LinearMap.trace ℝ (TangentSpace (𝓘(ℝ, E)) p) (curvatureEndomorphism g p v w)

section Coordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold (𝓘(ℝ, E)) ∞ M] [DecidableEq ι] in
set_option backward.isDefEq.respectTransparency false in
private theorem basisTarget_mem (e : Module.Basis ι ℝ E) (a p : M) (hp : p ∈ (chartAt E a).source) :
    e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
  change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
  simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp

set_option backward.isDefEq.respectTransparency false in
/-- The actual tangent endomorphism is genuinely conjugate to the actual
coordinate curvature endomorphism, through the actual basis tangent readout. -/
theorem curvatureEndomorphism_conj (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (v w : TangentSpace (𝓘(ℝ, E)) p) :
    (basisTangentEquiv e a p hp).conj (curvatureEndomorphism g p v w) =
      CoordinateRicciContraction.curvatureEndomorphism (basisCoordinateMetric g e a)
        (basisChartTarget e a) (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
        (fun z hz => basisCoordinateMetric_posDef g e a z hz)
        (e.equivFunL ((chartAt E a) p)) (basisTarget_mem e a p hp)
        (basisReadout e a p v) (basisReadout e a p w) := by
  apply LinearMap.ext
  intro x
  change (basisTangentEquiv e a p hp)
      (curvatureEndomorphism g p v w ((basisTangentEquiv e a p hp).symm x)) = _
  rw [curvatureEndomorphism_apply, basisTangentEquiv_apply,
    CoordinateRicciContraction.curvatureEndomorphism_apply, curvatureAt_basisReadout g e a p hp]
  have hx : basisReadout e a p ((basisTangentEquiv e a p hp).symm x) = x :=
    (basisTangentEquiv e a p hp).apply_symm_apply x
  rw [hx]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual basis/chart computes the same literal tangent Ricci trace,
by genuine endomorphism conjugacy and basis-independent trace. -/
theorem ricci_eq_coordinateRicci (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (v w : TangentSpace (𝓘(ℝ, E)) p) :
    ricci g p v w = CoordinateRicciContraction.coordinateRicci (basisCoordinateMetric g e a)
      (basisChartTarget e a) (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
      (fun z hz => basisCoordinateMetric_posDef g e a z hz)
      (e.equivFunL ((chartAt E a) p)) (basisTarget_mem e a p hp)
      (basisReadout e a p v) (basisReadout e a p w) := by
  change LinearMap.trace ℝ (TangentSpace (𝓘(ℝ, E)) p) (curvatureEndomorphism g p v w) = _
  calc
    _ = LinearMap.trace ℝ (ι → ℝ)
        ((basisTangentEquiv e a p hp).conj (curvatureEndomorphism g p v w)) :=
      (LinearMap.trace_conj' (curvatureEndomorphism g p v w) (basisTangentEquiv e a p hp)).symm
    _ = _ := by
      rw [curvatureEndomorphism_conj g e a p hp v w]
      rfl

end Coordinates

set_option backward.isDefEq.respectTransparency false in
/-- True first-slot additivity of the actual Ricci trace. -/
theorem ricci_add_left (p : M) (v v' w : TangentSpace (𝓘(ℝ, E)) p) :
    ricci g p (v + v') w = ricci g p v w + ricci g p v' w := by
  have he : curvatureEndomorphism g p (v + v') w =
      curvatureEndomorphism g p v w + curvatureEndomorphism g p v' w := by
    ext u
    simp only [curvatureEndomorphism, map_add, LinearMap.add_apply]
    rfl
  simp only [ricci, he, map_add]

set_option backward.isDefEq.respectTransparency false in
/-- True first-slot homogeneity of the actual Ricci trace. -/
theorem ricci_smul_left (p : M) (r : ℝ) (v w : TangentSpace (𝓘(ℝ, E)) p) :
    ricci g p (r • v) w = r • ricci g p v w := by
  have he : curvatureEndomorphism g p (r • v) w = r • curvatureEndomorphism g p v w := by
    ext u
    simp only [curvatureEndomorphism, map_smul, LinearMap.smul_apply]
    rfl
  simp only [ricci, he, map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- True second-slot additivity of the actual Ricci trace. -/
theorem ricci_add_right (p : M) (v w w' : TangentSpace (𝓘(ℝ, E)) p) :
    ricci g p v (w + w') = ricci g p v w + ricci g p v w' := by
  have he : curvatureEndomorphism g p v (w + w') =
      curvatureEndomorphism g p v w + curvatureEndomorphism g p v w' := by
    ext u
    simp only [curvatureEndomorphism, map_add, LinearMap.add_apply]
    rfl
  simp only [ricci, he, map_add]

set_option backward.isDefEq.respectTransparency false in
/-- True second-slot homogeneity of the actual Ricci trace. -/
theorem ricci_smul_right (p : M) (r : ℝ) (v w : TangentSpace (𝓘(ℝ, E)) p) :
    ricci g p v (r • w) = r • ricci g p v w := by
  have he : curvatureEndomorphism g p v (r • w) = r • curvatureEndomorphism g p v w := by
    ext u
    simp only [curvatureEndomorphism, map_smul, LinearMap.smul_apply]
    rfl
  simp only [ricci, he, map_smul]

/-- The actual trace contraction bundled as a genuine real bilinear form on
the actual tangent fiber, with all linearity laws proved above. -/
def ricciBilinear (p : M) :
    TangentSpace (𝓘(ℝ, E)) p →ₗ[ℝ] TangentSpace (𝓘(ℝ, E)) p →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (ricci g p) (ricci_add_left g p) (ricci_smul_left g p)
    (ricci_add_right g p) (ricci_smul_right g p)

@[simp] theorem ricciBilinear_apply (p : M) (v w : TangentSpace (𝓘(ℝ, E)) p) :
    ricciBilinear g p v w = ricci g p v w := rfl

/-- The literal diagonal of actual unaveraged Ricci, with no dimension
normalization or positive-curvature profile built into its definition. -/
def ricciQuadratic (p : M) (v : TangentSpace (𝓘(ℝ, E)) p) : ℝ := ricci g p v v

set_option backward.isDefEq.respectTransparency false in
/-- Zero tangent fibers have actual zero Ricci, covering the singleton-model
case without excluding dimension zero or assuming a curvature convention. -/
theorem ricci_eq_zero_of_subsingleton (p : M) [Subsingleton (TangentSpace (𝓘(ℝ, E)) p)]
    (v w : TangentSpace (𝓘(ℝ, E)) p) : ricci g p v w = 0 := by
  have he : curvatureEndomorphism g p v w = 0 := by
    ext u
    exact Subsingleton.elim _ _
  rw [ricci, he, map_zero]

end NumStability.Geometry.Manifold.FiniteModelRicciContraction
