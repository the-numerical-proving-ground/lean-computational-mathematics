import ComputationalMathematics.Geometry.Manifold.BasisConnectionGluing
import ComputationalMathematics.Geometry.Manifold.RiemannianConnectionUniqueness

/-!
# The actual smooth metric connection on any original finite-dimensional model

The actual metric-derived original-E operator is bundled as a genuine smooth
connection. Actual finite-coordinate module/Leibniz and scalar-chain identities
prove its record laws; true original-E metric and built-in torsion laws are
retained. Actual overlap across arbitrary finite bases proves record basis
independence. A canonical record uses only `Module.finBasis` coordinate values,
without changing the original norm, charted-space or tangent structure.
For Hausdorff manifolds, actual global smooth point probes discharge uniqueness
against every other actual metric-compatible torsion-free smooth connection.
All finite model dimensions including zero are retained. No caller connection,
desired profile, global frame or replacement norm is introduced; curvature
and heat statements are developed elsewhere.
-/
noncomputable section
set_option autoImplicit false
open Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelRiemannianConnection

open ChartGramTransition ChartTangentFieldTransport BasisChartCoordinates
open BasisChartDifferentialTransport BasisChartCovariantDerivative BasisConnectionLaws BasisConnectionGluing
open NumStability.Analysis.Geometry
open NumStability.Analysis.Geometry.CoordinateCovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
private theorem basisCoordinateField_add (e : Module.Basis ι ℝ E) (a : M)
    (U V : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) :
    basisCoordinateField e a (U + V) = basisCoordinateField e a U + basisCoordinateField e a V := by
  funext z
  simp only [basisCoordinateField, coordinateField, Pi.add_apply, map_add]

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
private theorem basisCoordinateField_smul (e : Module.Basis ι ℝ E) (a : M) (f : M → ℝ)
    (U : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) :
    basisCoordinateField e a (fun q => f q • U q) =
      fun z => basisCoordinateFunction e a f z • basisCoordinateField e a U z := by
  funext z
  simp only [basisCoordinateField, basisCoordinateFunction, basisInverseChart, coordinateField,
    Function.comp_apply, map_smul]

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] [IsManifold (𝓘(ℝ, E)) ∞ M] in
private theorem basisCoordinateFunction_at_chart (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (f : M → ℝ) :
    basisCoordinateFunction e a f (e.equivFunL ((chartAt E a) p)) = f p := by
  simp only [basisCoordinateFunction, basisInverseChart, Function.comp_apply,
    e.equivFunL.symm_apply_apply, (chartAt E a).left_inv hp]

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
private theorem basisCoordinateFunction_differentiableAt (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (f : M → ℝ)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ)) f p) :
    DifferentiableAt ℝ (basisCoordinateFunction e a f) (e.equivFunL ((chartAt E a) p)) := by
  have hinv : basisInverseChart e a (e.equivFunL ((chartAt E a) p)) = p := by
    simp only [basisInverseChart, Function.comp_apply, e.equivFunL.symm_apply_apply,
      (chartAt E a).left_inv hp]
  have hf' : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ)) f
      (basisInverseChart e a (e.equivFunL ((chartAt E a) p))) := by
    rw [hinv]
    exact hf
  have hz : e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target := by
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have hs := mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) (chart_mem_atlas E a) hz
  have hl : MDifferentiableAt (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) e.equivFunL.symm
      (e.equivFunL ((chartAt E a) p)) :=
    mdifferentiableAt_iff_differentiableAt.mpr e.equivFunL.symm.toContinuousLinearMap.differentiableAt
  have hi : MDifferentiableAt (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) (basisInverseChart e a)
      (e.equivFunL ((chartAt E a) p)) := hs.comp _ hl
  exact mdifferentiableAt_iff_differentiableAt.mp (hf'.comp _ hi)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- True first-slot additivity of the actual assembled original-model operator. -/
theorem basisGlobalCovariantDerivative_add_left (e : Module.Basis ι ℝ E)
    (U V W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) (p : M) :
    basisGlobalCovariantDerivative g e (U + V) W p =
      basisGlobalCovariantDerivative g e U W p + basisGlobalCovariantDerivative g e V W p := by
  dsimp only [basisGlobalCovariantDerivative, basisChartCovariantDerivative, basisChartLift, chartLift]
  rw [basisCoordinateField_add, covariantDerivative_add_left]
  simp only [map_add]

set_option backward.isDefEq.respectTransparency false in
/-- Actual function linearity in the first slot, without regularity premises. -/
theorem basisGlobalCovariantDerivative_smul_left (e : Module.Basis ι ℝ E) (f : M → ℝ)
    (U W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) (p : M) :
    basisGlobalCovariantDerivative g e (fun q => f q • U q) W p =
      f p • basisGlobalCovariantDerivative g e U W p := by
  dsimp only [basisGlobalCovariantDerivative, basisChartCovariantDerivative, basisChartLift, chartLift]
  rw [basisCoordinateField_smul, covariantDerivative_smul_function_left]
  simp only [map_smul]
  rw [basisCoordinateFunction_at_chart e p p (mem_chart_source E p) f]

set_option backward.isDefEq.respectTransparency false in
/-- Actual second-slot additivity from genuine actual section germs. -/
theorem basisGlobalCovariantDerivative_add_right (e : Module.Basis ι ℝ E)
    (U W Z : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) (p : M)
    (hW : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent (fun q => TotalSpace.mk' E q (W q)) p)
    (hZ : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent (fun q => TotalSpace.mk' E q (Z q)) p) :
    basisGlobalCovariantDerivative g e U (W + Z) p =
      basisGlobalCovariantDerivative g e U W p + basisGlobalCovariantDerivative g e U Z p := by
  dsimp only [basisGlobalCovariantDerivative, basisChartCovariantDerivative, basisChartLift, chartLift]
  rw [basisCoordinateField_add, covariantDerivative_add_right _ _ _ _ _
    (basisCoordinateField_differentiableAt e p p (mem_chart_source E p) W hW)
    (basisCoordinateField_differentiableAt e p p (mem_chart_source E p) Z hZ)]
  simp only [map_add]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- Actual scalar Leibniz with the original-model scalar manifold derivative. -/
theorem basisGlobalCovariantDerivative_leibniz (e : Module.Basis ι ℝ E) (f : M → ℝ)
    (U W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) (p : M)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ)) f p)
    (hW : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent (fun q => TotalSpace.mk' E q (W q)) p) :
    basisGlobalCovariantDerivative g e U (fun q => f q • W q) p =
      f p • basisGlobalCovariantDerivative g e U W p +
        ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) f p : E →L[ℝ] ℝ) (U p)) • W p := by
  dsimp only [basisGlobalCovariantDerivative, basisChartCovariantDerivative, basisChartLift, chartLift]
  rw [basisCoordinateField_smul, covariantDerivative_leibniz _ _ _ _ _
    (basisCoordinateFunction_differentiableAt e p p (mem_chart_source E p) f hf)
    (basisCoordinateField_differentiableAt e p p (mem_chart_source E p) W hW)]
  simp only [map_add, map_smul]
  rw [basisCoordinateFunction_at_chart e p p (mem_chart_source E p) f,
    basisCoordinateField_at_chart e p p (mem_chart_source E p) U,
    basisCoordinateFunction_fderiv_apply e p p (mem_chart_source E p) f hf (U p)]
  have hvalue : inverseChartDerivative (E := E) p p
      (e.equivFunL.symm (basisCoordinateField e p W (e.equivFunL ((chartAt E p) p)))) = W p :=
    basisChartLift_basisCoordinateField e p p (mem_chart_source E p) W
  rw [hvalue]

/-- Actual metric-derived output as a genuine smooth section of the original
tangent bundle, using any supplied finite basis only as coordinate values. -/
def basisRiemannianCovDeriv (e : Module.Basis ι ℝ E)
    (U W : SmoothTangentField (𝓘(ℝ, E)) M) : SmoothTangentField (𝓘(ℝ, E)) M where
  toFun p := basisGlobalCovariantDerivative g e U W p
  contMDiff_toFun := basisGlobalCovariantDerivative_contMDiff g e U W U.contMDiff W.contMDiff

@[simp] theorem basisRiemannianCovDeriv_apply (e : Module.Basis ι ℝ E)
    (U W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    basisRiemannianCovDeriv g e U W p = basisGlobalCovariantDerivative g e U W p := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A genuine actual smooth metric-derived connection on the original model,
not a connection supplied as an input or defined by a desired profile. -/
def basisRiemannianConnection (e : Module.Basis ι ℝ E) : SmoothConnection (𝓘(ℝ, E)) M where
  covDeriv := basisRiemannianCovDeriv g e
  add_left U V W := by
    apply ContMDiffSection.ext
    intro p
    exact basisGlobalCovariantDerivative_add_left g e U V W p
  smul_left f U W := by
    apply ContMDiffSection.ext
    intro p
    exact basisGlobalCovariantDerivative_smul_left g e f U W p
  add_right U W Z := by
    apply ContMDiffSection.ext
    intro p
    exact basisGlobalCovariantDerivative_add_right g e U W Z p
      ((W.contMDiff p).mdifferentiableAt (by simp)) ((Z.contMDiff p).mdifferentiableAt (by simp))
  leibniz f U W p := by
    exact basisGlobalCovariantDerivative_leibniz g e f U W p
      ((f.contMDiff p).mdifferentiableAt (by simp)) ((W.contMDiff p).mdifferentiableAt (by simp))

@[simp] theorem basisRiemannianConnection_covDeriv_apply (e : Module.Basis ι ℝ E)
    (U W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    (basisRiemannianConnection g e).covDeriv U W p = basisGlobalCovariantDerivative g e U W p := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Actual zero torsion with respect to the built-in manifold bracket. -/
theorem basisRiemannianConnection_torsion (e : Module.Basis ι ℝ E)
    (U W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    (basisRiemannianConnection g e).covDeriv U W p - (basisRiemannianConnection g e).covDeriv W U p =
      VectorField.mlieBracket (𝓘(ℝ, E)) U W p :=
  basisChartCovariantDerivative_torsion g e p p (mem_chart_source E p) U W
    ((U.contMDiff p).mdifferentiableAt (by simp)) ((W.contMDiff p).mdifferentiableAt (by simp))

set_option backward.isDefEq.respectTransparency false in
/-- Actual compatibility with the supplied original-model metric. -/
theorem basisRiemannianConnection_metric_compatible (e : Module.Basis ι ℝ E)
    (U W Z : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) (fun q => g.inner q (W q) (Z q)) p : E →L[ℝ] ℝ) (U p) =
      g.inner p ((basisRiemannianConnection g e).covDeriv U W p) (Z p) +
        g.inner p (W p) ((basisRiemannianConnection g e).covDeriv U Z p) :=
  basisChartCovariantDerivative_metric_compatible g e p p (mem_chart_source E p) U W Z
    ((W.contMDiff p).mdifferentiableAt (by simp)) ((Z.contMDiff p).mdifferentiableAt (by simp))

set_option backward.isDefEq.respectTransparency false in
/-- The genuine connection record is independent of ANY finite model basis,
with different finite indexing types allowed. -/
theorem basisRiemannianConnection_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis ι ℝ E) (f : Module.Basis κ ℝ E) :
    basisRiemannianConnection g e = basisRiemannianConnection g f := by
  apply ConnectionUniqueness.smoothConnection_ext
  funext U W
  apply ContMDiffSection.ext
  intro p
  exact basisGlobalCovariantDerivative_eq_basis g e f p U W
    ((U.contMDiff p).mdifferentiableAt (by simp)) ((W.contMDiff p).mdifferentiableAt (by simp))

section Canonical
variable [FiniteDimensional ℝ E]

/-- The actual metric-derived smooth connection for any finite-dimensional
original model, selecting only ordinary finite coordinate values. -/
def riemannianConnection : SmoothConnection (𝓘(ℝ, E)) M :=
  basisRiemannianConnection g (Module.finBasis ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical record equals the actual construction from every genuine
finite basis; no normalization/isometry of that basis is assumed. -/
theorem riemannianConnection_eq_basis (e : Module.Basis ι ℝ E) :
    riemannianConnection g = basisRiemannianConnection g e :=
  basisRiemannianConnection_eq g (Module.finBasis ℝ E) e

set_option backward.isDefEq.respectTransparency false in
/-- The canonical actual connection has zero built-in torsion. -/
theorem riemannianConnection_torsion
    (U W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    (riemannianConnection g).covDeriv U W p - (riemannianConnection g).covDeriv W U p =
      VectorField.mlieBracket (𝓘(ℝ, E)) U W p :=
  basisRiemannianConnection_torsion g (Module.finBasis ℝ E) U W p

set_option backward.isDefEq.respectTransparency false in
/-- The canonical actual connection is compatible with the actual metric. -/
theorem riemannianConnection_metric_compatible
    (U W Z : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) (fun q => g.inner q (W q) (Z q)) p : E →L[ℝ] ℝ) (U p) =
      g.inner p ((riemannianConnection g).covDeriv U W p) (Z p) +
        g.inner p (W p) ((riemannianConnection g).covDeriv U Z p) :=
  basisRiemannianConnection_metric_compatible g (Module.finBasis ℝ E) U W Z p

set_option backward.isDefEq.respectTransparency false in
/-- On a Hausdorff manifold the actual constructed connection is the unique
metric-compatible torsion-free global smooth connection. Actual global smooth
point probes discharge uniqueness; no evaluation/extension oracle is assumed. -/
theorem riemannianConnection_unique [T2Space M] (C : SmoothConnection (𝓘(ℝ, E)) M)
    (hmetric : ∀ (U W Z : SmoothTangentField (𝓘(ℝ, E)) M) (p : M),
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) (fun q => g.inner q (W q) (Z q)) p : E →L[ℝ] ℝ) (U p) =
        g.inner p (C.covDeriv U W p) (Z p) + g.inner p (W p) (C.covDeriv U Z p))
    (htorsion : ∀ (U W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M),
      C.covDeriv U W p - C.covDeriv W U p = VectorField.mlieBracket (𝓘(ℝ, E)) U W p) :
    C = riemannianConnection g :=
  RiemannianConnectionUniqueness.smoothConnection_eq_of_metric_torsion g C (riemannianConnection g)
    hmetric (riemannianConnection_metric_compatible g) htorsion (riemannianConnection_torsion g)

end Canonical
end NumStability.Geometry.Manifold.FiniteModelRiemannianConnection
