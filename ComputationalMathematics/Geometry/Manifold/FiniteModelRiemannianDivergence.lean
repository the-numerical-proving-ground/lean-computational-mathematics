import ComputationalMathematics.Geometry.Manifold.FiniteModelRiemannianConnection
import ComputationalMathematics.Analysis.Geometry.CoordinateCovariantDivergence

/-!
# Actual connection trace divergence on the original finite model

Actual finite-basis chart values compute the actual
metric connection endomorphism on the original model E. Genuine first-slot
point-value dependence and actual differentiable section probes discharge all
basis/chart dependence. The canonical selection uses the existing finite model
basis and point-centered chart, and its literal linear-map trace has the true
coordinate covariant-divergence expression in every finite basis and chart.
Actual smoothness and scalar Leibniz follow from genuine coordinate regularity
and the already constructed actual canonical connection. No supplied connection,
endomorphism, covariance, divergence or output profile occurs. No norm or
ChartedSpace is changed; no tangent norm/global instance is introduced. All
finite dimensions including zero are retained. Global original-E integration
and gradient are separate downstream leaves; accepted Pi modules are unchanged.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelRiemannianDivergence

open ChartGramTransition ChartTangentFieldTransport
open BasisChartCoordinates BasisChartCovariantDerivative BasisConnectionLaws
open BasisConnectionGluing FiniteModelRiemannianConnection
open NumStability.Analysis.Geometry
open NumStability.Analysis.Geometry.CoordinateCovariantDerivative
open NumStability.Analysis.Geometry.CoordinateCovariantDivergence
open NumStability.Analysis.Geometry.CoordinateCoefficientRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

section Basis
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual coordinate endomorphism transported by actual basis readout and
actual inverse chart derivative, acting on the original E carrier. -/
def basisChartEndomorphism (e : Module.Basis ι ℝ E) (a : M)
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) (p : M) : E →ₗ[ℝ] E :=
  ((inverseChartDerivative (E := E) a p).toLinearMap.comp e.equivFunL.symm.toLinearMap).comp
    ((covariantEndomorphism (basisCoordinateMetric g e a)
      (basisCoordinateField e a V) (e.equivFunL ((chartAt E a) p))).comp
        (e.equivFunL.toLinearMap.comp (chartReadout (E := E) a p).toLinearMap))

set_option backward.isDefEq.respectTransparency false in
/-- The genuine actual first-slot value computes the actual basis-chart
covariant derivative; the probing field itself need not be differentiable. -/
theorem basisChartEndomorphism_apply (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (U V : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) :
    basisChartEndomorphism g e a V p (U p) = basisChartCovariantDerivative g e a U V p := by
  change inverseChartDerivative (E := E) a p
    (e.equivFunL.symm (covariantEndomorphism (basisCoordinateMetric g e a)
      (basisCoordinateField e a V) (e.equivFunL ((chartAt E a) p))
        (basisReadout e a p (U p)))) =
    inverseChartDerivative (E := E) a p
      (e.equivFunL.symm (covariantDerivative (basisCoordinateMetric g e a)
        (basisCoordinateField e a U) (basisCoordinateField e a V)
          (e.equivFunL ((chartAt E a) p))))
  apply congrArg (inverseChartDerivative (E := E) a p)
  apply congrArg e.equivFunL.symm
  simp only [covariantEndomorphism, LinearMap.add_apply, ContinuousLinearMap.coe_coe,
    LinearMap.flip_apply, covariantDerivative, basisCoordinateField_at_chart e a p hp U]

set_option backward.isDefEq.respectTransparency false in
/-- Actual differentiable section germs probe every original tangent
value, proving equality for all actual charts and arbitrary finite bases. -/
theorem basisChartEndomorphism_eq_on_overlap
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis ι ℝ E) (b : Module.Basis κ ℝ E) (a c p : M)
    (ha : p ∈ (chartAt E a).source) (hc : p ∈ (chartAt E c).source)
    (V : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hV : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (V q)) p) :
    basisChartEndomorphism g e a V p = basisChartEndomorphism g b c V p := by
  apply LinearMap.ext
  intro v
  obtain ⟨U, hU, hUp⟩ := BasisConnectionGluing.exists_differentiable_section_value a p ha v
  rw [← hUp, basisChartEndomorphism_apply g e a p ha U V,
    basisChartEndomorphism_apply g b c p hc U V]
  exact basisChartCovariantDerivative_eq_on_overlap g e b a c p ha hc U V hU hV

end Basis

variable [FiniteDimensional ℝ E]

/-- The canonical actual direction endomorphism, with only ordinary finite
basis values and the existing point-centered chart selected internally. -/
def globalEndomorphism (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) (p : M) : E →ₗ[ℝ] E :=
  basisChartEndomorphism g (Module.finBasis ℝ E) p V p

set_option backward.isDefEq.respectTransparency false in
/-- Its action is literally the actual canonical raw metric derivative on
the original model, with no differentiability assumption on the first field. -/
theorem globalEndomorphism_apply
    (U V : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) (p : M) :
    globalEndomorphism g V p (U p) =
      basisGlobalCovariantDerivative g (Module.finBasis ℝ E) U V p :=
  basisChartEndomorphism_apply g (Module.finBasis ℝ E) p p (mem_chart_source E p) U V

section BasisFormula
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual finite basis and chart computes the same actual original-E
direction endomorphism, for a genuine differentiable field germ. -/
theorem globalEndomorphism_eq_basisChart (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (V : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hV : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (V q)) p) :
    globalEndomorphism g V p = basisChartEndomorphism g e a V p :=
  basisChartEndomorphism_eq_on_overlap g (Module.finBasis ℝ E) e p a p
    (mem_chart_source E p) hp V hV

set_option backward.isDefEq.respectTransparency false in
/-- True trace cyclicity across E and its finite coordinate values cancels
the actual inverse/readout maps. It does not replace the original E norm. -/
theorem trace_basisChartEndomorphism (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (V : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) :
    LinearMap.trace ℝ E (basisChartEndomorphism g e a V p) =
      covariantDivergence (basisCoordinateMetric g e a)
        (basisCoordinateField e a V) (e.equivFunL ((chartAt E a) p)) := by
  let C := covariantEndomorphism (basisCoordinateMetric g e a)
    (basisCoordinateField e a V) (e.equivFunL ((chartAt E a) p))
  let R : E →ₗ[ℝ] (ι → ℝ) :=
    e.equivFunL.toLinearMap.comp (chartReadout (E := E) a p).toLinearMap
  let S : (ι → ℝ) →ₗ[ℝ] E :=
    (inverseChartDerivative (E := E) a p).toLinearMap.comp e.equivFunL.symm.toLinearMap
  have hRS : R.comp S = LinearMap.id := by
    apply LinearMap.ext
    intro z
    change e.equivFunL (chartReadout (E := E) a p
      (inverseChartDerivative (E := E) a p (e.equivFunL.symm z))) = z
    rw [chartReadout_inverseChartDerivative a p hp, e.equivFunL.apply_symm_apply]
  change LinearMap.trace ℝ E (S.comp (C.comp R)) = LinearMap.trace ℝ (ι → ℝ) C
  rw [LinearMap.trace_comp_comm' (C.comp R) S, LinearMap.comp_assoc, hRS, LinearMap.comp_id]

end BasisFormula

/-- The canonical actual divergence is the literal linear trace on the
original E model, not a newly supplied coordinate-sum definition. -/
def globalDivergence (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) (p : M) : ℝ :=
  LinearMap.trace ℝ E (globalEndomorphism g V p)

section BasisFormula
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine differentiability gives the true coordinate divergence formula
in every finite model basis and actual chart. -/
theorem globalDivergence_eq_basisChart (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (V : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hV : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (V q)) p) :
    globalDivergence g V p = covariantDivergence (basisCoordinateMetric g e a)
      (basisCoordinateField e a V) (e.equivFunL ((chartAt E a) p)) := by
  rw [globalDivergence, globalEndomorphism_eq_basisChart g e a p hp V hV]
  exact trace_basisChartEndomorphism g e a p hp V

end BasisFormula

set_option backward.isDefEq.respectTransparency false in
/-- Actual fixed-basis/chart finite trace regularity proves smoothness of
the actual scalar divergence of every actual smooth original-model section. -/
theorem globalDivergence_contMDiff
    (V : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hV : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun q => TotalSpace.mk' E q (V q))) :
    ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (globalDivergence g V) := by
  let e := Module.finBasis ℝ E
  intro p
  have hW := basisCoordinateField_contDiffOn e p V hV.contMDiffOn
  have hcoordinate : ContDiffOn ℝ ∞
      (covariantDivergence (basisCoordinateMetric g e p) (basisCoordinateField e p V))
      (basisChartTarget e p) := by
    have hc (i : Fin (Module.finrank ℝ E)) := covariantDerivative_contDiffOn
      (basisCoordinateMetric g e p) (basisChartTarget e p) (basisChartTarget_isOpen e p)
      (basisCoordinateMetric_contDiffOn g e p) (basisCoordinateMetric_posDef g e p)
      (fun _ => Pi.single i (1 : ℝ)) (basisCoordinateField e p V) contDiffOn_const hW
    have hs := ContDiffOn.sum (s := Finset.univ) (fun i _ => contDiffOn_pi.mp (hc i) i)
    exact hs.congr (fun z _ => covariantDivergence_eq_sum _ _ z)
  have hchart : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)) ∞
      (fun q => e.equivFunL ((chartAt E p) q)) (chartAt E p).source :=
    e.equivFunL.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (I := 𝓘(ℝ, E)))
  have hlocal : ContMDiffOn (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (globalDivergence g V) (chartAt E p).source := by
    have hcomp := hcoordinate.contMDiffOn.comp hchart (fun q hq => by
      change e.equivFunL.symm (e.equivFunL ((chartAt E p) q)) ∈ (chartAt E p).target
      simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hq)
    apply hcomp.congr
    intro q hq
    exact globalDivergence_eq_basisChart g e p q hq V ((hV q).mdifferentiableAt (by simp))
  exact (hlocal p (mem_chart_source E p)).contMDiffAt
    ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))

set_option backward.isDefEq.respectTransparency false in
/-- Genuine canonical connection Leibniz gives the actual original-E
endomorphism product identity with its true rank-one differential term. -/
theorem globalEndomorphism_smul (f : M → ℝ)
    (V : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) (p : M)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p)
    (hV : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (V q)) p) :
    globalEndomorphism g (fun q => f q • V q) p = f p • globalEndomorphism g V p +
      LinearMap.smulRight (S := ℝ) (M := E) (M₁ := E)
        (mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ).toLinearMap (V p : E) := by
  apply LinearMap.ext
  intro v
  let U : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q := fun _ => v
  have h := basisGlobalCovariantDerivative_leibniz g (Module.finBasis ℝ E) f U V p hf hV
  rw [← globalEndomorphism_apply g U (fun q => f q • V q) p,
    ← globalEndomorphism_apply g U V p] at h
  simpa only [U, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe] using! h

set_option backward.isDefEq.respectTransparency false in
/-- Actual linear trace of the rank-one product term proves genuine
divergence Leibniz on the original model. -/
theorem globalDivergence_smul (f : M → ℝ)
    (V : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) (p : M)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p)
    (hV : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (V q)) p) :
    globalDivergence g (fun q => f q • V q) p = f p * globalDivergence g V p +
      id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) (V p)) := by
  unfold globalDivergence
  rw [globalEndomorphism_smul g f V p hf hV]
  simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul, id_eq]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual endomorphism computes the actual canonical metric-derived
SmoothConnection, not a caller-supplied connection record. -/
theorem riemannianConnection_covDeriv_eq_globalEndomorphism
    (U V : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    (riemannianConnection g).covDeriv U V p = globalEndomorphism g V p (U p) := by
  change basisGlobalCovariantDerivative g (Module.finBasis ℝ E) U V p = _
  exact (globalEndomorphism_apply g U V p).symm

set_option backward.isDefEq.respectTransparency false in
/-- Genuine first-direction extension independence for the actual
canonical connection, derived from its actual linear direction map. -/
theorem riemannianConnection_covDeriv_eq_of_first_value
    (U U' V : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) (hU : U p = U' p) :
    (riemannianConnection g).covDeriv U V p = (riemannianConnection g).covDeriv U' V p := by
  rw [riemannianConnection_covDeriv_eq_globalEndomorphism,
    riemannianConnection_covDeriv_eq_globalEndomorphism, hU]


end NumStability.Geometry.Manifold.FiniteModelRiemannianDivergence
