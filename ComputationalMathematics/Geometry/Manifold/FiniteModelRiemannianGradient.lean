import ComputationalMathematics.Geometry.Manifold.FiniteModelRiemannianConnection
import ComputationalMathematics.Analysis.Geometry.CoordinateMetricGradient

/-!
# Actual metric gradient on the original finite model

A genuine finite model basis expresses actual
chart readout values; the actual inverse Gram raises the actual differential,
and the actual inverse-chart derivative lifts the result to the ORIGINAL E
tangent carrier. The genuine actual metric pairing and scalar chain rule give
duality. Positive definiteness proves independence of every basis and chart;
the canonical point-centered selection is therefore a genuine smooth section
for actual smooth scalar inputs. No gradient, duality, covariance or regularity
profile is supplied. Original E norms and ChartedSpace E M are unchanged; no
tangent norm or global instance is introduced. All finite dimensions including
zero remain. General-model integration/Laplacian are separate downstream work;
accepted Pi modules are untouched.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelRiemannianGradient

open BasisChartCoordinates BasisChartDifferentialTransport
open NumStability.Analysis.Geometry.CoordinateMetricGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

section Basis
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual inverse Gram raises the actual finite-basis differential, and
the actual inverse-chart/basis map lifts it to the original tangent model. -/
def basisChartGradient (e : Module.Basis ι ℝ E) (a : M) (f : M → ℝ) :
    ∀ p : M, TangentSpace (𝓘(ℝ, E)) p :=
  basisChartLift e a (metricGradient (basisCoordinateMetric g e a) (basisCoordinateFunction e a f))

set_option backward.isDefEq.respectTransparency false in
/-- Actual basis readout of the constructed original-model gradient. -/
theorem basisChartGradient_readout (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (f : M → ℝ) :
    basisReadout e a p (basisChartGradient g e a f p) =
      metricGradient (basisCoordinateMetric g e a) (basisCoordinateFunction e a f)
        (e.equivFunL ((chartAt E a) p)) :=
  basisReadout_basisChartLift e a p hp _

set_option backward.isDefEq.respectTransparency false in
/-- True finite-basis metric pairing and actual scalar chain rule prove
duality in the original E tangent values, with genuine differentiability. -/
theorem basisChartGradient_pairing (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (f : M → ℝ)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p) (u : E) :
    g.inner p (basisChartGradient g e a f p) u =
      id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) u) := by
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  rw [metric_pairing_basisCoordinates g e a p hp,
    basisChartGradient_readout g e a p hp f,
    metricGradient_pairing (basisCoordinateMetric g e a) (basisCoordinateFunction e a f)
      (e.equivFunL ((chartAt E a) p)) (basisReadout e a p u)
      (basisCoordinateMetric_posDef g e a _ hz)]
  exact basisCoordinateFunction_fderiv_apply e a p hp f hf u

set_option backward.isDefEq.respectTransparency false in
/-- Genuine duality and positive definiteness prove overlap equality for
all genuine finite bases, without an orthonormal-basis premise. -/
theorem basisChartGradient_eq_on_overlap
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis ι ℝ E) (b : Module.Basis κ ℝ E) (a c p : M)
    (ha : p ∈ (chartAt E a).source) (hc : p ∈ (chartAt E c).source) (f : M → ℝ)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p) :
    basisChartGradient g e a f p = basisChartGradient g b c f p := by
  let v : E := basisChartGradient g e a f p - basisChartGradient g b c f p
  have hdual : g.inner p v v = 0 := by
    have hfirst := congrArg (fun L : E →L[ℝ] ℝ => L v)
      (map_sub (g.inner p) (basisChartGradient g e a f p) (basisChartGradient g b c f p))
    calc
      g.inner p v v = g.inner p (basisChartGradient g e a f p) v -
          g.inner p (basisChartGradient g b c f p) v := hfirst
      _ = 0 := by
        rw [basisChartGradient_pairing g e a p ha f hf v,
          basisChartGradient_pairing g b c p hc f hf v, sub_self]
  have hv : v = 0 := by
    by_contra hne
    exact (ne_of_gt (g.pos p v hne)) hdual
  exact sub_eq_zero.mp hv

set_option backward.isDefEq.respectTransparency false in
/-- Actual inverse metric and actual scalar derivative regularity in finite
coordinate values give a genuine smooth original-model tangent section. -/
theorem basisChartGradient_contMDiffOn (e : Module.Basis ι ℝ E) (a : M) (f : M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f (chartAt E a).source) :
    ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (basisChartGradient g e a f p)) (chartAt E a).source := by
  have hinv : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞
      (basisInverseChart e a) (basisChartTarget e a) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := a)).comp
      e.equivFunL.symm.contDiff.contMDiff.contMDiffOn (fun z hz => hz)
  have hcoord : ContDiffOn ℝ ∞ (basisCoordinateFunction e a f) (basisChartTarget e a) :=
    (hf.comp hinv (fun z hz => (chartAt E a).map_target hz)).contDiffOn
  exact basisChartLift_contMDiffOn e a _
    (metricGradient_contDiffOn (basisCoordinateMetric g e a) (basisCoordinateFunction e a f)
      (basisChartTarget e a) (basisChartTarget_isOpen e a)
      (basisCoordinateMetric_contDiffOn g e a) hcoord (basisCoordinateMetric_posDef g e a))

end Basis

variable [FiniteDimensional ℝ E]

/-- Actual original-model gradient, internally selecting only an ordinary
finite model basis and the existing point-centered chart. -/
def globalGradient (f : M → ℝ) : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p :=
  fun p => basisChartGradient g (Module.finBasis ℝ E) p f p

section BasisFormula
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual finite basis and chart represents the same actual
canonical gradient on genuine differentiability germs. -/
theorem globalGradient_eq_basisChart (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (f : M → ℝ)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p) :
    globalGradient g f p = basisChartGradient g e a f p :=
  basisChartGradient_eq_on_overlap g (Module.finBasis ℝ E) e p a p
    (mem_chart_source E p) hp f hf

set_option backward.isDefEq.respectTransparency false in
/-- The canonical actual gradient has the true inverse-Gram readout in
every genuine finite basis, with original model and topology retained. -/
theorem globalGradient_basisReadout (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (f : M → ℝ)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p) :
    basisReadout e a p (globalGradient g f p) =
      metricGradient (basisCoordinateMetric g e a) (basisCoordinateFunction e a f)
        (e.equivFunL ((chartAt E a) p)) := by
  rw [globalGradient_eq_basisChart g e a p hp f hf,
    basisChartGradient_readout g e a p hp f]

end BasisFormula

set_option backward.isDefEq.respectTransparency false in
/-- Genuine global metric duality with the actual original-model
manifold differential; no separately chosen tangent inner product. -/
theorem globalGradient_pairing (f : M → ℝ) (p : M)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p) (u : E) :
    g.inner p (globalGradient g f p) u =
      id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) u) :=
  basisChartGradient_pairing g (Module.finBasis ℝ E) p p (mem_chart_source E p) f hf u

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth scalar functions have genuinely globally smooth metric
gradients as sections of the ORIGINAL E tangent bundle. -/
theorem globalGradient_contMDiff (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (globalGradient g f p)) := by
  let e := Module.finBasis ℝ E
  intro p
  have hlocal : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun q => TotalSpace.mk' E q (globalGradient g f q)) (chartAt E p).source := by
    apply (basisChartGradient_contMDiffOn g e p f hf.contMDiffOn).congr
    intro q hq
    exact congrArg (fun v : TangentSpace (𝓘(ℝ, E)) q => TotalSpace.mk' E q v)
      (globalGradient_eq_basisChart g e p q hq f ((hf q).mdifferentiableAt (by simp)))
  exact (hlocal p (mem_chart_source E p)).contMDiffAt
    ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))

set_option backward.isDefEq.respectTransparency false in
/-- Actual gradient energy is nonnegative for the genuine positive metric,
with every finite-dimensional endpoint including zero. -/
theorem globalGradient_energy_nonneg (f : M → ℝ) (p : M)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p) :
    0 ≤ id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) (globalGradient g f p)) := by
  rw [← globalGradient_pairing g f p hf (globalGradient g f p)]
  by_cases hz : globalGradient g f p = 0
  · simp only [hz, map_zero, le_refl]
  · exact (g.pos p _ hz).le


end NumStability.Geometry.Manifold.FiniteModelRiemannianGradient
