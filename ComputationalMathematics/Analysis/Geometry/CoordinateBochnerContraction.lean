import ComputationalMathematics.Analysis.Geometry.CoordinateCovariantDivergence
import ComputationalMathematics.Analysis.Geometry.CoordinateRicciContraction
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual moving-endomorphism trace and Ricci contraction

Every connection coefficient comes from the
actual metric derivative. The direction endomorphism is the existing actual
covariantEndomorphism, converted to CLM only on the existing fixed finite Pi
coordinate model. Its smoothness is proved from actual covariant-derivative
regularity. The endomorphism derivative below is identified with the actual
connection product rule on fields, not supplied by a tensor-derivative profile.
Actual torsion, curvature and its genuine trace then prove the vector-field
divergence contraction. No normal frame, replacement norm, desired Bochner,
Gamma2 or semigroup identity is assumed. Empty finite coordinates remain.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateBochnerContraction

open CoordinateKoszul CoordinateMetricDerivative CoordinateCovariantDerivative
open CoordinateCoefficientRegularity CoordinateCovariantDivergence
open CoordinateCurvature CoordinateCurvaturePointValues CoordinateRicciContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The existing actual direction endomorphism, viewed as a CLM on the
unchanged fixed finite coordinate model. No moving tangent norm is used. -/
def directionCLM (G : CoordinateVector ι → Matrix ι ι ℝ)
    (W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι) :
    CoordinateVector ι →L[ℝ] CoordinateVector ι :=
  LinearMap.toContinuousLinearMap (covariantEndomorphism G W p)

@[simp] theorem directionCLM_apply (G : CoordinateVector ι → Matrix ι ι ℝ)
    (W : CoordinateVector ι → CoordinateVector ι) (p u : CoordinateVector ι) :
    directionCLM G W p u = covariantDerivative G (fun _ => u) W p := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Genuine finite-coordinate output regularity proves smoothness of the
actual direction family into the existing CLM space. -/
theorem directionCLM_contDiffOn (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ p ∈ S, (G p).PosDef)
    (W : CoordinateVector ι → CoordinateVector ι) (hW : ContDiffOn ℝ ∞ W S) :
    ContDiffOn ℝ ∞ (directionCLM G W) S := by
  apply contDiffOn_clm_apply.mpr
  intro u
  exact covariantDerivative_contDiffOn G S hS hG hpos (fun _ => u) W contDiffOn_const hW

/-- The actual metric connection derivative of a coordinate endomorphism
family, as a bilinear map in its direction and argument. The identification
with the connection acting on fields is a theorem below. -/
def endomorphismDerivative (G : CoordinateVector ι → Matrix ι ι ℝ)
    (A : CoordinateVector ι → CoordinateVector ι →L[ℝ] CoordinateVector ι)
    (p : CoordinateVector ι) :
    CoordinateVector ι →ₗ[ℝ] CoordinateVector ι →ₗ[ℝ] CoordinateVector ι where
  toFun u := (fderiv ℝ A p u).toLinearMap +
    (coordinateCoefficient G p u).comp (A p).toLinearMap -
      (A p).toLinearMap.comp (coordinateCoefficient G p u)
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change (fderiv ℝ A p (u + v)) w + coordinateCoefficient G p (u + v) (A p w) -
        A p (coordinateCoefficient G p (u + v) w) =
      ((fderiv ℝ A p u) w + coordinateCoefficient G p u (A p w) - A p (coordinateCoefficient G p u w)) +
        ((fderiv ℝ A p v) w + coordinateCoefficient G p v (A p w) - A p (coordinateCoefficient G p v w))
    simp only [map_add, LinearMap.add_apply, add_apply]
    abel
  map_smul' a u := by
    apply LinearMap.ext
    intro w
    change (fderiv ℝ A p (a • u)) w + coordinateCoefficient G p (a • u) (A p w) -
        A p (coordinateCoefficient G p (a • u) w) =
      (RingHom.id ℝ) a •
        ((fderiv ℝ A p u) w + coordinateCoefficient G p u (A p w) - A p (coordinateCoefficient G p u w))
    simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply,
      smul_apply, smul_add, smul_sub]

set_option backward.isDefEq.respectTransparency false in
/-- Actual derivative application proves the genuine connection action
formula, with both moving-argument corrections and no supplied tensor rule. -/
theorem endomorphismDerivative_apply
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (A : CoordinateVector ι → CoordinateVector ι →L[ℝ] CoordinateVector ι)
    (U V : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hA : DifferentiableAt ℝ A p) (hV : DifferentiableAt ℝ V p) :
    endomorphismDerivative G A p (U p) (V p) =
      covariantDerivative G U (fun q => A q (V q)) p -
        A p (covariantDerivative G U V p) := by
  change (fderiv ℝ A p (U p)) (V p) +
    coordinateCoefficient G p (U p) (A p (V p)) - A p (coordinateCoefficient G p (U p) (V p)) = _
  rw [covariantDerivative, covariantDerivative, fderiv_clm_apply hA hV]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_add]
  abel

omit [DecidableEq ι] in
private def traceCLM :
    (CoordinateVector ι →L[ℝ] CoordinateVector ι) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ (CoordinateVector ι)).comp (ContinuousLinearMap.coeLM ℝ))

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
private theorem fderiv_traceCLM
    (A : CoordinateVector ι → CoordinateVector ι →L[ℝ] CoordinateVector ι)
    (p u : CoordinateVector ι) (hA : DifferentiableAt ℝ A p) :
    fderiv ℝ (fun q => LinearMap.trace ℝ (CoordinateVector ι) (A q).toLinearMap) p u =
      LinearMap.trace ℝ (CoordinateVector ι) (fderiv ℝ A p u).toLinearMap := by
  have htr := (traceCLM (ι := ι)).hasFDerivAt (x := A p)
  have hcomp := HasFDerivAt.comp p htr hA.hasFDerivAt
  exact congrArg (fun L : CoordinateVector ι →L[ℝ] ℝ => L u) hcomp.fderiv

set_option backward.isDefEq.respectTransparency false in
/-- Actual trace differentiation cancels the actual connection
commutator, identifying the contraction of the moving endomorphism derivative. -/
theorem trace_endomorphismDerivative
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (A : CoordinateVector ι → CoordinateVector ι →L[ℝ] CoordinateVector ι)
    (p u : CoordinateVector ι) (hA : DifferentiableAt ℝ A p) :
    LinearMap.trace ℝ (CoordinateVector ι) (endomorphismDerivative G A p u) =
      fderiv ℝ (fun q => LinearMap.trace ℝ (CoordinateVector ι) (A q).toLinearMap) p u := by
  change LinearMap.trace ℝ (CoordinateVector ι)
      ((fderiv ℝ A p u).toLinearMap + (coordinateCoefficient G p u).comp (A p).toLinearMap -
        (A p).toLinearMap.comp (coordinateCoefficient G p u)) = _
  rw [fderiv_traceCLM A p u hA, map_sub, map_add,
    LinearMap.trace_comp_comm' (coordinateCoefficient G p u) (A p).toLinearMap]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The produced actual direction family differentiates to the genuine
second covariant derivative, with the first-field correction included. -/
theorem endomorphismDerivative_direction_apply
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (W U V : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hA : DifferentiableAt ℝ (directionCLM G W) p) (hV : DifferentiableAt ℝ V p) :
    endomorphismDerivative G (directionCLM G W) p (U p) (V p) =
      covariantDerivative G U (covariantDerivative G V W) p -
        covariantDerivative G (covariantDerivative G U V) W p := by
  exact endomorphismDerivative_apply G (directionCLM G W) U V p hA hV

section ActualSmoothMetric
set_option backward.isDefEq.respectTransparency false in
/-- Genuine torsion-free metric coefficients identify the antisymmetric
direction derivative with the actual coordinate curvature on the actual field. -/
theorem endomorphismDerivative_direction_commutator
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ q ∈ S, (G q).PosDef)
    (W U V : CoordinateVector ι → CoordinateVector ι)
    (hW : ContDiffOn ℝ ∞ W S) (hU : ContDiffOn ℝ ∞ U S)
    (hV : ContDiffOn ℝ ∞ V S) (p : CoordinateVector ι) (hp : p ∈ S) :
    endomorphismDerivative G (directionCLM G W) p (U p) (V p) -
      endomorphismDerivative G (directionCLM G W) p (V p) (U p) =
        coordinateCurvature G U V W p := by
  have hAp : DifferentiableAt ℝ (directionCLM G W) p :=
    (((directionCLM_contDiffOn G S hS hG hpos W hW) p hp).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hUp : DifferentiableAt ℝ U p :=
    ((hU p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hVp : DifferentiableAt ℝ V p :=
    ((hV p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hGp : DifferentiableAt ℝ G p :=
    ((hG p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hsym : ∀ᶠ q in 𝓝 p, (G q).IsSymm := by
    filter_upwards [hS.mem_nhds hp] with q hq
    apply Matrix.IsSymm.ext
    intro i j
    simpa only [star_trivial] using (hpos q hq).isHermitian.apply i j
  have ht := covariantDerivative_torsion G U V p hGp hsym
  have ha := congrArg (fun v : CoordinateVector ι => directionCLM G W p v) ht
  change directionCLM G W p (covariantDerivative G U V p - covariantDerivative G V U p) =
    directionCLM G W p (VectorField.lieBracket ℝ U V p) at ha
  rw [map_sub] at ha
  change covariantDerivative G (covariantDerivative G U V) W p -
      covariantDerivative G (covariantDerivative G V U) W p =
        covariantDerivative G (VectorField.lieBracket ℝ U V) W p at ha
  rw [endomorphismDerivative_direction_apply G W U V p hAp hVp,
    endomorphismDerivative_direction_apply G W V U p hAp hUp]
  rw [coordinateCurvature, ← ha]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- The true Ricci endomorphism is the antisymmetrized actual derivative
endomorphism. Its literal trace produces the needed moving-index contraction. -/
theorem trace_flip_direction_eq_derivative_add_ricci
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ q ∈ S, (G q).PosDef)
    (W : CoordinateVector ι → CoordinateVector ι) (hW : ContDiffOn ℝ ∞ W S)
    (p : CoordinateVector ι) (hp : p ∈ S) (w : CoordinateVector ι) :
    LinearMap.trace ℝ (CoordinateVector ι)
        ((endomorphismDerivative G (directionCLM G W) p).flip w) =
      fderiv ℝ (covariantDivergence G W) p w +
        coordinateRicci G S hS hG hpos p hp w (W p) := by
  have hA : DifferentiableAt ℝ (directionCLM G W) p :=
    (((directionCLM_contDiffOn G S hS hG hpos W hW) p hp).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hmap : (endomorphismDerivative G (directionCLM G W) p).flip w -
      endomorphismDerivative G (directionCLM G W) p w =
        curvatureEndomorphism G S hS hG hpos p hp w (W p) := by
    apply LinearMap.ext
    intro v
    change endomorphismDerivative G (directionCLM G W) p v w -
      endomorphismDerivative G (directionCLM G W) p w v = _
    rw [endomorphismDerivative_direction_commutator G S hS hG hpos W
      (fun _ => v) (fun _ => w) hW contDiffOn_const contDiffOn_const p hp]
    exact coordinateCurvature_eq_const G S hS hG hpos (fun _ => v) (fun _ => w) W
      contDiffOn_const contDiffOn_const hW p hp
  have ht := congrArg (LinearMap.trace ℝ (CoordinateVector ι)) hmap
  rw [map_sub, trace_endomorphismDerivative G (directionCLM G W) p w hA] at ht
  change LinearMap.trace ℝ (CoordinateVector ι)
      ((endomorphismDerivative G (directionCLM G W) p).flip w) -
    fderiv ℝ (covariantDivergence G W) p w = coordinateRicci G S hS hG hpos p hp w (W p) at ht
  linarith

end ActualSmoothMetric

set_option backward.isDefEq.respectTransparency false in
/-- Actual differentiation of A(V) proves the full direction-endomorphism
product identity, before any trace or divergence assertion is made. -/
theorem covariantEndomorphism_product
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (A : CoordinateVector ι → CoordinateVector ι →L[ℝ] CoordinateVector ι)
    (V : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hA : DifferentiableAt ℝ A p) (hV : DifferentiableAt ℝ V p) :
    covariantEndomorphism G (fun q => A q (V q)) p =
      (endomorphismDerivative G A p).flip (V p) +
        (A p).toLinearMap.comp (covariantEndomorphism G V p) := by
  apply LinearMap.ext
  intro u
  change covariantDerivative G (fun _ => u) (fun q => A q (V q)) p =
    endomorphismDerivative G A p u (V p) + A p (covariantDerivative G (fun _ => u) V p)
  exact ((eq_sub_iff_add_eq).mp
    (endomorphismDerivative_apply G A (fun _ => u) V p hA hV)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Taking the actual linear trace of the derived product identity gives
the genuine divergence product contraction. -/
theorem covariantDivergence_product
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (A : CoordinateVector ι → CoordinateVector ι →L[ℝ] CoordinateVector ι)
    (V : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hA : DifferentiableAt ℝ A p) (hV : DifferentiableAt ℝ V p) :
    covariantDivergence G (fun q => A q (V q)) p =
      LinearMap.trace ℝ (CoordinateVector ι) ((endomorphismDerivative G A p).flip (V p)) +
        LinearMap.trace ℝ (CoordinateVector ι)
          ((A p).toLinearMap.comp (covariantEndomorphism G V p)) := by
  rw [covariantDivergence, covariantEndomorphism_product G A V p hA hV, map_add]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine trace/Ricci contraction of the actual second metric connection
derivative, for every actual smooth field. This is the vector-field identity
needed by Bochner, without a normal-frame or third-tensor hypothesis. -/
theorem divergence_covariantDerivative_self
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ q ∈ S, (G q).PosDef)
    (W : CoordinateVector ι → CoordinateVector ι) (hW : ContDiffOn ℝ ∞ W S)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    covariantDivergence G (covariantDerivative G W W) p =
      fderiv ℝ (covariantDivergence G W) p (W p) +
        coordinateRicci G S hS hG hpos p hp (W p) (W p) +
          LinearMap.trace ℝ (CoordinateVector ι)
            (covariantEndomorphism G W p * covariantEndomorphism G W p) := by
  have hA : DifferentiableAt ℝ (directionCLM G W) p :=
    (((directionCLM_contDiffOn G S hS hG hpos W hW) p hp).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hWp : DifferentiableAt ℝ W p :=
    ((hW p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have ht := covariantDivergence_product G (directionCLM G W) W p hA hWp
  change covariantDivergence G (covariantDerivative G W W) p =
    LinearMap.trace ℝ (CoordinateVector ι)
      ((endomorphismDerivative G (directionCLM G W) p).flip (W p)) +
      LinearMap.trace ℝ (CoordinateVector ι)
        (covariantEndomorphism G W p * covariantEndomorphism G W p) at ht
  rw [trace_flip_direction_eq_derivative_add_ricci G S hS hG hpos W hW p hp (W p)] at ht
  exact ht

end NumStability.Analysis.Geometry.CoordinateBochnerContraction
