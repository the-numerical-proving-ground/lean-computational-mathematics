import ComputationalMathematics.Analysis.Geometry.CoordinateRicciContraction
import ComputationalMathematics.Analysis.Geometry.CoordinateCurvatureBianchi
import ComputationalMathematics.Analysis.InnerProductSpace.MetricSkewTrace

/-!
# Symmetry of the actual Ricci contraction

The actual curvature in its final vector is a proved linear map. Its genuine
metric skewness gives zero trace without changing the original norm. The proved
first Bianchi identity identifies the difference of the two actual Ricci
endomorphisms with the negative final-slot map, so their actual traces agree.
No Ricci-symmetry or curvature profile is assumed; dimension zero is included.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateRicciSymmetry
open CoordinateKoszul CoordinateCurvature CoordinateCurvatureTensoriality
open CoordinateRicciContraction CoordinateCurvatureBianchi
open NumStability.Analysis.InnerProductSpace.MetricSkewTrace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- The actual curvature commutator bundled in its final vector, with
linearity supplied by the previously proved metric-derived tensor laws. -/
def finalCurvatureEndomorphism
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (u v : CoordinateVector ι) :
    CoordinateVector ι →ₗ[ℝ] CoordinateVector ι where
  toFun w := coordinateCurvature G (fun _ => u) (fun _ => v) (fun _ => w) p
  map_add' w z := by
    simpa using! coordinateCurvature_add_third G S hS hG hpos (fun _ => u)
      (fun _ => v) (fun _ => w) (fun _ => z) contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const p hp
  map_smul' a w := by
    simpa using coordinateCurvature_smul_function_third G S hS hG hpos (fun _ => a)
      (fun _ => u) (fun _ => v) (fun _ => w) contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const p hp

set_option backward.isDefEq.respectTransparency false in
/-- The proved actual metric skew identity forces zero trace in the last slot. -/
theorem finalCurvatureEndomorphism_trace_zero
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (u v : CoordinateVector ι) :
    LinearMap.trace ℝ (CoordinateVector ι) (finalCurvatureEndomorphism G S hS hG hpos p hp u v) =
      0 := by
  apply trace_eq_zero_of_metric_skew (G p) (hpos p hp)
  intro w z
  exact coordinateCurvature_metric_skew G S hS hG hpos (fun _ => u) (fun _ => v)
    (fun _ => w) (fun _ => z) contDiffOn_const contDiffOn_const contDiffOn_const
    contDiffOn_const p hp

set_option backward.isDefEq.respectTransparency false in
/-- Actual Bianchi and actual metric skewness prove symmetry of the genuine
basis-independent Ricci contraction. No symmetry hypothesis is supplied. -/
theorem coordinateRicci_symmetric
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (v w : CoordinateVector ι) :
    coordinateRicci G S hS hG hpos p hp v w = coordinateRicci G S hS hG hpos p hp w v := by
  have he : curvatureEndomorphism G S hS hG hpos p hp v w -
      curvatureEndomorphism G S hS hG hpos p hp w v =
        -finalCurvatureEndomorphism G S hS hG hpos p hp v w := by
    apply LinearMap.ext
    intro x
    let A := coordinateCurvature G (fun _ => x) (fun _ => v) (fun _ => w) p
    let B := coordinateCurvature G (fun _ => x) (fun _ => w) (fun _ => v) p
    let D := coordinateCurvature G (fun _ => v) (fun _ => w) (fun _ => x) p
    have hb := coordinateCurvature_bianchi_const G S hS hG hpos x v w p hp
    rw [coordinateCurvature_swap G (fun _ => w) (fun _ => x) (fun _ => v) p] at hb
    have hz : A + D - B = 0 := by simpa only [sub_eq_add_neg] using hb
    have hA : A = B - D := (eq_sub_iff_add_eq).2 (sub_eq_zero.mp hz)
    change A - B = -D
    rw [hA]
    abel
  have ht : coordinateRicci G S hS hG hpos p hp v w -
      coordinateRicci G S hS hG hpos p hp w v =
        -LinearMap.trace ℝ (CoordinateVector ι)
          (finalCurvatureEndomorphism G S hS hG hpos p hp v w) := by
    simpa only [map_sub, map_neg, coordinateRicci] using
      congrArg (LinearMap.trace ℝ (CoordinateVector ι)) he
  rw [finalCurvatureEndomorphism_trace_zero G S hS hG hpos p hp v w, neg_zero] at ht
  exact sub_eq_zero.mp ht

end NumStability.Analysis.Geometry.CoordinateRicciSymmetry
