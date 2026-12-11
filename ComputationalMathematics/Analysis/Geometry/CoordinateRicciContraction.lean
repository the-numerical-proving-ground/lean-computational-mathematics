import ComputationalMathematics.Analysis.Geometry.CoordinateCurvaturePointValues
import Mathlib.LinearAlgebra.Trace

/-!
# Actual trace contraction of metric-derived coordinate curvature

The actual connection commutator gives a proved linear endomorphism in its
first vector. Ricci is its literal, basis-independent trace. The actual tensor
laws prove bilinearity of this contraction; the trace is evaluated in standard
coordinates only as a theorem. Empty finite coordinates are retained. No Ricci
profile, curvature oracle, new norm or global manifold identity is assumed.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateRicciContraction
open CoordinateKoszul CoordinateCurvature CoordinateCurvatureTensoriality
open CoordinateCurvaturePointValues
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- The actual curvature in its first vector, bundled using proved laws. -/
def curvatureEndomorphism
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (v w : CoordinateVector ι) :
    CoordinateVector ι →ₗ[ℝ] CoordinateVector ι where
  toFun u := coordinateCurvature G (fun _ => u) (fun _ => v) (fun _ => w) p
  map_add' u u' := by
    simpa using! coordinateCurvature_add_first G S hS hG hpos (fun _ => u) (fun _ => u')
      (fun _ => v) (fun _ => w) contDiffOn_const contDiffOn_const contDiffOn_const p hp
  map_smul' a u := by
    simpa using coordinateCurvature_smul_function_first G S hS hG hpos (fun _ => a)
      (fun _ => u) (fun _ => v) (fun _ => w) contDiffOn_const contDiffOn_const p hp
      (differentiableAt_const a)

set_option backward.isDefEq.respectTransparency false in
/-- The constructed endomorphism evaluates the literal connection commutator. -/
theorem curvatureEndomorphism_apply
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (u v w : CoordinateVector ι) :
    curvatureEndomorphism G S hS hG hpos p hp v w u =
      coordinateCurvature G (fun _ => u) (fun _ => v) (fun _ => w) p := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual smooth-field commutator agrees with the constructed pointwise
endomorphism on the fields' actual values. -/
theorem coordinateCurvature_eq_curvatureEndomorphism
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (U V W : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hV : ContDiffOn ℝ ∞ V S)
    (hW : ContDiffOn ℝ ∞ W S) (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G U V W p =
      curvatureEndomorphism G S hS hG hpos p hp (V p) (W p) (U p) :=
  coordinateCurvature_eq_const G S hS hG hpos U V W hU hV hW p hp

set_option backward.isDefEq.respectTransparency false in
/-- Ricci is the literal trace of the actual curvature endomorphism. -/
def coordinateRicci
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (v w : CoordinateVector ι) : ℝ :=
  LinearMap.trace ℝ (CoordinateVector ι) (curvatureEndomorphism G S hS hG hpos p hp v w)

set_option backward.isDefEq.respectTransparency false in
/-- A standard coordinate sum evaluates, rather than defines, the trace. -/
theorem coordinateRicci_eq_sum
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (v w : CoordinateVector ι) :
    coordinateRicci G S hS hG hpos p hp v w =
      ∑ i, coordinateCurvature G (fun _ => Pi.single i 1) (fun _ => v) (fun _ => w) p i := by
  rw [coordinateRicci, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, curvatureEndomorphism_apply]

set_option backward.isDefEq.respectTransparency false in
/-- First-input additivity is proved from the actual curvature laws. -/
theorem coordinateRicci_add_left
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (v v' w : CoordinateVector ι) :
    coordinateRicci G S hS hG hpos p hp (v + v') w =
      coordinateRicci G S hS hG hpos p hp v w + coordinateRicci G S hS hG hpos p hp v' w := by
  have he : curvatureEndomorphism G S hS hG hpos p hp (v + v') w =
      curvatureEndomorphism G S hS hG hpos p hp v w +
        curvatureEndomorphism G S hS hG hpos p hp v' w := by
    apply LinearMap.ext
    intro u
    simpa only [curvatureEndomorphism_apply, LinearMap.add_apply] using!
      coordinateCurvature_add_second G S hS hG hpos (fun _ => u) (fun _ => v)
        (fun _ => v') (fun _ => w) contDiffOn_const contDiffOn_const contDiffOn_const p hp
  simp only [coordinateRicci, he, map_add]

set_option backward.isDefEq.respectTransparency false in
/-- First-input homogeneity is proved from the actual curvature laws. -/
theorem coordinateRicci_smul_left
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (a : ℝ) (v w : CoordinateVector ι) :
    coordinateRicci G S hS hG hpos p hp (a • v) w =
      a • coordinateRicci G S hS hG hpos p hp v w := by
  have he : curvatureEndomorphism G S hS hG hpos p hp (a • v) w =
      a • curvatureEndomorphism G S hS hG hpos p hp v w := by
    apply LinearMap.ext
    intro u
    simpa only [curvatureEndomorphism_apply, LinearMap.smul_apply] using
      coordinateCurvature_smul_function_second G S hS hG hpos (fun _ => a)
        (fun _ => u) (fun _ => v) (fun _ => w) contDiffOn_const contDiffOn_const p hp
        (differentiableAt_const a)
  simp only [coordinateRicci, he, map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Second-input additivity is proved from the actual curvature laws. -/
theorem coordinateRicci_add_right
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (v w w' : CoordinateVector ι) :
    coordinateRicci G S hS hG hpos p hp v (w + w') =
      coordinateRicci G S hS hG hpos p hp v w + coordinateRicci G S hS hG hpos p hp v w' := by
  have he : curvatureEndomorphism G S hS hG hpos p hp v (w + w') =
      curvatureEndomorphism G S hS hG hpos p hp v w +
        curvatureEndomorphism G S hS hG hpos p hp v w' := by
    apply LinearMap.ext
    intro u
    simpa only [curvatureEndomorphism_apply, LinearMap.add_apply] using!
      coordinateCurvature_add_third G S hS hG hpos (fun _ => u) (fun _ => v)
        (fun _ => w) (fun _ => w') contDiffOn_const contDiffOn_const contDiffOn_const
        contDiffOn_const p hp
  simp only [coordinateRicci, he, map_add]

set_option backward.isDefEq.respectTransparency false in
/-- Second-input homogeneity is proved from the actual curvature laws. -/
theorem coordinateRicci_smul_right
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (a : ℝ) (v w : CoordinateVector ι) :
    coordinateRicci G S hS hG hpos p hp v (a • w) =
      a • coordinateRicci G S hS hG hpos p hp v w := by
  have he : curvatureEndomorphism G S hS hG hpos p hp v (a • w) =
      a • curvatureEndomorphism G S hS hG hpos p hp v w := by
    apply LinearMap.ext
    intro u
    simpa only [curvatureEndomorphism_apply, LinearMap.smul_apply] using
      coordinateCurvature_smul_function_third G S hS hG hpos (fun _ => a)
        (fun _ => u) (fun _ => v) (fun _ => w) contDiffOn_const contDiffOn_const
        contDiffOn_const contDiffOn_const p hp
  simp only [coordinateRicci, he, map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Actual Ricci contraction bundled as a bilinear form using proved laws. -/
def ricciBilinear
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) : CoordinateVector ι →ₗ[ℝ] CoordinateVector ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (coordinateRicci G S hS hG hpos p hp)
    (coordinateRicci_add_left G S hS hG hpos p hp)
    (coordinateRicci_smul_left G S hS hG hpos p hp)
    (coordinateRicci_add_right G S hS hG hpos p hp)
    (coordinateRicci_smul_right G S hS hG hpos p hp)

end NumStability.Analysis.Geometry.CoordinateRicciContraction
