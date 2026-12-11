import ComputationalMathematics.Analysis.Geometry.CoordinateCurvature
import ComputationalMathematics.Analysis.Geometry.CoordinateCovariantDivergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Tensor laws for actual coordinate curvature

The operation is the actual metric-derived connection commutator. Its first-pair
skewness and additivity/function linearity follow from the actual connection
laws, builtin bracket product rules and proved metric skew symmetry. Derivative regularity is
derived from the genuine smooth metric and fields on an open set. No curvature,
connection or tensor profile is supplied; all finite dimensions, including zero,
retain their original norms. Point-value and atlas identities remain separate.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateCurvatureTensoriality
open CoordinateKoszul CoordinateCovariantDerivative CoordinateCoefficientRegularity
open CoordinateCurvature CoordinateCovariantDivergence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Alternation of the actual local connection commutator needs no
regularity beyond the total linearity already built into the operator. -/
theorem coordinateCurvature_swap (G : CoordinateVector ι → Matrix ι ι ℝ)
    (U V W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι) :
    coordinateCurvature G U V W p = -coordinateCurvature G V U W p := by
  have hn : covariantDerivative G (VectorField.lieBracket ℝ U V) W p =
      -covariantDerivative G (VectorField.lieBracket ℝ V U) W p := by
    change covariantEndomorphism G W p (VectorField.lieBracket ℝ U V p) =
      -covariantEndomorphism G W p (VectorField.lieBracket ℝ V U p)
    rw [VectorField.lieBracket_swap, map_neg]
  dsimp only [coordinateCurvature]
  rw [hn]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- First-slot additivity for the actual curvature, with the required
intermediate field differentiability derived on the actual open metric domain. -/
theorem coordinateCurvature_add_first
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (U U' V W : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hU' : ContDiffOn ℝ ∞ U' S)
    (hW : ContDiffOn ℝ ∞ W S) (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G (U + U') V W p =
      coordinateCurvature G U V W p + coordinateCurvature G U' V W p := by
  have hfun : covariantDerivative G (U + U') W =
      covariantDerivative G U W + covariantDerivative G U' W := by
    funext q
    exact covariantDerivative_add_left G U U' W q
  have hD1 : DifferentiableAt ℝ (covariantDerivative G U W) p :=
    (((covariantDerivative_contDiffOn G S hS hG hpos U W hU hW) p hp).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hD2 : DifferentiableAt ℝ (covariantDerivative G U' W) p :=
    (((covariantDerivative_contDiffOn G S hS hG hpos U' W hU' hW) p hp).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hDU := ((hU p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hDU' := ((hU' p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hb : covariantDerivative G (VectorField.lieBracket ℝ (U + U') V) W p =
      covariantDerivative G (VectorField.lieBracket ℝ U V) W p +
        covariantDerivative G (VectorField.lieBracket ℝ U' V) W p := by
    change covariantEndomorphism G W p (VectorField.lieBracket ℝ (U + U') V p) =
      covariantEndomorphism G W p (VectorField.lieBracket ℝ U V p) +
        covariantEndomorphism G W p (VectorField.lieBracket ℝ U' V p)
    rw [VectorField.lieBracket_add_left hDU hDU', map_add]
  rw [coordinateCurvature, coordinateCurvature, coordinateCurvature,
    covariantDerivative_add_left, hfun, covariantDerivative_add_right G V _ _ p hD1 hD2, hb]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- Genuine scalar-function linearity in the first curvature slot. The
scalar only needs actual differentiability at the evaluation point. -/
theorem coordinateCurvature_smul_function_first
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (a : CoordinateVector ι → ℝ) (U V W : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hW : ContDiffOn ℝ ∞ W S)
    (p : CoordinateVector ι) (hp : p ∈ S) (ha : DifferentiableAt ℝ a p) :
    coordinateCurvature G (fun q => a q • U q) V W p =
      a p • coordinateCurvature G U V W p := by
  have hfun : covariantDerivative G (fun q => a q • U q) W =
      (fun q => a q • covariantDerivative G U W q) := by
    funext q
    exact covariantDerivative_smul_function_left G a U W q
  have hD : DifferentiableAt ℝ (covariantDerivative G U W) p :=
    (((covariantDerivative_contDiffOn G S hS hG hpos U W hU hW) p hp).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hDU := ((hU p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hb : covariantDerivative G (VectorField.lieBracket ℝ (fun q => a q • U q) V) W p =
      a p • covariantDerivative G (VectorField.lieBracket ℝ U V) W p -
        fderiv ℝ a p (V p) • covariantDerivative G U W p := by
    change covariantEndomorphism G W p (VectorField.lieBracket ℝ (fun q => a q • U q) V p) =
      a p • covariantEndomorphism G W p (VectorField.lieBracket ℝ U V p) -
        fderiv ℝ a p (V p) • covariantEndomorphism G W p (U p)
    rw [VectorField.lieBracket_smul_left ha hDU]
    simp only [map_add, map_smul, neg_smul, map_neg]
    abel
  rw [coordinateCurvature, coordinateCurvature, covariantDerivative_smul_function_left,
    hfun, covariantDerivative_leibniz G a V _ p ha hD, hb]
  simp only [smul_sub]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- Second-slot additivity follows from the actual first-slot law and skewness. -/
theorem coordinateCurvature_add_second
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (U V V' W : CoordinateVector ι → CoordinateVector ι)
    (hV : ContDiffOn ℝ ∞ V S) (hV' : ContDiffOn ℝ ∞ V' S)
    (hW : ContDiffOn ℝ ∞ W S) (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G U (V + V') W p =
      coordinateCurvature G U V W p + coordinateCurvature G U V' W p := by
  rw [coordinateCurvature_swap G U (V + V') W p,
    coordinateCurvature_add_first G S hS hG hpos V V' U W hV hV' hW p hp,
    coordinateCurvature_swap G V U W p, coordinateCurvature_swap G V' U W p]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- Second-slot scalar-function linearity uses only the actual point derivative. -/
theorem coordinateCurvature_smul_function_second
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (a : CoordinateVector ι → ℝ) (U V W : CoordinateVector ι → CoordinateVector ι)
    (hV : ContDiffOn ℝ ∞ V S) (hW : ContDiffOn ℝ ∞ W S)
    (p : CoordinateVector ι) (hp : p ∈ S) (ha : DifferentiableAt ℝ a p) :
    coordinateCurvature G U (fun q => a q • V q) W p =
      a p • coordinateCurvature G U V W p := by
  rw [coordinateCurvature_swap G U (fun q => a q • V q) W p,
    coordinateCurvature_smul_function_first G S hS hG hpos a V U W hV hW p hp ha,
    coordinateCurvature_swap G V U W p]
  simp only [smul_neg, neg_neg]

set_option backward.isDefEq.respectTransparency false in
/-- Actual metric skew symmetry and strict positivity prove third-slot additivity,
using a genuine constant field for the actual output difference. -/
theorem coordinateCurvature_add_third
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (U V W W' : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hV : ContDiffOn ℝ ∞ V S)
    (hW : ContDiffOn ℝ ∞ W S) (hW' : ContDiffOn ℝ ∞ W' S)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G U V (W + W') p =
      coordinateCurvature G U V W p + coordinateCurvature G U V W' p := by
  let δ := coordinateCurvature G U V (W + W') p -
    coordinateCurvature G U V W p - coordinateCurvature G U V W' p
  have h1 := coordinateCurvature_metric_skew G S hS hG hpos U V (W + W') (fun _ => δ)
    hU hV (hW.add hW') contDiffOn_const p hp
  have h2 := coordinateCurvature_metric_skew G S hS hG hpos U V W (fun _ => δ)
    hU hV hW contDiffOn_const p hp
  have h3 := coordinateCurvature_metric_skew G S hS hG hpos U V W' (fun _ => δ)
    hU hV hW' contDiffOn_const p hp
  have he : δ ⬝ᵥ (G p *ᵥ δ) = 0 := by
    change (coordinateCurvature G U V (W + W') p -
      coordinateCurvature G U V W p - coordinateCurvature G U V W' p) ⬝ᵥ (G p *ᵥ δ) = 0
    simp only [sub_dotProduct]
    simp only [Pi.add_apply, add_dotProduct] at h1
    linear_combination h1 - h2 - h3
  have hz : δ = 0 := by
    by_contra hne
    have hstrict : 0 < δ ⬝ᵥ (G p *ᵥ δ) := by
      simpa only [star_trivial] using (hpos p hp).dotProduct_mulVec_pos hne
    linarith
  apply sub_eq_zero.mp
  simpa only [δ, sub_add_eq_sub_sub] using hz

set_option backward.isDefEq.respectTransparency false in
/-- Actual metric skew symmetry proves third-slot scalar-function linearity.
No separately supplied tensor or output-value profile is used. -/
theorem coordinateCurvature_smul_function_third
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (a : CoordinateVector ι → ℝ) (U V W : CoordinateVector ι → CoordinateVector ι)
    (ha : ContDiffOn ℝ ∞ a S) (hU : ContDiffOn ℝ ∞ U S)
    (hV : ContDiffOn ℝ ∞ V S) (hW : ContDiffOn ℝ ∞ W S)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G U V (fun q => a q • W q) p =
      a p • coordinateCurvature G U V W p := by
  let δ := coordinateCurvature G U V (fun q => a q • W q) p -
    a p • coordinateCurvature G U V W p
  have h1 := coordinateCurvature_metric_skew G S hS hG hpos U V
    (fun q => a q • W q) (fun _ => δ) hU hV (ha.smul hW) contDiffOn_const p hp
  have h2 := coordinateCurvature_metric_skew G S hS hG hpos U V W (fun _ => δ)
    hU hV hW contDiffOn_const p hp
  have he : δ ⬝ᵥ (G p *ᵥ δ) = 0 := by
    change (coordinateCurvature G U V (fun q => a q • W q) p -
      a p • coordinateCurvature G U V W p) ⬝ᵥ (G p *ᵥ δ) = 0
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    simp only [smul_dotProduct, smul_eq_mul] at h1
    linear_combination h1 - a p * h2
  have hz : δ = 0 := by
    by_contra hne
    have hstrict : 0 < δ ⬝ᵥ (G p *ᵥ δ) := by
      simpa only [star_trivial] using (hpos p hp).dotProduct_mulVec_pos hne
    linarith
  exact sub_eq_zero.mp hz

end NumStability.Analysis.Geometry.CoordinateCurvatureTensoriality
