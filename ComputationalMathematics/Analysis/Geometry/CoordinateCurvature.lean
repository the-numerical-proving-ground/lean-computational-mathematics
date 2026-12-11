import ComputationalMathematics.Analysis.Geometry.CoordinateCoefficientRegularity
import ComputationalMathematics.Analysis.Geometry.CoordinateMetricCompatibility
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.Linarith

/-!
# Actual coordinate curvature and metric skew symmetry

Curvature uses the actual metric-derived covariant derivative and the actual
normed-space Lie bracket. Smooth output is derived. Differentiating the proved
metric compatibility twice and using the genuine scalar Lie-bracket action
identity proves skew symmetry in the final metric slots. No curvature or
compatibility profile is supplied. All finite coordinate dimensions including
zero retain the existing norms. Global atlas transport, tensoriality, Ricci and
Bochner identities remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateCurvature
open CoordinateKoszul CoordinateCovariantDerivative CoordinateCoefficientRegularity
open CoordinateMetricCompatibility
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal coordinate connection commutator with the actual bracket. -/
def coordinateCurvature (G : CoordinateVector ι → Matrix ι ι ℝ)
    (U V W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι) : CoordinateVector ι :=
  covariantDerivative G U (covariantDerivative G V W) p -
    covariantDerivative G V (covariantDerivative G U W) p -
      covariantDerivative G (VectorField.lieBracket ℝ U V) W p

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
/-- The actual variable metric pairing of two smooth fields is smooth. -/
theorem metricPairing_contDiffOn (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hG : ContDiffOn ℝ ∞ G S)
    (W Z : CoordinateVector ι → CoordinateVector ι)
    (hW : ContDiffOn ℝ ∞ W S) (hZ : ContDiffOn ℝ ∞ Z S) :
    ContDiffOn ℝ ∞ (fun p => W p ⬝ᵥ (G p *ᵥ Z p)) S := by
  have he (i j : ι) : ContDiffOn ℝ ∞ (fun p => W p i * G p i j * Z p j) S :=
    ((contDiffOn_pi.mp hW i).mul
      (contDiffOn_pi.mp (contDiffOn_pi.mp hG i) j)).mul (contDiffOn_pi.mp hZ j)
  have hsum := ContDiffOn.sum (s := Finset.univ) (fun i _ =>
    ContDiffOn.sum (s := Finset.univ) (fun j _ => he i j))
  convert hsum using 1
  funext p
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Actual derivative and coefficient regularity prove smooth curvature output. -/
theorem coordinateCurvature_contDiffOn (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ p ∈ S, (G p).PosDef)
    (U V W : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hV : ContDiffOn ℝ ∞ V S) (hW : ContDiffOn ℝ ∞ W S) :
    ContDiffOn ℝ ∞ (coordinateCurvature G U V W) S := by
  have hdU : ContDiffOn ℝ ∞ (fderiv ℝ U) S := hU.fderiv_of_isOpen hS (by simp)
  have hdV : ContDiffOn ℝ ∞ (fderiv ℝ V) S := hV.fderiv_of_isOpen hS (by simp)
  have hb : ContDiffOn ℝ ∞ (VectorField.lieBracket ℝ U V) S :=
    (hdV.clm_apply hU).sub (hdU.clm_apply hV)
  exact ((covariantDerivative_contDiffOn G S hS hG hpos U
    (covariantDerivative G V W) hU (covariantDerivative_contDiffOn G S hS hG hpos V W hV hW)).sub
    (covariantDerivative_contDiffOn G S hS hG hpos V
      (covariantDerivative G U W) hV (covariantDerivative_contDiffOn G S hS hG hpos U W hU hW))).sub
    (covariantDerivative_contDiffOn G S hS hG hpos (VectorField.lieBracket ℝ U V) W hb hW)

set_option backward.isDefEq.respectTransparency false in
/-- The actual curvature is skew in the final metric slots. This follows
from genuine differentiated compatibility and scalar Lie-bracket action. -/
theorem coordinateCurvature_metric_skew
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ p ∈ S, (G p).PosDef)
    (U V W Z : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hV : ContDiffOn ℝ ∞ V S)
    (hW : ContDiffOn ℝ ∞ W S) (hZ : ContDiffOn ℝ ∞ Z S)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G U V W p ⬝ᵥ (G p *ᵥ Z p) +
      W p ⬝ᵥ (G p *ᵥ coordinateCurvature G U V Z p) = 0 := by
  let nabla := covariantDerivative G
  let P (X Y : CoordinateVector ι → CoordinateVector ι) := fun q => X q ⬝ᵥ (G q *ᵥ Y q)
  have hc (A X Y : CoordinateVector ι → CoordinateVector ι)
      (hX : ContDiffOn ℝ ∞ X S) (hY : ContDiffOn ℝ ∞ Y S)
      (q : CoordinateVector ι) (hq : q ∈ S) :
      fderiv ℝ (P X Y) q (A q) = P (nabla A X) Y q + P X (nabla A Y) q := by
    have hdG : DifferentiableAt ℝ G q :=
      ((hG q hq).contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
    have hs : ∀ᶠ r in 𝓝 q, (G r).IsSymm := by
      filter_upwards [hS.mem_nhds hq] with r hr
      apply Matrix.IsSymm.ext
      intro i j
      simpa only [star_trivial] using (hpos r hr).isHermitian.apply i j
    exact covariantDerivative_metric_compatible G A X Y q (hpos q hq) hdG hs
      (((hX q hq).contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp))
      (((hY q hq).contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp))
  have hVW := covariantDerivative_contDiffOn G S hS hG hpos V W hV hW
  have hVZ := covariantDerivative_contDiffOn G S hS hG hpos V Z hV hZ
  have hUW := covariantDerivative_contDiffOn G S hS hG hpos U W hU hW
  have hUZ := covariantDerivative_contDiffOn G S hS hG hpos U Z hU hZ
  have heqV : (fun q => fderiv ℝ (P W Z) q (V q)) =ᶠ[𝓝 p]
      (fun q => P (nabla V W) Z q + P W (nabla V Z) q) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact hc V W Z hW hZ q hq
  have heqU : (fun q => fderiv ℝ (P W Z) q (U q)) =ᶠ[𝓝 p]
      (fun q => P (nabla U W) Z q + P W (nabla U Z) q) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact hc U W Z hW hZ q hq
  have hD1 : DifferentiableAt ℝ (P (nabla V W) Z) p :=
    (((metricPairing_contDiffOn G S hG (nabla V W) Z hVW hZ) p hp).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hD2 : DifferentiableAt ℝ (P W (nabla V Z)) p :=
    (((metricPairing_contDiffOn G S hG W (nabla V Z) hW hVZ) p hp).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hD3 : DifferentiableAt ℝ (P (nabla U W) Z) p :=
    (((metricPairing_contDiffOn G S hG (nabla U W) Z hUW hZ) p hp).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hD4 : DifferentiableAt ℝ (P W (nabla U Z)) p :=
    (((metricPairing_contDiffOn G S hG W (nabla U Z) hW hUZ) p hp).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hdV : fderiv ℝ (fun q => fderiv ℝ (P W Z) q (V q)) p (U p) =
      P (nabla U (nabla V W)) Z p + P (nabla V W) (nabla U Z) p +
        (P (nabla U W) (nabla V Z) p + P W (nabla U (nabla V Z)) p) := by
    rw [heqV.fderiv_eq, fderiv_fun_add hD1 hD2, add_apply,
      hc U (nabla V W) Z hVW hZ p hp, hc U W (nabla V Z) hW hVZ p hp]
  have hdU : fderiv ℝ (fun q => fderiv ℝ (P W Z) q (U q)) p (V p) =
      P (nabla V (nabla U W)) Z p + P (nabla U W) (nabla V Z) p +
        (P (nabla V W) (nabla U Z) p + P W (nabla V (nabla U Z)) p) := by
    rw [heqU.fderiv_eq, fderiv_fun_add hD3 hD4, add_apply,
      hc V (nabla U W) Z hUW hZ p hp, hc V W (nabla U Z) hW hUZ p hp]
  have hbound : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hl := VectorField.fderiv_apply_lieBracket (𝕜 := ℝ) (f := P W Z) (V := U) (W := V)
    ((metricPairing_contDiffOn G S hG W Z hW hZ p hp).contDiffAt (hS.mem_nhds hp)) hbound
    (((hU p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))
    (((hV p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))
  rw [hdV, hdU, hc (VectorField.lieBracket ℝ U V) W Z hW hZ p hp] at hl
  dsimp only [P, nabla] at hl
  simp only [coordinateCurvature, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
  linarith only [hl]

end NumStability.Analysis.Geometry.CoordinateCurvature
