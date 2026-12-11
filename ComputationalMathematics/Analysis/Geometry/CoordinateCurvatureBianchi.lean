import ComputationalMathematics.Analysis.Geometry.CoordinateCurvaturePointValues

/-!
# First Bianchi identity for actual metric-derived curvature

The actual torsion-free connection on constant coordinate fields has symmetric
inner covariant derivatives on the genuine metric neighborhood. Equality of
actual germs permits differentiating these identities. Their cyclic cancellation
proves the first Bianchi identity, then proved point-value dependence gives the
identity for arbitrary smooth fields. All finite dimensions including zero retain
the original norms. No curvature symmetry profile is assumed.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateCurvatureBianchi
open CoordinateKoszul CoordinateCovariantDerivative CoordinateCurvature
open CoordinateCurvaturePointValues
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- The cyclic identity for actual constant-field curvature follows from the
proved genuine torsion law and actual differentiated neighborhood identities. -/
theorem coordinateCurvature_bianchi_const
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (u v w p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G (fun _ => u) (fun _ => v) (fun _ => w) p +
      coordinateCurvature G (fun _ => v) (fun _ => w) (fun _ => u) p +
        coordinateCurvature G (fun _ => w) (fun _ => u) (fun _ => v) p = 0 := by
  have hs (a b : CoordinateVector ι) :
      covariantDerivative G (fun _ => a) (fun _ => b) =ᶠ[𝓝 p]
        covariantDerivative G (fun _ => b) (fun _ => a) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    have hdG := ((hG q hq).contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
    have hsym : ∀ᶠ r in 𝓝 q, (G r).IsSymm := by
      filter_upwards [hS.mem_nhds hq] with r hr
      apply Matrix.IsSymm.ext
      intro i j
      simpa only [star_trivial] using (hpos r hr).isHermitian.apply i j
    apply sub_eq_zero.mp
    rw [covariantDerivative_torsion G (fun _ => a) (fun _ => b) q hdG hsym]
    simp [VectorField.lieBracket, fderiv_const_apply]
  have houter (a b c : CoordinateVector ι) :
      covariantDerivative G (fun _ => a) (covariantDerivative G (fun _ => b) (fun _ => c)) p =
        covariantDerivative G (fun _ => a) (covariantDerivative G (fun _ => c) (fun _ => b)) p := by
    change fderiv ℝ (covariantDerivative G (fun _ => b) (fun _ => c)) p a +
      CoordinateMetricDerivative.coordinateCoefficient G p a
        (covariantDerivative G (fun _ => b) (fun _ => c) p) =
      fderiv ℝ (covariantDerivative G (fun _ => c) (fun _ => b)) p a +
        CoordinateMetricDerivative.coordinateCoefficient G p a
          (covariantDerivative G (fun _ => c) (fun _ => b) p)
    rw [(hs b c).fderiv_eq, (hs b c).self_of_nhds]
  have hz (a b c : CoordinateVector ι) :
      covariantDerivative G (VectorField.lieBracket ℝ (fun _ => a) (fun _ => b))
        (fun _ => c) p = 0 := by
    simp [covariantDerivative, VectorField.lieBracket, fderiv_const_apply]
  rw [coordinateCurvature, coordinateCurvature, coordinateCurvature,
    hz u v w, hz v w u, hz w u v, sub_zero, sub_zero, sub_zero,
    houter u v w, houter v w u, houter w u v]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- The full actual smooth-field first Bianchi identity uses the already
proved point-value dependence; no tensor symmetry is a premise. -/
theorem coordinateCurvature_bianchi
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (U V W : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hV : ContDiffOn ℝ ∞ V S)
    (hW : ContDiffOn ℝ ∞ W S) (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G U V W p + coordinateCurvature G V W U p +
      coordinateCurvature G W U V p = 0 := by
  rw [coordinateCurvature_eq_const G S hS hG hpos U V W hU hV hW p hp,
    coordinateCurvature_eq_const G S hS hG hpos V W U hV hW hU p hp,
    coordinateCurvature_eq_const G S hS hG hpos W U V hW hU hV p hp]
  exact coordinateCurvature_bianchi_const G S hS hG hpos (U p) (V p) (W p) p hp

end NumStability.Analysis.Geometry.CoordinateCurvatureBianchi
