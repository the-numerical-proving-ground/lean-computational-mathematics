import ComputationalMathematics.Analysis.Geometry.CoordinateCurvatureTensoriality

/-!
# Point values of actual metric-derived coordinate curvature

A finite coordinate expansion proves that an operation linear over actual smooth
scalar functions depends only on the field value at the evaluation point. The
proved tensor laws discharge every such premise for the actual curvature.
No supplied tensor/curvature profile or new norm is used. Finite dimension zero
is retained. Global atlas transport and Ricci are separate obligations.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateCurvaturePointValues
open CoordinateKoszul CoordinateCurvature CoordinateCurvatureTensoriality
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- Actual finite coordinate expansion turns smooth-function linearity into
point-value dependence. This elementary lemma has no geometric hypotheses. -/
theorem smoothFunctionLinear_eq_const
    (S : Set (CoordinateVector ι)) (p : CoordinateVector ι)
    (T : (CoordinateVector ι → CoordinateVector ι) → CoordinateVector ι)
    (hadd : ∀ X Y, ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
      T (X + Y) = T X + T Y)
    (hsmul : ∀ (a : CoordinateVector ι → ℝ) X,
      ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ X S →
      T (fun q => a q • X q) = a p • T X)
    (U : CoordinateVector ι → CoordinateVector ι) (hU : ContDiffOn ℝ ∞ U S) :
    T U = T (fun _ => U p) := by
  have hz : T (0 : CoordinateVector ι → CoordinateVector ι) = 0 := by
    have h : T (0 : CoordinateVector ι → CoordinateVector ι) = T 0 + T 0 := by
      simpa only [add_zero] using hadd 0 0 contDiffOn_const contDiffOn_const
    apply add_left_cancel (a := T 0)
    exact h.symm.trans (add_zero (T 0)).symm
  have hformula (X : CoordinateVector ι → CoordinateVector ι)
      (hX : ContDiffOn ℝ ∞ X S) :
      T X = ∑ i, X p i • T (fun _ => (Pi.single i (1 : ℝ) : CoordinateVector ι)) := by
    have hsum (t : Finset ι) :
        T (fun q => ∑ i ∈ t, X q i • (Pi.single i (1 : ℝ) : CoordinateVector ι)) =
          ∑ i ∈ t, X p i • T (fun _ => (Pi.single i (1 : ℝ) : CoordinateVector ι)) := by
      induction t using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using! hz
      | @insert i t hi ih =>
        simp only [Finset.sum_insert hi]
        change T ((fun q => X q i • (Pi.single i (1 : ℝ) : CoordinateVector ι)) +
          (fun q => ∑ j ∈ t, X q j • (Pi.single j (1 : ℝ) : CoordinateVector ι))) = _
        rw [hadd (fun q => X q i • (Pi.single i (1 : ℝ) : CoordinateVector ι))
          (fun q => ∑ j ∈ t, X q j • (Pi.single j (1 : ℝ) : CoordinateVector ι))
          ((contDiffOn_pi.mp hX i).smul contDiffOn_const)
          (ContDiffOn.sum (fun j _ => (contDiffOn_pi.mp hX j).smul contDiffOn_const)),
          hsmul (fun q => X q i) (fun _ => (Pi.single i (1 : ℝ) : CoordinateVector ι))
            (contDiffOn_pi.mp hX i) contDiffOn_const, ih]
    have he : X = (fun q => ∑ i, X q i • (Pi.single i (1 : ℝ) : CoordinateVector ι)) := by
      funext q j
      simp [Pi.single_apply, smul_eq_mul]
    exact (congrArg T he).trans (hsum Finset.univ)
  exact (hformula U hU).trans (hformula (fun _ => U p) contDiffOn_const).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual curvature depends only on its first field's point value. -/
theorem coordinateCurvature_eq_const_first
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (U V W : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hW : ContDiffOn ℝ ∞ W S)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G U V W p = coordinateCurvature G (fun _ => U p) V W p := by
  apply smoothFunctionLinear_eq_const S p (fun X => coordinateCurvature G X V W p)
    (fun X Y hX hY => coordinateCurvature_add_first G S hS hG hpos X Y V W hX hY hW p hp)
    (fun a X ha hX => coordinateCurvature_smul_function_first G S hS hG hpos a X V W
      hX hW p hp (((ha p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))) U hU

set_option backward.isDefEq.respectTransparency false in
/-- The actual curvature depends only on its second field's point value. -/
theorem coordinateCurvature_eq_const_second
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (U V W : CoordinateVector ι → CoordinateVector ι)
    (hV : ContDiffOn ℝ ∞ V S) (hW : ContDiffOn ℝ ∞ W S)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G U V W p = coordinateCurvature G U (fun _ => V p) W p := by
  apply smoothFunctionLinear_eq_const S p (fun X => coordinateCurvature G U X W p)
    (fun X Y hX hY => coordinateCurvature_add_second G S hS hG hpos U X Y W hX hY hW p hp)
    (fun a X ha hX => coordinateCurvature_smul_function_second G S hS hG hpos a U X W
      hX hW p hp (((ha p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))) V hV

set_option backward.isDefEq.respectTransparency false in
/-- The actual curvature depends only on its third field's point value. -/
theorem coordinateCurvature_eq_const_third
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (U V W : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hV : ContDiffOn ℝ ∞ V S)
    (hW : ContDiffOn ℝ ∞ W S) (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G U V W p = coordinateCurvature G U V (fun _ => W p) p := by
  apply smoothFunctionLinear_eq_const S p (fun X => coordinateCurvature G U V X p)
    (fun X Y hX hY => coordinateCurvature_add_third G S hS hG hpos U V X Y hU hV hX hY p hp)
    (fun a X ha hX => coordinateCurvature_smul_function_third G S hS hG hpos a U V X
      ha hU hV hX p hp) W hW

set_option backward.isDefEq.respectTransparency false in
/-- The actual connection commutator on smooth fields is the actual operation
on their three point values. All point-value properties are proved here. -/
theorem coordinateCurvature_eq_const
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (U V W : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hV : ContDiffOn ℝ ∞ V S)
    (hW : ContDiffOn ℝ ∞ W S) (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateCurvature G U V W p =
      coordinateCurvature G (fun _ => U p) (fun _ => V p) (fun _ => W p) p := by
  rw [coordinateCurvature_eq_const_first G S hS hG hpos U V W hU hW p hp,
    coordinateCurvature_eq_const_second G S hS hG hpos (fun _ => U p) V W hV hW p hp,
    coordinateCurvature_eq_const_third G S hS hG hpos (fun _ => U p) (fun _ => V p) W
      contDiffOn_const contDiffOn_const hW p hp]

end NumStability.Analysis.Geometry.CoordinateCurvaturePointValues
