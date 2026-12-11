import ComputationalMathematics.HDP.Vector.OrthogonalSphere
import Mathlib.Tactic

/-!
# Averaging conjugation-invariant laws over the sphere

Actual Haar averaging for covariant events and nonnegative functions under arbitrary conjugation-invariant matrix laws.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open NumStability.HDP.Vector.Spherical

namespace NumStability.HDP.Matrix.Projection

/-- Actual Haar averaging transfers a fixed-vector event under any
conjugation-invariant matrix probability law to its uniform-sphere average.
This is an equality of genuine measures, not a postulated projection tail. -/
theorem conjugation_invariant_event_haar_average (d : ℕ)
    (ν : Measure (Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) [IsProbabilityMeasure ν]
    (hInv : ∀ U : RealOrthogonalGroup (d+1), Measure.map
      (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
        (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U) ν=ν)
    (z : OrthogonalSphere (d+1))
    (B : Set (Matrix (Fin (d+1)) (Fin (d+1)) ℝ × OrthogonalSphere (d+1)))
    (hB : MeasurableSet B)
    (hCov : ∀ (U : RealOrthogonalGroup (d+1)) M,
      ((U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U,z)∈B ↔ (M,U • z)∈B) :
    ν {M | (M,z)∈B} =
      ∫⁻ M,(@uniformUnitSphereMeasure (d+1)) {y | (M,y)∈B} ∂ν := by
  classical
  let f : RealOrthogonalGroup (d+1)→Matrix (Fin (d+1)) (Fin (d+1)) ℝ→ℝ≥0∞ :=
    fun U M=>B.indicator (fun _=>1) (M,U • z)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hB).comp
      (measurable_snd.prodMk (measurable_fst.smul measurable_const))
  have hMain : MeasurableSet {M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ | (M,z)∈B} :=
    hB.preimage (measurable_id.prodMk measurable_const)
  have hInner (U : RealOrthogonalGroup (d+1)) :
      (∫⁻ M,f U M ∂ν)=ν {M | (M,z)∈B} := by
    have hBU : MeasurableSet {M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ | (M,U • z)∈B} :=
      hB.preimage (measurable_id.prodMk measurable_const)
    have hConj : Measurable (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
        (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U) := by fun_prop
    have hset : {M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ | (M,U • z)∈B}=
        (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
          (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U)⁻¹'{M | (M,z)∈B} := by
      ext M
      exact (hCov U M).symm
    calc
      _ = ν {M | (M,U • z)∈B} := by
        change (∫⁻ M,({M | (M,U • z)∈B}.indicator (fun _=>1)) M ∂ν)=_
        exact lintegral_indicator_one hBU
      _ = _ := by rw [hset,←Measure.map_apply hConj hMain,hInv U]
  have hOuter (M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :
      (∫⁻ U,f U M ∂normalizedOrthogonalHaar (d+1))=
        (@uniformUnitSphereMeasure (d+1)) {y | (M,y)∈B} := by
    have hBM : MeasurableSet {y : OrthogonalSphere (d+1) | (M,y)∈B} :=
      hB.preimage (measurable_const.prodMk measurable_id)
    have h := (haar_unitOrbit_hasLaw d z).lintegral_comp
      (f:={y | (M,y)∈B}.indicator (fun _=>(1:ℝ≥0∞)))
      ((measurable_const.indicator hBM).aemeasurable)
    calc
      _ = ∫⁻ y,({y | (M,y)∈B}.indicator (fun _=>1)) y
          ∂(@uniformUnitSphereMeasure (d+1)) := by
        simpa only [f,Set.indicator,Set.mem_ofPred_eq] using h
      _ = _ := lintegral_indicator_one hBM
  calc
    ν {M | (M,z)∈B} = ∫⁻ _U : RealOrthogonalGroup (d+1),ν {M | (M,z)∈B}
        ∂normalizedOrthogonalHaar (d+1) := by simp
    _ = ∫⁻ U,∫⁻ M,f U M ∂ν ∂normalizedOrthogonalHaar (d+1) := by
      apply lintegral_congr
      intro U
      exact (hInner U).symm
    _ = ∫⁻ M,∫⁻ U,f U M ∂normalizedOrthogonalHaar (d+1) ∂ν :=
      lintegral_lintegral_swap hf.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro M
      exact hOuter M

/-- Function form of the actual Haar averaging identity, also suitable for
second moments. No scalar concentration estimate is among its hypotheses. -/
theorem conjugation_invariant_function_haar_average (d : ℕ)
    (ν : Measure (Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) [IsProbabilityMeasure ν]
    (hInv : ∀ U : RealOrthogonalGroup (d+1), Measure.map
      (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
        (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U) ν=ν)
    (z : OrthogonalSphere (d+1))
    (F : Matrix (Fin (d+1)) (Fin (d+1)) ℝ × OrthogonalSphere (d+1)→ℝ≥0∞)
    (hF : Measurable F)
    (hCov : ∀ (U : RealOrthogonalGroup (d+1)) M,
      F ((U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U,z)=F (M,U • z)) :
    (∫⁻ M,F (M,z) ∂ν)=
      ∫⁻ M,∫⁻ y,F (M,y) ∂(@uniformUnitSphereMeasure (d+1)) ∂ν := by
  let f : RealOrthogonalGroup (d+1)→Matrix (Fin (d+1)) (Fin (d+1)) ℝ→ℝ≥0∞ :=
    fun U M=>F (M,U • z)
  have hf : Measurable (Function.uncurry f) :=
    hF.comp (measurable_snd.prodMk (measurable_fst.smul measurable_const))
  have hFz : Measurable (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>F (M,z)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hInner (U : RealOrthogonalGroup (d+1)) :
      (∫⁻ M,f U M ∂ν)=(∫⁻ M,F (M,z) ∂ν) := by
    have hConj : Measurable (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
        (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U) := by fun_prop
    calc
      _ = ∫⁻ M,F ((U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U,z) ∂ν := by
        apply lintegral_congr
        intro M
        exact (hCov U M).symm
      _ = ∫⁻ M,F (M,z) ∂Measure.map
          (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
            (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U) ν :=
        (lintegral_map hFz hConj).symm
      _ = _ := by rw [hInv U]
  have hOuter (M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :
      (∫⁻ U,f U M ∂normalizedOrthogonalHaar (d+1))=
        ∫⁻ y,F (M,y) ∂(@uniformUnitSphereMeasure (d+1)) := by
    exact (haar_unitOrbit_hasLaw d z).lintegral_comp
      ((hF.comp (measurable_const.prodMk measurable_id)).aemeasurable)
  calc
    _ = ∫⁻ _U : RealOrthogonalGroup (d+1),(∫⁻ M,F (M,z) ∂ν)
        ∂normalizedOrthogonalHaar (d+1) := by simp
    _ = ∫⁻ U,∫⁻ M,f U M ∂ν ∂normalizedOrthogonalHaar (d+1) := by
      apply lintegral_congr
      intro U
      exact (hInner U).symm
    _ = ∫⁻ M,∫⁻ U,f U M ∂normalizedOrthogonalHaar (d+1) ∂ν :=
      lintegral_lintegral_swap hf.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro M
      exact hOuter M

end NumStability.HDP.Matrix.Projection

end
