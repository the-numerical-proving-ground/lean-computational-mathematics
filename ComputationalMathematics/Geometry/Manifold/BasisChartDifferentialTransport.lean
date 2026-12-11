import ComputationalMathematics.Geometry.Manifold.BasisChartCoordinates
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Actual derivative, scalar and bracket transport through finite-basis charts

The original actual manifold model E and its actual charts remain unchanged.
The fixed genuine basis equivalence only converts coordinate values to finite
Pi coordinates. The actual manifold chain rule gives the actual inverse-chart
derivative; actual two-sided readout recovery identifies its true inverse.
The pinned genuine pullback-bracket theorem and actual scalar chain rule
therefore prove actual finite-coordinate bracket/directional transport.
No derivative/covariance/bracket profile or new norm/global instance is used.
Empty finite bases are included; general-model connection laws/gluing remain
separate obligations to be discharged using these actual identities.
-/
noncomputable section
set_option autoImplicit false
open Bundle Filter
open scoped Topology Manifold ContDiff
namespace NumStability.Geometry.Manifold.BasisChartDifferentialTransport

open ChartGramTransition ChartTangentFieldTransport BasisChartCoordinates VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The actual inverse chart after a fixed genuine finite-basis conversion. -/
def basisInverseChart (e : Module.Basis ι ℝ E) (a : M) : (ι → ℝ) → M :=
  (chartAt E a).symm ∘ e.equivFunL.symm

/-- An actual scalar function in those actual finite-basis chart values. -/
def basisCoordinateFunction (e : Module.Basis ι ℝ E) (a : M) (f : M → ℝ) : (ι → ℝ) → ℝ :=
  f ∘ basisInverseChart e a

set_option backward.isDefEq.respectTransparency false in
private theorem contMDiffAt_basisInverseChart (e : Module.Basis ι ℝ E) (a : M) (z : ι → ℝ)
    (hz : z ∈ basisChartTarget e a) :
    ContMDiffAt (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞ (basisInverseChart e a) z := by
  have hi : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (chartAt E a).symm (e.equivFunL.symm z) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E))) _ hz).contMDiffAt
      ((chartAt E a).open_target.mem_nhds hz)
  exact hi.comp z (e.equivFunL.symm.contDiff.contMDiff z)

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse-chart derivative is the checked original inverse
derivative composed with the actual fixed basis inverse linear map. -/
theorem mfderiv_basisInverseChart (e : Module.Basis ι ℝ E) (a : M) (z : ι → ℝ)
    (hz : z ∈ basisChartTarget e a) :
    (mfderiv (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) (basisInverseChart e a) z : (ι → ℝ) →L[ℝ] E) =
      (inverseChartDerivative (E := E) a (basisInverseChart e a z)).comp
        e.equivFunL.symm.toContinuousLinearMap := by
  have hs : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E a).symm (e.equivFunL.symm z) :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) (chart_mem_atlas E a) hz
  have hl : MDifferentiableAt (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) e.equivFunL.symm z :=
    mdifferentiableAt_iff_differentiableAt.mpr e.equivFunL.symm.toContinuousLinearMap.differentiableAt
  have h := mfderiv_comp (E := ι → ℝ) (E' := E) (E'' := E)
    (I := 𝓘(ℝ, ι → ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) z hs hl
  have hlin : mfderiv (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) e.equivFunL.symm z =
      e.equivFunL.symm.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact e.equivFunL.symm.toContinuousLinearMap.fderiv (x := z)
  rw [hlin] at h
  have hy : e.equivFunL.symm z ∈ (chartAt E a).target := hz
  change mfderiv (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E))
      ((chartAt E a).symm ∘ e.equivFunL.symm) z =
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E a).symm
      ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm z)))).comp
        e.equivFunL.symm.toContinuousLinearMap
  rw [(chartAt E a).right_inv hy]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The genuine inverse used by the manifold pullback is the actual original
readout followed by the fixed genuine finite-basis coordinate map. -/
theorem mfderiv_basisInverseChart_inverse (e : Module.Basis ι ℝ E) (a : M) (z : ι → ℝ)
    (hz : z ∈ basisChartTarget e a) :
    (mfderiv (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) (basisInverseChart e a) z).inverse =
      e.equivFunL.toContinuousLinearMap.comp
        (chartReadout (E := E) a (basisInverseChart e a z)) := by
  rw [mfderiv_basisInverseChart e a z hz]
  have hp : basisInverseChart e a z ∈ (chartAt E a).source := (chartAt E a).map_target hz
  apply ContinuousLinearMap.inverse_eq
  · ext v
    change inverseChartDerivative (E := E) a (basisInverseChart e a z)
      (e.equivFunL.symm (e.equivFunL (chartReadout (E := E) a (basisInverseChart e a z) v))) = v
    rw [e.equivFunL.symm_apply_apply, inverseChartDerivative_chartReadout a _ hp v]
  · ext y
    change e.equivFunL (chartReadout (E := E) a (basisInverseChart e a z)
      (inverseChartDerivative (E := E) a (basisInverseChart e a z) (e.equivFunL.symm y))) = y
    rw [chartReadout_inverseChartDerivative a _ hp, e.equivFunL.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Actual finite-basis coordinate fields equal the genuine pullback by the
actual basis inverse chart on its actual target. -/
theorem mpullback_basisInverseChart (e : Module.Basis ι ℝ E) (a : M)
    (W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) (z : ι → ℝ)
    (hz : z ∈ basisChartTarget e a) :
    mpullback (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) (basisInverseChart e a) W z =
      basisCoordinateField e a W z := by
  rw [mpullback_apply, mfderiv_basisInverseChart_inverse e a z hz]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual built-in manifold bracket transports to the actual finite
coordinate Lie bracket, with only genuine differentiable section germs. -/
theorem basisCoordinateField_mlieBracket (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (U W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hU : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (U q)) p)
    (hW : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (W q)) p) :
    basisCoordinateField e a (mlieBracket (𝓘(ℝ, E)) U W) (e.equivFunL ((chartAt E a) p)) =
      lieBracket ℝ (basisCoordinateField e a U) (basisCoordinateField e a W)
        (e.equivFunL ((chartAt E a) p)) := by
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have hinv : basisInverseChart e a (e.equivFunL ((chartAt E a) p)) = p := by
    simp only [basisInverseChart, Function.comp_apply, e.equivFunL.symm_apply_apply,
      (chartAt E a).left_inv hp]
  have hU' : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (U q)) (basisInverseChart e a (e.equivFunL ((chartAt E a) p))) := by
    rw [hinv]
    exact hU
  have hW' : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (W q)) (basisInverseChart e a (e.equivFunL ((chartAt E a) p))) := by
    rw [hinv]
    exact hW
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  let : IsManifold (𝓘(ℝ, E)) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) h2
  have hb := mpullback_mlieBracket (I := 𝓘(ℝ, ι → ℝ)) (I' := 𝓘(ℝ, E))
    (f := basisInverseChart e a) (V := U) (W := W) (x₀ := e.equivFunL ((chartAt E a) p))
    (n := ∞) hU' hW' (contMDiffAt_basisInverseChart e a _ hz) h2
  have hUeq : mpullback (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) (basisInverseChart e a) U =ᶠ[𝓝 (e.equivFunL ((chartAt E a) p))]
      basisCoordinateField e a U := by
    filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with z hz
    exact mpullback_basisInverseChart e a U z hz
  have hWeq : mpullback (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) (basisInverseChart e a) W =ᶠ[𝓝 (e.equivFunL ((chartAt E a) p))]
      basisCoordinateField e a W := by
    filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with z hz
    exact mpullback_basisInverseChart e a W z hz
  calc
    _ = mpullback (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) (basisInverseChart e a)
        (mlieBracket (𝓘(ℝ, E)) U W) (e.equivFunL ((chartAt E a) p)) :=
      (mpullback_basisInverseChart e a _ _ hz).symm
    _ = _ := hb
    _ = mlieBracket (𝓘(ℝ, ι → ℝ)) (basisCoordinateField e a U) (basisCoordinateField e a W)
        (e.equivFunL ((chartAt E a) p)) :=
      hUeq.mlieBracket_vectorField_eq (I := 𝓘(ℝ, ι → ℝ)) hWeq
    _ = _ := by
      have hs := congrArg (fun F => F (e.equivFunL ((chartAt E a) p)))
        (mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := ι → ℝ)
          (V := basisCoordinateField e a U) (W := basisCoordinateField e a W) (s := Set.univ))
      simpa only [mlieBracketWithin_univ, lieBracketWithin_univ] using hs

set_option backward.isDefEq.respectTransparency false in
/-- Actual scalar directional transport through the genuine finite basis
and actual inverse chart, proved by the true manifold chain rule. -/
theorem basisCoordinateFunction_fderiv_apply (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (f : M → ℝ)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ)) f p) (v : E) :
    fderiv ℝ (basisCoordinateFunction e a f) (e.equivFunL ((chartAt E a) p))
      (basisReadout e a p v) = (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) f p : E →L[ℝ] ℝ) v := by
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have hinv : basisInverseChart e a (e.equivFunL ((chartAt E a) p)) = p := by
    simp only [basisInverseChart, Function.comp_apply, e.equivFunL.symm_apply_apply,
      (chartAt E a).left_inv hp]
  have hf' : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ)) f
      (basisInverseChart e a (e.equivFunL ((chartAt E a) p))) := by
    rw [hinv]
    exact hf
  have hi := (contMDiffAt_basisInverseChart e a _ hz).mdifferentiableAt (by simp)
  have hD : (mfderiv (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) (basisInverseChart e a)
      (e.equivFunL ((chartAt E a) p)) : (ι → ℝ) →L[ℝ] E) =
      (inverseChartDerivative (E := E) a p).comp e.equivFunL.symm.toContinuousLinearMap := by
    simpa only [hinv] using mfderiv_basisInverseChart e a _ hz
  have h := mfderiv_comp (E := ι → ℝ) (E' := E) (E'' := ℝ)
    (I := 𝓘(ℝ, ι → ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ))
    (e.equivFunL ((chartAt E a) p)) hf' hi
  rw [hinv, hD] at h
  have hderiv : fderiv ℝ (basisCoordinateFunction e a f) (e.equivFunL ((chartAt E a) p)) =
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) f p : E →L[ℝ] ℝ).comp
        ((inverseChartDerivative (E := E) a p).comp e.equivFunL.symm.toContinuousLinearMap) := by
    simpa only [basisCoordinateFunction, mfderiv_eq_fderiv] using! h
  rw [hderiv]
  change (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) f p : E →L[ℝ] ℝ)
    (inverseChartDerivative (E := E) a p
      (e.equivFunL.symm (e.equivFunL (chartReadout (E := E) a p v)))) = _
  rw [e.equivFunL.symm_apply_apply, inverseChartDerivative_chartReadout a p hp v]

end NumStability.Geometry.Manifold.BasisChartDifferentialTransport
