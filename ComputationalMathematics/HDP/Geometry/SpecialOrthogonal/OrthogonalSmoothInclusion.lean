import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalSmoothAtlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Smooth actual orthogonal and special orthogonal inclusions

The actual inclusions into the Frobenius matrix
space are smooth and have injective manifold derivatives. Every chart formula
uses the retained selectedData, including the actual transported SO atlas.
No selected-coordinate derivative is identified with K ↦ AK.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothInclusion
open OrthogonalLinearization SymmetricConstraintCalculus OrthogonalLocalFiber
  OrthogonalFixedSkew

/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The charted-space structure on the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.isManifold n
/-- The charted-space structure on the special orthogonal group, modelled on skew-symmetric
matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- The matrix-valued inverse of the very selected orthogonal chart is smooth
on its actual target. Its outside-target fallback is not used. -/
theorem contDiffOn_inverse_coordinates {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    ContDiffOn ℝ ∞
      (fun K : Skew n => ((OrthogonalSmoothAtlas.selectedData A).chart.symm K : Mat n))
      (OrthogonalSmoothAtlas.selectedData A).chart.target := by
  let D := OrthogonalSmoothAtlas.selectedData A
  let e := skewKernelContinuousEquiv (A : Mat n) A.property
  let slice : Skew n → Sym n × (derivative (A : Mat n)).ker :=
    fun K => (symmetricConstraint (A : Mat n), e K)
  have hs : ContDiff ℝ ∞ slice := contDiff_const.prodMk e.contDiff
  have ht : Set.MapsTo slice D.chart.target D.ambient.target := by
    intro K hK
    rwa [D.target_eq] at hK
  have hi := (D.smooth_inverse.of_le (show (∞ : WithTop ℕ∞) ≤ ω from le_top)).comp
    hs.contDiffOn ht
  exact hi.congr (fun K hK => D.inverse_eq K hK)

/-- Smoothness of the actual matrix inclusion in the chosen orthogonal atlas. -/
theorem contMDiff_orthogonal_val (n : ℕ) :
    letI := OrthogonalSmoothAtlas.chosenChartedSpace n
    ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞
      (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) := by
  intro A
  rw [contMDiffAt_iff_source]
  let D := OrthogonalSmoothAtlas.selectedData A
  have hAt : D.chart A ∈ D.chart.target := D.chart.map_source D.base_mem
  have hh := (contDiffOn_inverse_coordinates A).contDiffAt (D.chart.open_target.mem_nhds hAt)
  have hh' := hh.contMDiffAt.contMDiffWithinAt (s := Set.univ)
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, Set.range_id] using! hh'

/-- The globally smooth ambient readout associated with the same selected chart. -/
def ambientReadout {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) : Mat n → Skew n :=
  fun X => (skewKernelContinuousEquiv (A : Mat n) A.property).symm
    ((OrthogonalSmoothAtlas.selectedData A).ambient X).2

theorem contDiff_ambientReadout {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    ContDiff ℝ ∞ (ambientReadout A) :=
  (skewKernelContinuousEquiv (A : Mat n) A.property).symm.contDiff.comp
    ((OrthogonalSmoothAtlas.selectedData A).smooth_ambient.of_le le_top).snd

theorem ambientReadout_comp_orthogonal_val {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    ambientReadout A ∘ (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) =
      chartAt (Skew n) A := by
  funext B
  exact ((OrthogonalSmoothAtlas.selectedData A).forward_eq B).symm

/-- An actual smooth ambient readout recovering a chart makes the inclusion's
manifold derivative injective. No tangent-space identification is assumed. -/
theorem mfderiv_injective_of_chart_readout {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Skew n) M] [IsManifold (𝓘(ℝ, Skew n)) ∞ M]
    (f : M → Mat n) (hf : ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞ f)
    (A : M) (r : Mat n → Skew n) (hr : ContDiff ℝ ∞ r)
    (heq : r ∘ f = chartAt (Skew n) A) :
    Function.Injective (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) f A) := by
  have hchart := (mdifferentiable_chart (I := 𝓘(ℝ, Skew n)) A).mfderiv_injective
    (mem_chart_source (Skew n) A)
  have hd : mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) (chartAt (Skew n) A) A =
      (mfderiv (𝓘(ℝ, Mat n)) (𝓘(ℝ, Skew n)) r (f A)).comp
        (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) f A) := by
    rw [← heq]
    exact mfderiv_comp A (hr.contMDiff.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
  intro v w hvw
  apply hchart
  rw [hd]
  change mfderiv (𝓘(ℝ, Mat n)) (𝓘(ℝ, Skew n)) r (f A)
      (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) f A v) = _
  rw [hvw]
  rfl

theorem orthogonal_mfderiv_val_injective {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Function.Injective (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n) A) :=
  mfderiv_injective_of_chart_readout _ (contMDiff_orthogonal_val n) A (ambientReadout A)
    (contDiff_ambientReadout A) (ambientReadout_comp_orthogonal_val A)

/-- The retained homeomorphism is smooth for the atlas transported through that
very homeomorphism, by cancellation of its actual inverse-chart formula. -/
theorem contMDiff_soHomeomorph (n : ℕ) :
    ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) ∞
      (SpecialOrthogonalSmoothAtlas.soHomeomorph n) := by
  intro A
  rw [contMDiffAt_iff_source]
  let h := SpecialOrthogonalSmoothAtlas.soHomeomorph n
  have hc : chartAt (Skew n) A =
      h.transOpenPartialHomeomorph (chartAt (Skew n) (h A)) := rfl
  have hh := contMDiffWithinAt_extChartAt_symm_range_self
    (I := 𝓘(ℝ, Skew n)) (n := ∞) (h A)
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, hc,
    Homeomorph.transOpenPartialHomeomorph_apply,
    Homeomorph.transOpenPartialHomeomorph_symm_apply, Function.comp_def,
    Homeomorph.apply_symm_apply] using! hh

/-- Smoothness of the actual existing SO matrix inclusion, with no change of
carrier, norm, or topology. -/
theorem contMDiff_special_val (n : ℕ) :
    letI := SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
    ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞
      (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) := by
  have hh := (contMDiff_orthogonal_val n).comp
    (contMDiff_subtype_val.comp (contMDiff_soHomeomorph n))
  exact hh

theorem ambientReadout_comp_special_val {n : ℕ} (A : Frobenius.SpecialOrthogonal n) :
    ambientReadout (Frobenius.toO n A) ∘
        (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) = chartAt (Skew n) A := by
  funext B
  change ambientReadout (Frobenius.toO n A) B.val =
    (OrthogonalSmoothAtlas.selectedData (Frobenius.toO n A)).chart (Frobenius.toO n B)
  exact ((OrthogonalSmoothAtlas.selectedData (Frobenius.toO n A)).forward_eq
    (Frobenius.toO n B)).symm

theorem special_mfderiv_val_injective {n : ℕ} (A : Frobenius.SpecialOrthogonal n) :
    Function.Injective (mfderiv (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n))
      (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n) A) :=
  mfderiv_injective_of_chart_readout _ (contMDiff_special_val n) A
    (ambientReadout (Frobenius.toO n A)) (contDiff_ambientReadout (Frobenius.toO n A))
    (ambientReadout_comp_special_val A)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothInclusion
