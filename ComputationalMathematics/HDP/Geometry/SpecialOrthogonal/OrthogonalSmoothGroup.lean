import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothInclusion
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Smooth group operations on the actual orthogonal groups

Smoothness into the actual chosen O(n) and SO(n)
atlases is equivalent to smoothness of the actual matrix inclusion composite.
Their existing multiplication and inverse are then smooth, giving explicitly
named LieGroup structures without registering global instances. All natural
dimensions are retained. No chart is reselected and no new group operation is
introduced.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothGroup
open OrthogonalLinearization OrthogonalConstraintCalculus OrthogonalFixedSkew
  OrthogonalSmoothInclusion

/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The chosen charts of the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.isManifold n
/-- The chosen charts of the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

section Source
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

/-- The actual chosen target charts can be read out from ambient matrix
coordinates, so smoothness of the inclusion composite is sufficient. -/
theorem contMDiff_orthogonal_iff {n : ℕ}
    (f : M → Matrix.orthogonalGroup (Fin n) ℝ) :
    ContMDiff I (𝓘(ℝ, Skew n)) ∞ f ↔
      ContMDiff I (𝓘(ℝ, Mat n)) ∞ (fun x => (f x : Mat n)) := by
  constructor
  · intro hf
    exact (contMDiff_orthogonal_val n).comp hf
  · intro hf x
    rw [contMDiffAt_iff_target]
    have hc : Continuous f := continuous_induced_rng.mpr hf.continuous
    refine ⟨hc.continuousAt, ?_⟩
    have hr := (contDiff_ambientReadout (f x)).contMDiff.comp hf
    have heq : (extChartAt (𝓘(ℝ, Skew n)) (f x) ∘ f) =
        ambientReadout (f x) ∘ (fun y => (f y : Mat n)) := by
      funext y
      change chartAt (Skew n) (f x) (f y) = ambientReadout (f x) (f y : Mat n)
      exact (congrFun (ambientReadout_comp_orthogonal_val (f x)) (f y)).symm
    rw [heq]
    exact hr x

/-- The same target-chart readout criterion holds on the actual transported SO
atlas and its existing matrix subtype carrier. -/
theorem contMDiff_special_iff {n : ℕ} (f : M → Frobenius.SpecialOrthogonal n) :
    ContMDiff I (𝓘(ℝ, Skew n)) ∞ f ↔
      ContMDiff I (𝓘(ℝ, Mat n)) ∞ (fun x => (f x : Mat n)) := by
  constructor
  · intro hf
    exact (contMDiff_special_val n).comp hf
  · intro hf x
    rw [contMDiffAt_iff_target]
    have hc : Continuous f := continuous_induced_rng.mpr hf.continuous
    refine ⟨hc.continuousAt, ?_⟩
    have hr := (contDiff_ambientReadout (Frobenius.toO n (f x))).contMDiff.comp hf
    have heq : (extChartAt (𝓘(ℝ, Skew n)) (f x) ∘ f) =
        ambientReadout (Frobenius.toO n (f x)) ∘ (fun y => (f y : Mat n)) := by
      funext y
      change chartAt (Skew n) (f x) (f y) =
        ambientReadout (Frobenius.toO n (f x)) (f y : Mat n)
      exact (congrFun (ambientReadout_comp_special_val (f x)) (f y)).symm
    rw [heq]
    exact hr x

/-- Matrix multiplication is smooth for matrix-valued maps from any real
charted source; this uses the existing Frobenius normed algebra. -/
theorem contMDiff_matrix_mul {n : ℕ} {f g : M → Mat n}
    (hf : ContMDiff I (𝓘(ℝ, Mat n)) ∞ f)
    (hg : ContMDiff I (𝓘(ℝ, Mat n)) ∞ g) :
    ContMDiff I (𝓘(ℝ, Mat n)) ∞ (fun x => f x * g x) := by
  have hm : ContMDiff ((𝓘(ℝ, Mat n)).prod (𝓘(ℝ, Mat n))) (𝓘(ℝ, Mat n)) ∞
      (fun p : Mat n × Mat n => p.1 * p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff
  exact hm.comp (hf.prodMk hg)
end Source

/-- Smoothness of the existing orthogonal multiplication in the chosen atlas. -/
theorem orthogonal_contMDiff_mul (n : ℕ) :
    ContMDiff ((𝓘(ℝ, Skew n)).prod (𝓘(ℝ, Skew n))) (𝓘(ℝ, Skew n)) ∞
      (fun p : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
        p.1 * p.2) := by
  apply (contMDiff_orthogonal_iff _).mpr
  change ContMDiff _ (𝓘(ℝ, Mat n)) ∞
    (fun p : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ =>
      (p.1 : Mat n) * (p.2 : Mat n))
  exact contMDiff_matrix_mul
    ((contMDiff_orthogonal_val n).comp contMDiff_fst)
    ((contMDiff_orthogonal_val n).comp contMDiff_snd)

/-- The existing orthogonal inverse is transpose, hence smooth. -/
theorem orthogonal_contMDiff_inv (n : ℕ) :
    ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) ∞
      (fun A : Matrix.orthogonalGroup (Fin n) ℝ => A⁻¹) := by
  apply (contMDiff_orthogonal_iff _).mpr
  change ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞
    (fun A : Matrix.orthogonalGroup (Fin n) ℝ => (A : Mat n).transpose)
  exact (transposeCLM n).contDiff.contMDiff.comp (contMDiff_orthogonal_val n)

theorem special_contMDiff_mul (n : ℕ) :
    ContMDiff ((𝓘(ℝ, Skew n)).prod (𝓘(ℝ, Skew n))) (𝓘(ℝ, Skew n)) ∞
      (fun p : Frobenius.SpecialOrthogonal n × Frobenius.SpecialOrthogonal n => p.1 * p.2) := by
  apply (contMDiff_special_iff _).mpr
  change ContMDiff _ (𝓘(ℝ, Mat n)) ∞
    (fun p : Frobenius.SpecialOrthogonal n × Frobenius.SpecialOrthogonal n =>
      (p.1 : Mat n) * (p.2 : Mat n))
  exact contMDiff_matrix_mul
    ((contMDiff_special_val n).comp contMDiff_fst)
    ((contMDiff_special_val n).comp contMDiff_snd)

theorem special_contMDiff_inv (n : ℕ) :
    ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Skew n)) ∞
      (fun A : Frobenius.SpecialOrthogonal n => A⁻¹) := by
  apply (contMDiff_special_iff _).mpr
  change ContMDiff (𝓘(ℝ, Skew n)) (𝓘(ℝ, Mat n)) ∞
    (fun A : Frobenius.SpecialOrthogonal n => (A : Mat n).transpose)
  exact (transposeCLM n).contDiff.contMDiff.comp (contMDiff_special_val n)

/-- Named smooth multiplication structure; no global instance is registered. -/
theorem orthogonalContMDiffMul (n : ℕ) :
    letI := OrthogonalSmoothAtlas.chosenChartedSpace n
    ContMDiffMul (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) where
  toIsManifold := OrthogonalSmoothAtlas.isManifold n
  contMDiff_mul := orthogonal_contMDiff_mul n

theorem specialContMDiffMul (n : ℕ) :
    letI := SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
    ContMDiffMul (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) where
  toIsManifold := SpecialOrthogonalSmoothAtlas.isManifold n
  contMDiff_mul := special_contMDiff_mul n

/-- The actual orthogonal group with its explicitly named chosen smooth atlas. -/
theorem orthogonalLieGroup (n : ℕ) :
    letI := OrthogonalSmoothAtlas.chosenChartedSpace n
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) where
  toContMDiffMul := orthogonalContMDiffMul n
  contMDiff_inv := orthogonal_contMDiff_inv n

/-- The existing special orthogonal group with its transported smooth atlas. -/
theorem specialLieGroup (n : ℕ) :
    letI := SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) where
  toContMDiffMul := specialContMDiffMul n
  contMDiff_inv := special_contMDiff_inv n

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothGroup
