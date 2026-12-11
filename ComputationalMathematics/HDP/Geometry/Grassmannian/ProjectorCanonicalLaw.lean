import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs
import ComputationalMathematics.HDP.Matrix.Projection.HaarLawUniqueness
import Mathlib.Probability.HasLaw
import Mathlib.Tactic

/-!
# Canonical full laws and invariant projector realizations

The recalled Borel-event invariance predicate is exactly measurability plus
the canonical orthogonal-Haar projection law. All natural dimensions and
ranks are included, with no preferred realization or moment assumptions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Matrix.Projection
namespace NumStability.HDP.ProjectorMatrixGrassmannian.CanonicalLaw
/-- The Grassmannian carries the σ-algebra `grassmannBorel n m`. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

private lemma projectorMatrixBorel_eq (n : ℕ) :
    NumStability.HDP.ProjectorMatrixGrassmannian.matrixBorel n =
      (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ)) :=
  (BorelSpace.measurable_eq :
    (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ)) =
      borel (Matrix (Fin n) (Fin n) ℝ)).symm

private lemma measurable_projectorObservation {Ω : Type*} [MeasurableSpace Ω]
    {n m : ℕ} (E : Ω → Grassmannian n m) (hE : Measurable E) :
    Measurable (fun ω => (E ω).val) := by
  change @Measurable Ω (Grassmannian n m) inferInstance (grassmannBorel n m) E at hE
  rw [grassmannBorel, matrixBorel, ← BorelSpace.measurable_eq] at hE
  exact measurable_comap_iff.mp hE

/-- Every measurable invariant projector realization has the actual canonical
full Haar law; no Gaussian-frame construction is required. -/
theorem hasLaw_canonical_of_uniformRandomProjector {Ω : Type*} [MeasurableSpace Ω]
    (n m : ℕ) (hmn : m ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Grassmannian n m) (hUniform : UniformRandomProjector n m μ E) :
    HasLaw (fun ω => (E ω).val)
      (haarProjectionLaw (firstCoordinates n m hmn)) μ := by
  classical
  let G : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => (E ω).val
  have hG : Measurable G := measurable_projectorObservation E hUniform.1
  let ν := Measure.map G μ
  let : IsProbabilityMeasure ν := inferInstance
  have hInv : ∀ U : RealOrthogonalGroup n, Measure.map
      (fun P : Matrix (Fin n) (Fin n) ℝ =>
        (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U) ν = ν := by
    intro U
    let conjU : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun P => (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U
    have hConj : Measurable conjU := by dsimp [conjU]; fun_prop
    apply Measure.ext
    intro B hB
    have hB' : @MeasurableSet (Matrix (Fin n) (Fin n) ℝ)
        (NumStability.HDP.ProjectorMatrixGrassmannian.matrixBorel n) B := by
      exact (projectorMatrixBorel_eq n).symm ▸ hB
    have hQ : NumStability.HDP.ProjectorMatrixGrassmannian.IsOrthogonal n ((U⁻¹ : RealOrthogonalGroup n) : Matrix (Fin n) (Fin n) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (U⁻¹).property
    have hSource := hUniform.2 ((U⁻¹ : RealOrthogonalGroup n) : Matrix (Fin n) (Fin n) ℝ) hQ B hB'
    have hCov (ω : Ω) : conjugate n ((U⁻¹ : RealOrthogonalGroup n) : Matrix (Fin n) (Fin n) ℝ) (E ω).val = conjU (G ω) := by
      change (U : Matrix (Fin n) (Fin n) ℝ).transpose * (E ω).val *
        (U : Matrix (Fin n) (Fin n) ℝ).transpose.transpose = _
      rw [Matrix.transpose_transpose]
    simp_rw [hCov] at hSource
    change (Measure.map conjU (Measure.map G μ)) B = (Measure.map G μ) B
    rw [Measure.map_apply hConj hB, Measure.map_apply hG (hB.preimage hConj), Measure.map_apply hG hB]
    exact hSource.symm
  have hSupport : ∀ᵐ P ∂ν, P.transpose = P ∧ P * P = P ∧ P.rank = m := by
    apply (ae_map_iff hG.aemeasurable (measurableSet_rank_projection n m)).mpr
    filter_upwards [] with ω
    refine ⟨(E ω).property.1, (E ω).property.2.1, ?_⟩
    have ht := (E ω).property.2.2
    rw [symmetric_idempotent_trace_eq_rank (E ω).val (E ω).property.1 (E ω).property.2.1] at ht
    exact_mod_cast ht
  have hEq : ν = haarProjectionLaw (firstCoordinates n m hmn) :=
    invariant_projectionLaw_eq_haar _ ν hInv (by simpa only [firstCoordinates_card] using hSupport)
  exact ⟨hG.aemeasurable, hEq⟩


/-- Every measurable realization of the full canonical law satisfies the
rotation invariance on Borel events. -/
@[nolint unusedArguments]
theorem uniformRandomProjector_of_hasLaw_canonical {Ω : Type*} [MeasurableSpace Ω]
    (n m : ℕ) (hmn : m ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Grassmannian n m) (hE : Measurable E)
    (hLaw : HasLaw (fun ω => (E ω).val)
      (haarProjectionLaw (firstCoordinates n m hmn)) μ) :
    UniformRandomProjector n m μ E := by
  classical
  let G : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => (E ω).val
  have hG : Measurable G := measurable_projectorObservation E hE
  refine ⟨hE, ?_⟩
  intro Q hQ B hB'
  let U : RealOrthogonalGroup n :=
    ⟨Q, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hQ⟩
  have hB : MeasurableSet B :=
    (congrArg (fun M : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) =>
      @MeasurableSet (Matrix (Fin n) (Fin n) ℝ) M B) (projectorMatrixBorel_eq n)).mp hB'
  have hConj : Measurable (NumStability.HDP.ProjectorMatrixGrassmannian.conjugate n Q) := by
    change Measurable (fun P : Matrix (Fin n) (Fin n) ℝ => Q * P * Q.transpose)
    fun_prop
  have hInvHaar : Measure.map (NumStability.HDP.ProjectorMatrixGrassmannian.conjugate n Q)
      (haarProjectionLaw (firstCoordinates n m hmn)) =
        haarProjectionLaw (firstCoordinates n m hmn) := by
    have h := haarProjectionLaw_invariant (firstCoordinates n m hmn) U⁻¹
    change Measure.map (fun P : Matrix (Fin n) (Fin n) ℝ =>
      Q.transpose.transpose * P * Q.transpose)
      (haarProjectionLaw (firstCoordinates n m hmn)) = _ at h
    simpa only [Matrix.transpose_transpose, NumStability.HDP.ProjectorMatrixGrassmannian.conjugate] using! h
  have hInv : Measure.map (NumStability.HDP.ProjectorMatrixGrassmannian.conjugate n Q) (Measure.map G μ) = Measure.map G μ := by
    rw [hLaw.map_eq, hInvHaar]
  calc
    μ {ω | (E ω).val ∈ B} = (Measure.map G μ) B := (Measure.map_apply hG hB).symm
    _ = (Measure.map (NumStability.HDP.ProjectorMatrixGrassmannian.conjugate n Q) (Measure.map G μ)) B :=
      (congrArg (fun η : Measure (Matrix (Fin n) (Fin n) ℝ) => η B) hInv).symm
    _ = μ {ω | NumStability.HDP.ProjectorMatrixGrassmannian.conjugate n Q (E ω).val ∈ B} := by
      rw [Measure.map_apply hConj hB, Measure.map_apply hG (hB.preimage hConj)]
      rfl

/-- Exact equivalence of the recalled invariant-law predicate and full canonical
Haar law for measurable projector-valued realizations, including n=0. -/
theorem uniformRandomProjector_iff_hasLaw_canonical {Ω : Type*} [MeasurableSpace Ω]
    (n m : ℕ) (hmn : m ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Grassmannian n m) :
    UniformRandomProjector n m μ E ↔ Measurable E ∧
      HasLaw (fun ω => (E ω).val) (haarProjectionLaw (firstCoordinates n m hmn)) μ := by
  constructor
  · intro h
    exact ⟨h.1, hasLaw_canonical_of_uniformRandomProjector n m hmn μ E h⟩
  · rintro ⟨hE, hLaw⟩
    exact uniformRandomProjector_of_hasLaw_canonical n m hmn μ E hE hLaw

end NumStability.HDP.ProjectorMatrixGrassmannian.CanonicalLaw
