import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionMatrix
import Mathlib.Tactic

/-!
# Projection laws of uniform real subspaces

Actual fixed-dimensional random subspaces induce measurable laws on real
orthogonal projection matrices. Rotation invariance and rank support are
inherited from the subspace law and its intrinsic dimension.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.RealSubspace
open MeasureTheory ProbabilityTheory
open NumStability.RealProjection

/-- Subspaces of `ℝⁿ` carry the σ-algebra `subspaceBorel n`. -/
local instance projectionLawSubspaceBorelInstance (n : ℕ) : MeasurableSpace (Subspace n) := subspaceBorel n


/-- Every forward-rotation-invariant probability law on actual rank-m subspaces
has an invariant rank-m orthogonal projection-matrix law. -/
@[nolint unusedArguments]
lemma randomSubspace_projection_law (n m : ℕ)
    (ρ : Measure (Subspace n)) [IsProbabilityMeasure ρ]
    (hInv : ∀ U : NumStability.RealOrthogonalGroup n,Measure.map (rotateSubspace n U) ρ=ρ)
    (hDim : ∀ᵐ (E : Subspace n) ∂ρ,Module.finrank ℝ E=m) :
    (∀ U : NumStability.RealOrthogonalGroup n,Measure.map
      (fun A : Matrix (Fin n) (Fin n) ℝ=>
        (U : Matrix (Fin n) (Fin n) ℝ).transpose*A*(U : Matrix (Fin n) (Fin n) ℝ))
      (Measure.map (subspaceProjectionMatrix n) ρ)=Measure.map (subspaceProjectionMatrix n) ρ) ∧
    (∀ᵐ A ∂Measure.map (subspaceProjectionMatrix n) ρ,A.transpose=A ∧ A*A=A ∧ A.rank=m) := by
  constructor
  · intro U
    have hConj : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ=>
        (U : Matrix (Fin n) (Fin n) ℝ).transpose*A*(U : Matrix (Fin n) (Fin n) ℝ)) := by fun_prop
    rw [Measure.map_map hConj (measurable_projectionMatrix_operatorBorel n)]
    have hComp :
        (fun A : Matrix (Fin n) (Fin n) ℝ=>
          (U : Matrix (Fin n) (Fin n) ℝ).transpose*A*(U : Matrix (Fin n) (Fin n) ℝ)) ∘
          subspaceProjectionMatrix n=subspaceProjectionMatrix n ∘ rotateSubspace n U⁻¹ := by
      funext E
      exact (projectionMatrix_forwardInverseRotation n U E).symm
    rw [hComp,←Measure.map_map (measurable_projectionMatrix_operatorBorel n)
      (measurable_rotateSubspace n U⁻¹),hInv U⁻¹]
  · apply (ae_map_iff (measurable_projectionMatrix_operatorBorel n).aemeasurable
      (measurableSet_rank_projection n m)).mpr
    filter_upwards [hDim] with E hE
    exact ⟨subspaceProjectionMatrix_transpose n E,subspaceProjectionMatrix_idempotent n E,
      (subspaceProjectionMatrix_rank n E).trans hE⟩

/-- A uniform Grassmann-valued realization has a measurable conjugation-invariant
projection-matrix law supported on its actual rank. -/
@[nolint unusedArguments]
theorem uniformRandomSubspace_projectionMatrix_law {Ω : Type*} [MeasurableSpace Ω]
    (n m : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Ω → Grassmannian n m) (hUniform : UniformRandomSubspace n m P E) :
    Measurable (fun ω=>subspaceProjectionMatrix n (E ω).val) ∧
    (∀ U : NumStability.RealOrthogonalGroup n,
      Measure.map (fun A : Matrix (Fin n) (Fin n) ℝ=>
        (U : Matrix (Fin n) (Fin n) ℝ).transpose*A*(U : Matrix (Fin n) (Fin n) ℝ))
        (Measure.map (fun ω=>subspaceProjectionMatrix n (E ω).val) P)=
        Measure.map (fun ω=>subspaceProjectionMatrix n (E ω).val) P) ∧
    (∀ᵐ A ∂Measure.map (fun ω=>subspaceProjectionMatrix n (E ω).val) P,
      A.transpose=A ∧ A*A=A ∧ A.rank=m) := by
  classical
  let G : Ω → Matrix (Fin n) (Fin n) ℝ :=fun ω=>subspaceProjectionMatrix n (E ω).val
  have hE:=hUniform.1
  change @Measurable Ω (Grassmannian n m) inferInstance (grassmannBorel n m) E at hE
  rw [grassmannBorel] at hE
  have hF : Measurable (fun ω=>(E ω).val) := measurable_comap_iff.mp hE
  have hG : Measurable G := (measurable_projectionMatrix_operatorBorel n).comp hF
  refine ⟨hG,?_,?_⟩
  · intro U
    let conjU : Matrix (Fin n) (Fin n) ℝ→Matrix (Fin n) (Fin n) ℝ :=
      fun A=>(U : Matrix (Fin n) (Fin n) ℝ).transpose*A*(U : Matrix (Fin n) (Fin n) ℝ)
    have hConj : Measurable conjU := by dsimp [conjU]; fun_prop
    apply Measure.ext
    intro B hB
    let A : Set (Subspace n):=(subspaceProjectionMatrix n)⁻¹'B
    have hA : @MeasurableSet (Subspace n) (subspaceBorel n) A :=
      hB.preimage (measurable_projectionMatrix_operatorBorel n)
    have hSource:=hUniform.2 U⁻¹ A hA
    change P {ω | G ω∈B}=
      P {ω | subspaceProjectionMatrix n (rotateSubspace n U⁻¹ (E ω).val)∈B} at hSource
    have hCov (ω : Ω) : subspaceProjectionMatrix n (rotateSubspace n U⁻¹ (E ω).val)=conjU (G ω) :=
      projectionMatrix_forwardInverseRotation n U (E ω).val
    simp_rw [hCov] at hSource
    change (Measure.map conjU (Measure.map G P)) B=(Measure.map G P) B
    rw [Measure.map_apply hConj hB,Measure.map_apply hG (hB.preimage hConj),Measure.map_apply hG hB]
    exact hSource.symm
  · apply (ae_map_iff hG.aemeasurable (measurableSet_rank_projection n m)).mpr
    filter_upwards [] with ω
    exact ⟨subspaceProjectionMatrix_transpose n (E ω).val,
      subspaceProjectionMatrix_idempotent n (E ω).val,
      (subspaceProjectionMatrix_rank n (E ω).val).trans (E ω).property⟩

end NumStability.HDP.RealSubspace
end
