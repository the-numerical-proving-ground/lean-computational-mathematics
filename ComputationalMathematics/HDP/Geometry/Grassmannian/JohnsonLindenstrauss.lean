import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionLaw
import ComputationalMathematics.HDP.Matrix.Projection.JohnsonLindenstrauss
import Mathlib.Tactic

/-!
# Johnson–Lindenstrauss for uniform real subspace realizations

Universal constants give simultaneous distortion bounds for every fixed finite
point set under an invariant random orthogonal projection. The scaling is the
actual ambient sqrt(n/m) projection, with all positive distortion parameters.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.RealSubspace
open MeasureTheory ProbabilityTheory
open NumStability.RealProjection NumStability.HDP.Matrix.Projection

/-- The Borel σ-algebra on subspaces of `Euclidean n` for the projection topology. -/
local instance johnsonLindenstraussSubspaceBorelInstance (n : ℕ) : MeasurableSpace (Subspace n) := subspaceBorel n

/-- The simultaneous finite-set guarantee under a forward-rotation-invariant
law on actual fixed-dimensional subspaces. -/
theorem random_subspace_johnson_lindenstrauss :
    ∃ C c : ℝ,0<C ∧ 0<c ∧ ∀ (d m : ℕ),0<m → m≤d+1 →
      ∀ (ρ : Measure (Submodule ℝ (EuclideanSpace ℝ (Fin (d+1))))) [IsProbabilityMeasure ρ],
      (∀ U : RealOrthogonalGroup (d+1),Measure.map (rotateSubspace (d+1) U) ρ=ρ) →
      (∀ᵐ (E : Submodule ℝ (EuclideanSpace ℝ (Fin (d+1)))) ∂ρ,Module.finrank ℝ E=m) →
      ∀ (S : Finset (Euclidean (d+1))),S.Nonempty → ∀ ε : ℝ,0<ε →
      (C/ε^2)*Real.log (S.card:ℝ)≤(m:ℝ) →
        1-2*Real.exp (-(c*ε^2*(m:ℝ)))≤ρ.real
          {E | ∀ x∈S,∀ y∈S,
            (1-ε)*‖x-y‖≤‖Real.sqrt ((d+1:ℝ)/(m:ℝ)) • E.starProjection x-
              Real.sqrt ((d+1:ℝ)/(m:ℝ)) • E.starProjection y‖ ∧
            ‖Real.sqrt ((d+1:ℝ)/(m:ℝ)) • E.starProjection x-
              Real.sqrt ((d+1:ℝ)/(m:ℝ)) • E.starProjection y‖≤(1+ε)*‖x-y‖} := by
  classical
  obtain ⟨C,c,hC,hc,hJL⟩ := invariant_projection_johnson_lindenstrauss
  refine ⟨C,c,hC,hc,?_⟩
  intro d m hm hmn ρ _ hInv hDim S hS ε hε hdim
  let ν:=Measure.map (subspaceProjectionMatrix (d+1)) ρ
  let : IsProbabilityMeasure ν := ρ.isProbabilityMeasure_map
    (measurable_projectionMatrix_operatorBorel (d+1)).aemeasurable
  obtain ⟨hInvν,hSupportν⟩ := randomSubspace_projection_law (d+1) m ρ hInv hDim
  have h:=hJL d m hm hmn ν hInvν hSupportν S hS ε hε hdim
  let good : Set (Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :=
    {P | ∀ x∈S,∀ y∈S,
      (1-ε)*‖x-y‖≤‖scaledProjectionMap d m P x-scaledProjectionMap d m P y‖ ∧
      ‖scaledProjectionMap d m P x-scaledProjectionMap d m P y‖≤(1+ε)*‖x-y‖}
  have hGood : MeasurableSet good := by
    simp only [good,Set.ofPred_forall]
    apply S.measurableSet_biInter
    intro x hx
    apply S.measurableSet_biInter
    intro y hy
    exact (measurableSet_le measurable_const
      (continuous_scaledProjection_distance d m x y).measurable).inter
      (measurableSet_le (continuous_scaledProjection_distance d m x y).measurable measurable_const)
  change 1-2*Real.exp (-(c*ε^2*(m:ℝ)))≤ν.real good at h
  dsimp [ν] at h
  rw [map_measureReal_apply (measurable_projectionMatrix_operatorBorel (d+1)) hGood] at h
  simpa only [good,Set.preimage_ofPred_eq,scaledProjectionMap,LinearMap.smul_apply,
    subspaceProjectionMatrix_action] using h

/-- The full simultaneous Johnson–Lindenstrauss bound for every measurable
uniform Grassmann-valued realization on every probability space. -/
theorem johnsonLindenstrauss_of_uniformRandomSubspace :
    ∃ C c : ℝ,0<C ∧ 0<c ∧
      ∀ (n N : ℕ),0<n → 0<N →
      ∀ X : Finset (Euclidean n),X.card=N →
      ∀ ε : ℝ,0<ε →
      ∀ m : ℕ,0<m → m≤n → (C/ε^2)*Real.log (N:ℝ)≤(m:ℝ) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (E : Ω → Grassmannian n m),UniformRandomSubspace n m P E →
        1-2*Real.exp (-(c*ε^2*(m:ℝ)))≤P.real
          {ω | ∀ x∈X,∀ y∈X,
            (1-ε)*‖x-y‖≤‖scaledProjection n m (E ω) x-scaledProjection n m (E ω) y‖ ∧
            ‖scaledProjection n m (E ω) x-scaledProjection n m (E ω) y‖≤(1+ε)*‖x-y‖} := by
  classical
  obtain ⟨C,c,hC,hc,hJL⟩:=invariant_projection_johnson_lindenstrauss
  refine ⟨C,c,hC,hc,?_⟩
  intro n N hn hN X hX ε hε m hm hmn hdim Ω _ P _ E hUniform
  cases n with
  | zero => omega
  | succ d =>
    let G : Ω → Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
      fun ω=>subspaceProjectionMatrix (d+1) (E ω).val
    obtain ⟨hG,hInv,hSupport⟩:=uniformRandomSubspace_projectionMatrix_law (d+1) m P E hUniform
    let ν:=Measure.map G P
    let : IsProbabilityMeasure ν := P.isProbabilityMeasure_map hG.aemeasurable
    have hS : X.Nonempty := Finset.card_pos.mp (by rw [hX];exact hN)
    have hdim' : (C/ε^2)*Real.log (X.card:ℝ)≤(m:ℝ) := by simpa only [hX] using hdim
    have h:=hJL d m hm hmn ν hInv hSupport X hS ε hε hdim'
    let good : Set (Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :=
      {A | ∀ x∈X,∀ y∈X,
        (1-ε)*‖x-y‖≤‖scaledProjectionMap d m A x-scaledProjectionMap d m A y‖ ∧
        ‖scaledProjectionMap d m A x-scaledProjectionMap d m A y‖≤(1+ε)*‖x-y‖}
    have hGood : MeasurableSet good := by
      simp only [good,Set.ofPred_forall]
      apply X.measurableSet_biInter
      intro x hx
      apply X.measurableSet_biInter
      intro y hy
      exact (measurableSet_le measurable_const
        (continuous_scaledProjection_distance d m x y).measurable).inter
        (measurableSet_le (continuous_scaledProjection_distance d m x y).measurable measurable_const)
    change 1-2*Real.exp (-(c*ε^2*(m:ℝ)))≤ν.real good at h
    dsimp [ν] at h
    rw [map_measureReal_apply hG hGood] at h
    simpa only [good,Set.preimage_ofPred_eq,G,scaledProjectionMap,LinearMap.smul_apply,
      subspaceProjectionMatrix_action,scaledProjection,projectionOperator,
      smul_apply,Nat.cast_succ,Nat.cast_add,Nat.cast_one] using h

end NumStability.HDP.RealSubspace
end
