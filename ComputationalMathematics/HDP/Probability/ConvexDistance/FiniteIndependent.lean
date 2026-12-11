import ComputationalMathematics.HDP.Probability.ConvexDistance.FiniteCube
import ComputationalMathematics.HDP.Probability.ConvexDistance.FiniteLaw
import ComputationalMathematics.HDP.Probability.ConvexDistance.Geometry
import ComputationalMathematics.HDP.Probability.ConvexDistance.ProductWeights
import ComputationalMathematics.HDP.Scalar.Median
import ComputationalMathematics.HDP.Scalar.SubGaussian.OneSidedTails
import ComputationalMathematics.HDP.Scalar.SubGaussianCentering
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# Centered concentration for independent finite-valued coordinates

A single positive constant bounds the centered intrinsic psi-two norm for actual independent finite-valued realizations and intrinsic convex Lipschitz observables.
-/

noncomputable section

namespace NumStability.HDP.Probability.ConvexDistance.FiniteIndependent

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators NNReal
open NumStability.HDP.Probability.ConvexDistance.Geometry NumStability.HDP.Probability.ConvexDistance.ProductWeights NumStability.HDP.Probability.ConvexDistance.FiniteCube
open NumStability.HDP.Scalar.SubGaussian

/-- A universal centered ψ₂ estimate for actual independent finite-valued
    random variables. Neither a median nor integrability is assumed. -/
theorem finite_independent_centered_psiTwo_uniform :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        {α : Type*} [Fintype α] [DecidableEq α]
        [MeasurableSpace α] [MeasurableSingletonClass α]
        {n : ℕ} (X : Fin n → Ω → α),
        (∀ i, Measurable (X i)) → iIndepFun X μ →
        ∀ (e : α → ℝ), Function.Injective e → (∀ a, |e a| ≤ 1) →
        ∀ {D : Set (E n)} {f : E n → ℝ} {L : ℝ≥0},
        ConvexOn ℝ D f → LipschitzOnWith L f D →
        (∀ x : Fin n → α, point (realTuple e x) ∈ D) → 0 < (L : ℝ) →
        Integrable (fun ω => observable e f (fun i => X i ω)) μ ∧
          PsiTwoNorm μ
            (fun ω => observable e f (fun i => X i ω) -
              ∫ η, observable e f (fun i => X i η) ∂μ) ≤
            ENNReal.ofReal (C * (L : ℝ)) := by
  obtain ⟨C, hC, hScalar⟩ :=
    NumStability.HDP.Scalar.SubGaussian.OneSidedTails.one_sided_tails_centered_psiTwo_uniform
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ α _ _ _ _ n X hX hind e he heBound D f L hf hLip hDomain hL
  let Z : Ω → ℝ := fun ω => observable e f (fun i => X i ω)
  have hTuple : Measurable (fun ω i => X i ω) := Measurable.of_eval hX
  have hObs : Measurable (observable e f : (Fin n → α) → ℝ) :=
    measurable_of_finite _
  have hZ : Measurable Z := hObs.comp hTuple
  obtain ⟨m, hmedLow, hmedHigh⟩ :=
    NumStability.HDP.Scalar.exists_median_of_measurable μ hZ
  let w : Fin n → α → ℝ := NumStability.HDP.Probability.ConvexDistance.FiniteLaw.coordinateWeight μ X
  have hw : ∀ i a, 0 ≤ w i a := NumStability.HDP.Probability.ConvexDistance.FiniteLaw.coordinateWeight_nonneg μ X
  have hw1 : ∀ i, (∑ a, w i a) = 1 :=
    NumStability.HDP.Probability.ConvexDistance.FiniteLaw.coordinateWeight_sum μ X hX
  have hsubProb : ∀ s : ℝ, μ.real {ω | Z ω ≤ s} =
      mass (productWeight w) (sublevel (observable e f) s) := by
    intro s
    have h := NumStability.HDP.Probability.ConvexDistance.FiniteLaw.joint_finset_probability μ X hX hind
      (sublevel (observable e f) s)
    simpa only [sublevel, Finset.mem_filter, Finset.mem_univ, true_and, Z] using h
  have hsupProb : ∀ s : ℝ, μ.real {ω | s ≤ Z ω} =
      mass (productWeight w) (superlevel (observable e f) s) := by
    intro s
    have h := NumStability.HDP.Probability.ConvexDistance.FiniteLaw.joint_finset_probability μ X hX hind
      (superlevel (observable e f) s)
    simpa only [superlevel, Finset.mem_filter, Finset.mem_univ, true_and, Z] using h
  have hmedLowMass : (1 / 2 : ℝ) ≤
      mass (productWeight w) (sublevel (observable e f) m) := by
    rw [← hsubProb m]
    exact hmedLow
  have hmedHighMass : (1 / 2 : ℝ) ≤
      mass (productWeight w) (superlevel (observable e f) m) := by
    rw [← hsupProb m]
    exact hmedHigh
  have htails : ∀ t : ℝ, 0 < t →
      μ.real {ω | m + t ≤ Z ω} ≤
          2 * Real.exp (-(t ^ 2 / (16 * (L : ℝ) ^ 2))) ∧
        μ.real {ω | Z ω ≤ m - t} ≤
          2 * Real.exp (-(t ^ 2 / (16 * (L : ℝ) ^ 2))) := by
    intro t ht
    have h := finite_cube_median_tails w hw hw1 e he heBound hf hLip hDomain
      hL m t ht hmedLowMass hmedHighMass
    constructor
    · rw [hsupProb (m + t)]
      exact h.1
    · rw [hsubProb (m - t)]
      exact h.2
  exact hScalar μ Z m (L : ℝ) hZ hL
    (fun t ht => (htails t ht).1) (fun t ht => (htails t ht).2)

end NumStability.HDP.Probability.ConvexDistance.FiniteIndependent

end
