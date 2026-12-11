import ComputationalMathematics.HDP.Probability.ConvexDistance.ProductWeights
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# Finite laws of independent coordinates

Marginal atom weights identify the full law and finite-event probabilities of independent finite-valued coordinates.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Probability.ConvexDistance.FiniteLaw

variable {α Ω : Type*} [Fintype α] [DecidableEq α]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The probability that coordinate `X i` takes the value `a`. -/
def coordinateWeight {n : ℕ} (X : Fin n → Ω → α) (i : Fin n) (a : α) : ℝ :=
  (μ.map (X i)).real {a}

omit [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
theorem coordinateWeight_nonneg {n : ℕ} (X : Fin n → Ω → α) :
    ∀ i a, 0 ≤ coordinateWeight μ X i a := by
  intro i a
  exact ENNReal.toReal_nonneg

omit [DecidableEq α] in
theorem coordinateWeight_sum {n : ℕ} (X : Fin n → Ω → α)
    (hX : ∀ i, Measurable (X i)) (i : Fin n) :
    ∑ a, coordinateWeight μ X i a = 1 := by
  have : IsProbabilityMeasure (μ.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  simpa only [coordinateWeight, Finset.coe_univ, probReal_univ] using
    (sum_measureReal_singleton (μ := μ.map (X i)) Finset.univ)

omit [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] in
theorem joint_atom_weight {n : ℕ} (X : Fin n → Ω → α)
    (x : Fin n → α) :
    (Measure.pi (fun i => μ.map (X i))).real {x} =
      NumStability.HDP.Probability.ConvexDistance.ProductWeights.productWeight (coordinateWeight μ X) x := by
  let ν : Fin n → Measure α := fun i => μ.map (X i)
  change (Measure.pi ν {x}).toReal = ∏ i, (ν i {x i}).toReal
  rw [Measure.pi_singleton, ENNReal.toReal_prod]

omit [Fintype α] [DecidableEq α] in
theorem joint_finset_probability {n : ℕ} (X : Fin n → Ω → α)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (A : Finset (Fin n → α)) :
    μ.real {ω | (fun i => X i ω) ∈ A} =
      NumStability.HDP.Probability.ConvexDistance.ProductWeights.mass
        (NumStability.HDP.Probability.ConvexDistance.ProductWeights.productWeight (coordinateWeight μ X)) A := by
  have htuple : Measurable (fun ω i => X i ω) := Measurable.of_eval hX
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).mp hind
  have hA : MeasurableSet (↑A : Set (Fin n → α)) := A.measurableSet
  let ν : Fin n → Measure α := fun i => μ.map (X i)
  have (i : Fin n) : IsProbabilityMeasure (ν i) := inferInstance
  calc
    μ.real {ω | (fun i => X i ω) ∈ A} =
        (μ.map (fun ω i => X i ω)).real (↑A) := by
      simp only [measureReal_def]
      rw [Measure.map_apply htuple hA]
      rfl
    _ = (Measure.pi ν).real (↑A) := by rw [hmap]
    _ = ∑ x ∈ A, (Measure.pi ν).real {x} :=
      (sum_measureReal_singleton (μ := Measure.pi ν) A).symm
    _ = NumStability.HDP.Probability.ConvexDistance.ProductWeights.mass
        (NumStability.HDP.Probability.ConvexDistance.ProductWeights.productWeight (coordinateWeight μ X)) A := by
      unfold NumStability.HDP.Probability.ConvexDistance.ProductWeights.mass
      apply Finset.sum_congr rfl
      intro x _
      exact joint_atom_weight μ X x

end NumStability.HDP.Probability.ConvexDistance.FiniteLaw
end
