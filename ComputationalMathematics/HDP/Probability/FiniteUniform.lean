import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Uniform probability on finite types

Normalized counting measure, exact event cardinalities, transport through finite
bijections, and products of arbitrary finite dependent uniform factors.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace NumStability.HDP.Probability.FiniteUniform

universe u v

/-- Normalized counting probability on a nonempty finite carrier. -/
@[nolint unusedArguments]
def law (A : Type u) [Fintype A] [Nonempty A] [MeasurableSpace A] : Measure A :=
  Measure.uniformOfFinset (Finset.univ : Finset A)

instance law_probability (A : Type u) [Fintype A] [Nonempty A] [MeasurableSpace A] :
    IsProbabilityMeasure (law A) := by
  constructor
  simp [law, Measure.uniformOfFinset]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- Every measurable finite event has its exact normalized cardinality. -/
theorem law_apply_of_measurableSet (A : Type u) [Fintype A] [Nonempty A]
    [MeasurableSpace A] (s : Set A) (hs : MeasurableSet s) :
    law A s = (Nat.card s : ℝ≥0∞) / (Fintype.card A : ℝ≥0∞) := by
  classical
  let : Fintype s := Fintype.ofFinite s
  simp [law, Measure.uniformOfFinset, Measure.dirac_apply' _ hs]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  congr 1
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
  rw [← Set.ncard_coe_finset]
  congr 2
  ext x
  simp

/-- With measurable singletons every subset is measurable, so the exact formula
applies to all events, including the empty and full sets. -/
theorem law_apply (A : Type u) [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (s : Set A) :
    law A s = (Nat.card s : ℝ≥0∞) / (Fintype.card A : ℝ≥0∞) :=
  law_apply_of_measurableSet A s (Set.toFinite s).measurableSet

/-- Uniform counting laws transport exactly through any finite equivalence. -/
lemma map_law {A : Type u} {B : Type v} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] (e : A ≃ B) :
    (law A).map e = law B := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
  have hpre : e ⁻¹' ({b} : Set B) = {e.symm b} := by
    ext a
    simp [Equiv.eq_symm_apply]
  rw [hpre]
  simp only [law, Measure.uniformOfFinset_apply_singleton, Finset.mem_univ, ite_true,
    Finset.card_univ, Fintype.card_congr e]

/-- The product of arbitrary finite dependent uniform factors is exactly
uniform counting measure on their product. Empty index types are included. -/
theorem product_law {ι : Type u} [Fintype ι] [DecidableEq ι] (α : ι → Type v)
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] :
    Measure.pi (fun i => law (α i)) = law ((i : ι) → α i) := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.pi_singleton]
  simp only [law, Measure.uniformOfFinset_apply_singleton,
    Finset.mem_univ, ite_true, Finset.card_univ, Fintype.card_pi]
  rw [← ENNReal.prod_inv_distrib (by
    intro i _ j _ _
    exact Or.inr (ENNReal.natCast_ne_top _))]
  congr 1
  simp

end NumStability.HDP.Probability.FiniteUniform
