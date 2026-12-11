import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.HasLaw
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# Independent Bernoulli adjacency with diagonal coordinates

Every sorted upper coordinate, including a diagonal coordinate, has its own
Bernoulli law. A Boolean configuration decodes pointwise to an actual binary
symmetric matrix. The independent finite product law and arbitrary full-law
realizations give exact scalar means and coordinate/edge independence.

This model retains diagonal bits in the adjacency decoder. In particular it is
a different model from a loopless adjacency decoder that forces diagonal zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace NumStability.HDP.Graph.IndependentBernoulliAdjacency

/-- The product σ-algebra on real `n × n` matrices, viewed as functions of two indices. -/
local instance matrixMeasurableSpace {n : ℕ} : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin n → ℝ))

/-- Canonical sorted pairs of matrix indices, including diagonal pairs. -/
abbrev UpperPair (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
/-- One Boolean coordinate for every sorted upper matrix position. -/
abbrev Configuration (n : ℕ) := UpperPair n → Bool

/-- The canonical sorted index of any matrix coordinate. -/
def upperIndex {n : ℕ} (i j : Fin n) : UpperPair n :=
  if h : i ≤ j then ⟨(i,j),h⟩ else ⟨(j,i),le_of_not_ge h⟩

/-- Swapping the two vertices preserves the canonical coordinate. -/
lemma upperIndex_swap {n : ℕ} (i j : Fin n) : upperIndex i j = upperIndex j i := by
  by_cases h : i ≤ j
  · by_cases h' : j ≤ i
    · have hij := le_antisymm h h'
      subst j
      rfl
    · simp [upperIndex,h,h']
  · simp [upperIndex,h,le_of_not_ge h]

/-- Already sorted vertices give their literal canonical coordinate. -/
lemma upperIndex_of_le {n : ℕ} (i j : Fin n) (h : i ≤ j) :
    upperIndex i j = ⟨(i,j),h⟩ := by simp [upperIndex,h]

/-- The actual binary symmetric adjacency matrix, retaining every diagonal bit. -/
def adjacency {n : ℕ} (x : Configuration n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => cond (x (upperIndex i j)) 1 0

/-- The matrix contribution of one Boolean edge, with a loop contributing once. -/
def edgeMatrix {n : ℕ} (e : UpperPair n) (b : Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if upperIndex i j = e then cond b 1 0 else 0

/-- Every decoded configuration is symmetric at every outcome. -/
lemma adjacency_symmetric {n : ℕ} (x : Configuration n) (i j : Fin n) :
    adjacency x i j = adjacency x j i := by simp [adjacency,upperIndex_swap]

/-- Every decoded matrix entry is zero or one. -/
lemma adjacency_zero_or_one {n : ℕ} (x : Configuration n) (i j : Fin n) :
    adjacency x i j = 0 ∨ adjacency x i j = 1 := by
  cases h : x (upperIndex i j) <;> simp [adjacency,h]

/-- An individual edge contribution is symmetric. -/
lemma edgeMatrix_symmetric {n : ℕ} (e : UpperPair n) (b : Bool) (i j : Fin n) :
    edgeMatrix e b i j = edgeMatrix e b j i := by
  simp only [edgeMatrix,upperIndex_swap i j]

/-- The canonical entry of an edge contribution is its actual Boolean value. -/
lemma edgeMatrix_entry {n : ℕ} (e : UpperPair n) (b : Bool) :
    edgeMatrix e b e.1.1 e.1.2 = cond b 1 0 := by
  simp [edgeMatrix,upperIndex_of_le _ _ e.2]

/-- An edge contribution vanishes outside its two possible orientations. -/
lemma edgeMatrix_support {n : ℕ} (e : UpperPair n) (b : Bool) (i j : Fin n)
    (h : (i,j) ≠ e.1 ∧ (j,i) ≠ e.1) : edgeMatrix e b i j = 0 := by
  have hne : upperIndex i j ≠ e := by
    intro he
    have he' := congrArg Subtype.val he
    unfold upperIndex at he'
    split at he'
    · exact h.1 he'
    · exact h.2 he'
  simp [edgeMatrix,hne]

/-- The full adjacency is the exact sum of the one-coordinate edge contributions. -/
lemma adjacency_eq_sum {n : ℕ} (x : Configuration n) :
    adjacency x = ∑ e : UpperPair n, edgeMatrix e (x e) := by
  classical
  ext i j
  simp [adjacency,edgeMatrix,Matrix.sum_apply]

/-- The actual Bernoulli probability for a supplied upper coordinate. -/
def coordinateLaw {n : ℕ} (ρ : UpperPair n → ℝ≥0) (hρ : ∀ e, ρ e ≤ 1)
    (e : UpperPair n) : Measure Bool :=
  bernoulliMeasure true false ⟨ρ e, (ρ e).2, by exact_mod_cast hρ e⟩

/-- The independent product of the actual Bernoulli coordinate probabilities. -/
def law {n : ℕ} (ρ : UpperPair n → ℝ≥0) (hρ : ∀ e, ρ e ≤ 1) :
    Measure (Configuration n) := Measure.pi (coordinateLaw ρ hρ)

instance coordinate_probability {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) (e : UpperPair n) :
    IsProbabilityMeasure (coordinateLaw ρ hρ e) := by
  unfold coordinateLaw
  infer_instance

instance law_probability {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) : IsProbabilityMeasure (law ρ hρ) := by
  unfold law
  infer_instance

/-- A Boolean coordinate has exactly its supplied Bernoulli expectation. -/
lemma coordinate_expectation {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) (e : UpperPair n) :
    (∫ x, cond (x e) (1 : ℝ) 0 ∂law ρ hρ) = (ρ e : ℝ) := by
  change (∫ x, (fun b : Bool => cond b (1 : ℝ) 0) (x e)
    ∂Measure.pi (coordinateLaw ρ hρ)) = _
  rw [integral_comp_eval (μ := coordinateLaw ρ hρ) (i := e)
    (f := fun b : Bool => cond b (1 : ℝ) 0)
    (measurable_of_finite _).aestronglyMeasurable]
  rw [coordinateLaw, integral_bernoulliMeasure]
  simp

/-- Every actual adjacency entry has its canonical coordinate probability as mean. -/
lemma adjacency_expectation {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) (i j : Fin n) :
    (∫ x, adjacency x i j ∂law ρ hρ) = (ρ (upperIndex i j) : ℝ) :=
  coordinate_expectation ρ hρ (upperIndex i j)

/-- The exact scalar mean transfers to every realization of the full joint law. -/
lemma realization_expectation {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Configuration n} (hX : HasLaw X (law ρ hρ) μ)
    (i j : Fin n) :
    (∫ ω, adjacency (X ω) i j ∂μ) = (ρ (upperIndex i j) : ℝ) := by
  exact (hX.integral_comp (f := fun x => adjacency x i j)
    (measurable_of_finite _).aestronglyMeasurable).trans (adjacency_expectation ρ hρ i j)

/-- The complete product law gives independent coordinate functions on any measurable realization. -/
lemma realization_coordinates_independent {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Configuration n}
    (hm : Measurable X) (hX : HasLaw X (law ρ hρ) μ) :
    iIndepFun (fun e ω => X ω e) μ := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun e => ((measurable_pi_apply e).comp hm).aemeasurable)).2
  have hcoord (e : UpperPair n) : μ.map (fun ω => X ω e) = coordinateLaw ρ hρ e := by
    rw [show (fun ω => X ω e) = (fun x : Configuration n => x e) ∘ X from rfl,
      ← Measure.map_map (measurable_pi_apply e) hm,hX.map_eq]
    exact (measurePreserving_eval (coordinateLaw ρ hρ) e).map_eq
  change μ.map X = Measure.pi (fun e => μ.map (fun ω => X ω e))
  simp_rw [hcoord]
  exact hX.map_eq

/-- The actual matrix-valued edge contributions are independent under the full joint law. -/
lemma realization_edges_independent {n : ℕ} (ρ : UpperPair n → ℝ≥0)
    (hρ : ∀ e, ρ e ≤ 1) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Configuration n}
    (hm : Measurable X) (hX : HasLaw X (law ρ hρ) μ) :
    iIndepFun (fun e ω => edgeMatrix e (X ω e)) μ := by
  exact (realization_coordinates_independent ρ hρ hm hX).comp
    (fun e => edgeMatrix e) (fun _ => measurable_of_finite _)

/-- The actual adjacency splits into any supplied signal matrix and its difference. -/
lemma signal_noise_identity {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (x : Configuration n) : adjacency x = D + (adjacency x - D) := by
  abel

end NumStability.HDP.Graph.IndependentBernoulliAdjacency
