import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Literal coordinate unit spheres, orthogonal event invariance, and intrinsic
probability-law uniqueness. The interfaces select no construction of a measure. -/
noncomputable section
universe u v
open MeasureTheory
open scoped BigOperators
namespace NumStability.HDP.Metric.Sphere.IntrinsicCoordinates
/-- Real vectors with coordinates indexed by `Fin n`. -/
abbrev Vec (n : ℕ) := Fin n → ℝ
/-- Real square matrices indexed by `Fin n`, as functions of row and column. -/
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
/-- The vector `x` has unit Euclidean length. -/
def Unit (n : ℕ) (x : Vec n) : Prop := (∑ i, x i ^ 2) = 1
/-- The Euclidean length of `x`. -/
def Length (n : ℕ) (x : Vec n) : ℝ := Real.sqrt (∑ i, x i ^ 2)
/-- The matrix-vector product of `Q` and `x`. -/
def Action (n : ℕ) (Q : Mat n) (x : Vec n) : Vec n :=
  fun i => ∑ j, Q i j * x j
/-- The matrix `Q` has orthonormal columns. -/
def Orthogonal (n : ℕ) (Q : Mat n) : Prop :=
  ∀ i j, (∑ k, Q k i * Q k j) = if i = j then 1 else 0
/-- The law of `X` under `μ` is invariant under every orthogonal matrix. -/
def Invariant {Ω : Type u} [MeasurableSpace Ω] (n : ℕ)
    (μ : Measure Ω) (X : Ω → Vec n) : Prop :=
  ∀ Q : Mat n, Orthogonal n Q → ∀ B : Set (Vec n), MeasurableSet B →
    μ {ω | X ω ∈ B} = μ {ω | Action n Q (X ω) ∈ B}

/-- Equality of coordinate laws with every invariant unit probability realization. -/
def UniqueLaw {Ω : Type u} [MeasurableSpace Ω] (n : ℕ)
    (μ : Measure Ω) (X : Ω → Vec n) : Prop :=
  ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω')
    [IsProbabilityMeasure ν] (Y : Ω' → Vec n),
    Measurable Y → (∀ ω, Unit n (Y ω)) → Invariant n ν Y →
    Measure.map X μ = Measure.map Y ν

/-- The unit sphere in `Vec n`. -/
abbrev UnitSphere (n : ℕ) := {x : Vec n // Unit n x}

/-- Uniqueness across arbitrary measurable probability spaces, including distinct universes. -/
def InvariantRealizationsSameLaw : Prop :=
  ∀ n : ℕ, 0 < n →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Vec n), Measurable X → (∀ ω, Unit n (X ω)) → Invariant n μ X →
  ∀ (Ω' : Type v) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (Y : Ω' → Vec n), Measurable Y → (∀ ω, Unit n (Y ω)) → Invariant n ν Y →
    Measure.map X μ = Measure.map Y ν

/-- There exists exactly one probability measure on the coordinate unit sphere
whose coordinate events are invariant under every orthogonal matrix. -/
def UniqueInvariantUnitProbability : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃! μ : Measure (UnitSphere n),
      IsProbabilityMeasure μ ∧ Invariant n μ (fun x => x.val)

end NumStability.HDP.Metric.Sphere.IntrinsicCoordinates
