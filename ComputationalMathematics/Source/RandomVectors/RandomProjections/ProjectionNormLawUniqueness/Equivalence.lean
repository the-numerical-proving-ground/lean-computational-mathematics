import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionNormLawUniqueness.Signature
import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionNormCanonicalLaw.Signature

/-!
# Equivalence of the two descriptions of the invariant law

For an orthogonally invariant random unit vector, having the uniform law on the coordinate
sphere is equivalent to having the same law as every other such vector. Consequently, for each
fixed constant `c`, the statement with the uniform law as a conclusion
(`ProjectionNormCanonicalLaw.Statement`) and the statement with uniqueness of the law
(`Statement`) are equivalent.
-/

noncomputable section
universe u v
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.ProjectionNormLawUniqueness
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.IntrinsicCoordinates
open NumStability.HDP.Contract



/-- The body of `ProjectionNormCanonicalLaw.Statement` for a fixed constant `c`. -/
def CanonicalAtConstant (c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ m : ℕ, m ≤ n → ∀ P : Mat n, Projector n m P →
      (∀ x y : Vec n, Unit n x → Unit n y →
        |ProjectionNorm n P x - ProjectionNorm n P y| ≤
          Length n (fun i => x i - y i)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (X : Ω → Vec n),
        Measurable X → (∀ ω, Unit n (X ω)) →
        NumStability.HDP.Metric.Sphere.Coordinates.Invariant n μ X →
        ProbabilityTheory.HasLaw X
          (NumStability.HDP.Metric.Sphere.Coordinates.coordinateUniformLaw n) μ ∧
        ∀ t : ℝ, 0 ≤ t →
          μ.real {ω | t ≤ |ProjectionNorm n P (X ω) -
            Real.sqrt ((m : ℝ) / (n : ℝ))|} ≤
            2 * Real.exp (-c * (n : ℝ) * t ^ 2)

/-- The body of `Statement` for a fixed constant `c`. -/
def AtConstant (c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ m : ℕ, m ≤ n → ∀ P : Mat n, Projector n m P →
      (∀ x y : Vec n, Unit n x → Unit n y →
        |ProjectionNorm n P x - ProjectionNorm n P y| ≤
          Length n (fun i => x i - y i)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (X : Ω → Vec n),
        Measurable X → (∀ ω, Unit n (X ω)) →
        Invariant n μ X →
        UniqueLaw n μ X ∧
        ∀ t : ℝ, 0 ≤ t →
          μ.real {ω | t ≤ |ProjectionNorm n P (X ω) -
            Real.sqrt ((m : ℝ) / (n : ℝ))|} ≤
            2 * Real.exp (-c * (n : ℝ) * t ^ 2)

/-- For fixed dimension, rank, matrix, constant and orthogonally invariant random unit vector,
the conclusion with the uniform law and the conclusion with the unique law are equivalent; the
tail bound is the same in both. -/
theorem fixed_model_conclusion_equivalence {Ω : Type u} [MeasurableSpace Ω]
    (n : ℕ) (hn : 0 < n) (m : ℕ) (P : Mat n) (c : ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Vec n) (hX : Measurable X) (hunit : ∀ ω, Unit n (X ω))
    (hInv : Invariant n μ X) :
    (HasLaw X (Coordinates.coordinateUniformLaw n) μ ∧
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |ProjectionNorm n P (X ω) - Real.sqrt ((m : ℝ) / (n : ℝ))|} ≤
          2 * Real.exp (-c * (n : ℝ) * t ^ 2)) ↔
    (UniqueLaw n μ X ∧
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |ProjectionNorm n P (X ω) - Real.sqrt ((m : ℝ) / (n : ℝ))|} ≤
          2 * Real.exp (-c * (n : ℝ) * t ^ 2)) :=
  and_congr (fixed_model_law_equivalence n hn μ X hX hunit hInv) Iff.rfl

/-- For a fixed constant, the two statement bodies are equivalent. -/
theorem fixed_constant_equivalence (c : ℝ) :
    CanonicalAtConstant.{u} c ↔ AtConstant.{u} c := by
  constructor
  · intro h n hn m hm P hP
    obtain ⟨hLip, hTail⟩ := h n hn m hm P hP
    refine ⟨hLip, ?_⟩
    intro Ω mΩ μ hμ X hX hunit hInv
    exact (fixed_model_conclusion_equivalence n hn m P c μ X hX hunit hInv).mp
      (hTail Ω μ X hX hunit hInv)
  · intro h n hn m hm P hP
    obtain ⟨hLip, hTail⟩ := h n hn m hm P hP
    refine ⟨hLip, ?_⟩
    intro Ω mΩ μ hμ X hX hunit hInv
    exact (fixed_model_conclusion_equivalence n hn m P c μ X hX hunit hInv).mpr
      (hTail Ω μ X hX hunit hInv)

theorem canonical_law_statement_iff_exists_constant :
    ProjectionNormCanonicalLaw.Statement.{u} ↔ ∃ c : ℝ, 0 < c ∧ CanonicalAtConstant.{u} c := Iff.rfl

theorem statement_iff_exists_constant :
    Statement.{u} ↔ ∃ c : ℝ, 0 < c ∧ AtConstant.{u} c := Iff.rfl

/-- The uniform-law and unique-law statements are equivalent, with the same constant. -/
theorem statement_equivalence : ProjectionNormCanonicalLaw.Statement.{u} ↔ Statement.{u} := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, (fixed_constant_equivalence c).mp h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, (fixed_constant_equivalence c).mpr h⟩


end NumStability.HDP.Contract.ProjectionNormLawUniqueness
