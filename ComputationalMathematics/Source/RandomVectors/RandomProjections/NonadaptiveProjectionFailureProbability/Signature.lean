import ComputationalMathematics.Source.RandomVectors.RandomProjections.NonadaptiveProjectionOperatorLaw.Signature

/-! # Nonadaptive random projection: failure probability

The setting is that of the scaled projection operator `√(n/m) P_E` for a random subspace `E`
with the canonical law, with laws stated as image measures. There are absolute constants
`C, c > 0` such that the law of the random operator is fixed by `n` and `m`, and for every finite
set `X` of `N ≥ 1` points and `ε > 0` with `m ≥ C ε⁻² log N`, the event that some pairwise
distance of `X` is multiplied by a factor outside `[1 - ε, 1 + ε]` is measurable and has
probability at most `2 exp(-c ε² m)`.
-/

noncomputable section
universe u
open MeasureTheory

namespace NumStability.HDP.Contract.NonadaptiveProjectionFailureProbability

open NonadaptiveProjectionOperatorLaw
open NumStability.HDP.RealSubspace
attribute [local instance] grassmannMeasurableSpace operatorMeasurableSpace

/-- The law of the scaled random projection is determined by `n` and `m`; for each finite point
set satisfying the dimension condition, the event that some pairwise distance is distorted
beyond `1 ± ε` is measurable and has probability at most `2 exp(-c ε² m)`. -/
def Statement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n m : ℕ), 0 < m → ∀ hmn : m ≤ n,
      ∃ μQ : Measure (Operator n),
        μQ = (CanonicalLaw.intrinsicLaw n m hmn).map (reductionMap n m) ∧
        IsProbabilityMeasure μQ ∧
        Measurable (reductionMap n m) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → Grassmannian n m),
          Measurable E → Measure.map E P = CanonicalLaw.intrinsicLaw n m hmn →
          Measurable (fun ω => reductionMap n m (E ω)) ∧
          Measure.map (fun ω => reductionMap n m (E ω)) P = μQ ∧
          ∀ (N : ℕ), 0 < N → ∀ X : Finset (Ambient n), X.card = N →
            ∀ ε : ℝ, 0 < ε →
            (C / ε ^ 2) * Real.log (N : ℝ) ≤ (m : ℝ) →
              let failure := {ω | ¬Good n m X ε (E ω)}
              MeasurableSet failure ∧ P failure ≤ ENNReal.ofReal (2 * Real.exp (-(c * ε ^ 2 * (m : ℝ))))

end NumStability.HDP.Contract.NonadaptiveProjectionFailureProbability
