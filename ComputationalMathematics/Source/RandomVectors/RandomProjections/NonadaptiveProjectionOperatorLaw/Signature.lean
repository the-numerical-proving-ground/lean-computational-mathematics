import ComputationalMathematics.HDP.Geometry.Grassmannian.CanonicalProbability

/-!
# Nonadaptive random projection: law of the scaled projection operator

For `0 < m ≤ n`, let `E` be a random `m`-dimensional subspace of `ℝⁿ` with the canonical
(orthogonally invariant) law on the Grassmannian, and let `Q = √(n/m) P_E` be the scaled
orthogonal projection onto `E`, an operator on `ℝⁿ`. There are absolute constants `C, c > 0`
such that the law of `Q` depends only on `n` and `m` and is fixed before any data are given:
the map `E ↦ Q` is measurable for the operator-norm Borel structure, and every random subspace
with the canonical law yields a measurable random operator with this law. Moreover, for every
finite set `X ⊂ ℝⁿ` of `N ≥ 1` points and every `ε > 0` with `m ≥ C ε⁻² log N`, with
probability at least `1 - 2 exp(-c ε² m)` all pairwise distances of `X` are multiplied by a
factor between `1 - ε` and `1 + ε` under `Q`. The constants and the dimension condition do not
depend on `n`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

namespace NumStability.HDP.Contract.NonadaptiveProjectionOperatorLaw
open MeasureTheory ProbabilityTheory
open NumStability.HDP.RealSubspace

/-- The Euclidean space `ℝⁿ`. -/
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Continuous linear operators on `ℝⁿ`, with the operator norm. -/
abbrev Operator (n : ℕ) := Ambient n →L[ℝ] Ambient n

/-- The Borel σ-algebra on the Grassmannian of `m`-dimensional subspaces of `ℝⁿ`. -/
local instance grassmannMeasurableSpace (n m : ℕ) :
    MeasurableSpace (Grassmannian n m) := grassmannBorel n m

/-- The Borel σ-algebra of the operator norm. -/
local instance operatorMeasurableSpace (n : ℕ) :
    MeasurableSpace (Operator n) := borel (Operator n)

/-- The scaled orthogonal projection `√(n/m) P_E` onto the subspace `E`. -/
def reductionMap (n m : ℕ) (E : Grassmannian n m) : Operator n :=
  scaledProjection n m E

/-- Every pairwise distance of `X` is multiplied by a factor between `1 - ε` and `1 + ε` under
the scaled projection onto `E`. -/
def Good (n m : ℕ) (X : Finset (Ambient n)) (ε : ℝ)
    (E : Grassmannian n m) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X,
    (1 - ε) * ‖x - y‖ ≤
      ‖reductionMap n m E x - reductionMap n m E y‖ ∧
    ‖reductionMap n m E x - reductionMap n m E y‖ ≤
      (1 + ε) * ‖x - y‖

/-- There are absolute constants for which the law of the scaled random projection is
determined by `n` and `m`, every random subspace with the canonical law produces it, and every
finite point set satisfying the dimension condition has all pairwise distances preserved up to
`1 ± ε` with probability at least `1 - 2 exp(-c ε² m)`. -/
def Statement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n m : ℕ), 0 < m → ∀ hmn : m ≤ n,
      ∃ μQ : Measure (Operator n),
        μQ = (CanonicalLaw.intrinsicLaw n m hmn).map (reductionMap n m) ∧
        IsProbabilityMeasure μQ ∧
        Measurable (reductionMap n m) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P]
          (E : Ω → Grassmannian n m),
          Measurable E → HasLaw E (CanonicalLaw.intrinsicLaw n m hmn) P →
          Measurable (fun ω => reductionMap n m (E ω)) ∧
          HasLaw (fun ω => reductionMap n m (E ω)) μQ P ∧
          ∀ (N : ℕ), 0 < N → ∀ X : Finset (Ambient n), X.card = N →
            ∀ ε : ℝ, 0 < ε →
            (C / ε ^ 2) * Real.log (N : ℝ) ≤ (m : ℝ) →
              1 - 2 * Real.exp (-(c * ε ^ 2 * (m : ℝ))) ≤
                P.real {ω | Good n m X ε (E ω)}

end NumStability.HDP.Contract.NonadaptiveProjectionOperatorLaw
end
