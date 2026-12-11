import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.CanonicalLaw

/-! # Nonadaptive random projection: law of the scaled projection matrix

Here the Grassmannian consists of rank-`m` orthogonal projection matrices `P`, and the random
map is the matrix `√(n/m) P`, applied to vectors in coordinates. There are absolute constants
`C, c > 0` such that for `0 < m ≤ n`: the law of the scaled matrix is the image of the canonical
law on the Grassmannian, so it is fixed before any data are given; the map `P ↦ √(n/m) P` is
measurable; every random projection with the canonical law yields a measurable random matrix
with this law; and for every finite set of `N ≥ 1` points and `ε > 0` with
`m ≥ C ε⁻² log N`, the event that some pairwise distance is multiplied by a factor outside
`[1 - ε, 1 + ε]` is measurable and has probability at most `2 exp(-c ε² m)`.
-/

noncomputable section
universe u
open MeasureTheory
open scoped BigOperators

namespace NumStability.HDP.Contract.NonadaptiveProjectionLaw

open NumStability.HDP.Geometry.Grassmannian.Coordinates

/-- The Euclidean space `ℝⁿ`. -/
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The matrix `√(n/m) P` of the scaled orthogonal projection onto `E`. -/
def reductionMatrix (n m : ℕ) (E : Grassmannian n m) : Mat n :=
  Real.sqrt ((n : ℝ) / (m : ℝ)) • E.val

/-- The Euclidean length of `A x`, computed from the entries of `A` and `x`. -/
def outputLength (n : ℕ) (A : Mat n) (x : Ambient n) : ℝ :=
  Real.sqrt (∑ i, (∑ j, A i j * WithLp.ofLp x j) ^ 2)

/-- The scaled projection matrix multiplies every pairwise distance of `X` by a factor between
`1 - ε` and `1 + ε`. -/
def Good (n m : ℕ) (X : Finset (Ambient n)) (ε : ℝ) (E : Grassmannian n m) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X,
    (1 - ε) * ‖x - y‖ ≤ outputLength n (reductionMatrix n m E) (x - y) ∧
    outputLength n (reductionMatrix n m E) (x - y) ≤ (1 + ε) * ‖x - y‖

/-- There are absolute constants for which the law of the scaled random projection matrix is
determined by `n` and `m`, and the failure event of any finite point set satisfying the dimension
condition is measurable with probability at most `2 exp(-c ε² m)`. -/
def Statement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n m : ℕ), 0 < m → ∀ hmn : m ≤ n,
      ∃ μQ : Measure (Mat n),
        μQ = (Canonical.law n m hmn).map (reductionMatrix n m) ∧
        IsProbabilityMeasure μQ ∧
        Measurable (reductionMatrix n m) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → Grassmannian n m),
          Measurable E → Measure.map E P = Canonical.law n m hmn →
          Measurable (fun ω => reductionMatrix n m (E ω)) ∧
          Measure.map (fun ω => reductionMatrix n m (E ω)) P = μQ ∧
          ∀ (N : ℕ), 0 < N → ∀ X : Finset (Ambient n), X.card = N →
            ∀ ε : ℝ, 0 < ε →
            (C / ε ^ 2) * Real.log (N : ℝ) ≤ (m : ℝ) →
              let failure := {ω | ¬Good n m X ε (E ω)}
              MeasurableSet failure ∧ P failure ≤ ENNReal.ofReal (2 * Real.exp (-(c * ε ^ 2 * (m : ℝ))))

end NumStability.HDP.Contract.NonadaptiveProjectionLaw
