import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Simultaneous distance distortion under a random projection

There are absolute constants `C, c > 0` with the following property. Let `X ⊂ ℝⁿ` be a finite
set of `N ≥ 1` points, `ε > 0`, and `0 < m ≤ n` with `m ≥ C ε⁻² log N`. Let `E` be a random
rank-`m` orthogonal projection matrix whose law is invariant under orthogonal conjugation. Then
with probability at least `1 - 2 exp(-c ε² m)` the scaled map `x ↦ √(n/m) E x` multiplies every
pairwise distance of `X` by a factor between `1 - ε` and `1 + ε`, the lower and the upper bound
holding on one common event. One-point sets and `m = n` are included.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.SimultaneousDistanceDistortion
open MeasureTheory
open NumStability.HDP.ProjectorMatrixGrassmannian

/-- For a uniformly random projection, all pairwise distances of a finite set are preserved up
to `1 ± ε` simultaneously with probability at least `1 - 2 exp(-c ε² m)`, with absolute
constants. -/
def Statement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n N : ℕ), 0 < n → 0 < N →
    ∀ X : Finset (Euclidean n), X.card = N →
    ∀ ε : ℝ, 0 < ε →
    ∀ m : ℕ, 0 < m → m ≤ n →
      (C / ε ^ 2) * Real.log (N : ℝ) ≤ (m : ℝ) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (E : Ω → Grassmannian n m),
      UniformRandomProjector n m μ E →
      1 - 2 * Real.exp (-(c * ε ^ 2 * (m : ℝ))) ≤
        μ.real {ω | ∀ x ∈ X, ∀ y ∈ X,
          (1 - ε) * ‖x - y‖ ≤
            ‖scaledProjection n m (E ω) x - scaledProjection n m (E ω) y‖ ∧
          ‖scaledProjection n m (E ω) x - scaledProjection n m (E ω) y‖ ≤
            (1 + ε) * ‖x - y‖}

end NumStability.HDP.Contract.SimultaneousDistanceDistortion
