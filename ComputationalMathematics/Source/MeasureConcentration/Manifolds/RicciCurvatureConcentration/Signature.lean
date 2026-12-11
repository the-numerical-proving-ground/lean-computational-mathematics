import ComputationalMathematics.HDP.Geometry.RiemannianPlain

/-!
# Concentration on manifolds with positive Ricci curvature

There is one absolute constant `C > 0` such that for every compact connected smooth
Riemannian manifold `(M, g)` without boundary, of any dimension `n`, whose curvature scalar
`c(M)` (the minimum of the Ricci curvature over unit tangent vectors) is positive, every
random point `X` with the normalized Riemannian volume law and every Lipschitz function `f`
for the intrinsic distance satisfy `‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖_Lip / √c(M)`, with `f(X)`
integrable. The `ψ₂` bound is written as the square-exponential moment bound `SquareBound`.
The statement also asserts that a Levi-Civita connection and a Riemannian volume exist, and
the bound is required for every Levi-Civita connection and every Riemannian volume.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v

open Set MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace NumStability.HDP.Contract.RicciCurvatureConcentration

open NumStability.HDP.Geometry.RiemannianPlain

/-- Concentration with one absolute constant on every compact connected Riemannian manifold
with positive Ricci constant, at scale `C ‖f‖_Lip / √c(M)`, for every random point with the
normalized volume law and every Lipschitz function; existence of a Levi-Civita connection and
of a Riemannian volume is included. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [CompactSpace M] [ConnectedSpace M] [Nonempty M]
      [MeasurableSpace M] [BorelSpace M] (g : Metric (EuclideanSpace ℝ (Fin n)) M),
      (∃ D, IsLeviCivita g D) ∧ (∃ vol : Measure M, IsRiemannianVolume g vol) ∧
      ∀ (D : Field (EuclideanSpace ℝ (Fin n)) M → Field (EuclideanSpace ℝ (Fin n)) M →
          Field (EuclideanSpace ℝ (Fin n)) M) (vol : Measure M),
        IsLeviCivita g D → IsRiemannianVolume g vol → 0 < ricciConstant g D →
        ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → M),
          Measurable X → Measure.map X P = (vol univ)⁻¹ • vol →
          ∀ f : M → ℝ, (lipschitzConstants g f).Nonempty →
            let Y : Ω → ℝ := fun s => f (X s)
            Integrable Y P ∧
              SquareBound P (fun s => Y s - ∫ z, Y z ∂P)
                (C * sInf (lipschitzConstants g f) / Real.sqrt (ricciConstant g D))

end NumStability.HDP.Contract.RicciCurvatureConcentration
