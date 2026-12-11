import ComputationalMathematics.HDP.Geometry.RiemannianPlain

/-! # The metric measure space of a compact Riemannian manifold

For every compact connected smooth Riemannian manifold `(M, g)` without boundary,
modelled on a finite-dimensional real normed space `E`: the intrinsic distance is a finite metric
inducing the manifold topology and is attained by minimizing geodesics; the
Riemannian volume is a finite positive measure, so its normalization is a Borel
probability; the Levi-Civita connection exists and is unique; and the curvature
scalar `c(M)` is the attained minimum of the Ricci curvature over unit tangent
vectors in positive dimension, completed by `0` on the one-point manifold.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u v

open Set MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace NumStability.HDP.Contract.RiemannianMetricMeasureSetup

open NumStability.HDP.Geometry.RiemannianPlain

/-- For every compact connected Riemannian manifold: the distance is finite, equals the
piecewise-smooth distance and comes from a metric space structure inducing the topology;
minimizing geodesics exist; the Riemannian volume exists, is unique, is finite and positive,
normalizes to a probability, and has total mass one in dimension zero; and the Levi-Civita
connection exists and is unique, with Ricci constant `0` in dimension zero and equal to the
least unit Ricci value in positive dimension. -/
def Statement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (M : Type v) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [ConnectedSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] (g : Metric E M),
    (∀ x y : M, distance g x y < ⊤ ∧ distance g x y = piecewiseDistance g x y) ∧
    (∃ m : MetricSpace M,
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) ∧
      ∀ x y : M, @edist M m.toEDist x y = distance g x y) ∧
    (∀ x y : M, ∃ γ : ℝ → M, IsMinimizingGeodesic g γ x y) ∧
    (∃ vol : Measure M, IsRiemannianVolume g vol ∧
      (∀ μ : Measure M, IsRiemannianVolume g μ → μ = vol) ∧
      0 < vol univ ∧ vol univ < ⊤ ∧ IsProbabilityMeasure ((vol univ)⁻¹ • vol) ∧
      (Module.finrank ℝ E = 0 → vol univ = 1)) ∧
    (∃ D : Field E M → Field E M → Field E M, IsLeviCivita g D ∧
      (∀ D' : Field E M → Field E M → Field E M, IsLeviCivita g D' → D' = D) ∧
      (Module.finrank ℝ E = 0 → Subsingleton M ∧ ricciConstant g D = 0) ∧
      (0 < Module.finrank ℝ E → IsLeast (unitRicciValues g D) (ricciConstant g D)))

end NumStability.HDP.Contract.RiemannianMetricMeasureSetup
