import ComputationalMathematics.Source.MeasureConcentration.Manifolds.RiemannianMetricMeasureSetup.Signature
import ComputationalMathematics.HDP.Geometry.RiemannianPlainCompact

/-! # The metric measure space of a compact Riemannian manifold: proof

Each component of the setup is a general fact about compact connected Riemannian
manifolds from `ComputationalMathematics.HDP.Geometry.RiemannianPlainCompact`: the distance
is finite, piecewise-smooth and metric, minimizing geodesics exist, the Riemannian volume
exists uniquely and normalizes, and the Levi-Civita connection exists uniquely with its
Ricci constant attained in positive dimension.
-/

universe u v

namespace NumStability.HDP.Contract.RiemannianMetricMeasureSetup

open NumStability.HDP.Geometry.RiemannianPlain

theorem contract : Statement.{u, v} := by
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ _ _ g
  exact ⟨distance_lt_top_and_eq_piecewiseDistance g, exists_metricSpace_edist_eq_distance g,
    exists_isMinimizingGeodesic g, exists_unique_riemannianVolume g, exists_unique_leviCivita g⟩

end NumStability.HDP.Contract.RiemannianMetricMeasureSetup
