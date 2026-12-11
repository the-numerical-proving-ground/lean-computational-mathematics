import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianProjectorConcentration.Equivalence
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalMeanConcentration

/-!
# Concentration on the Grassmannian in projector coordinates: proof

Concentration on `SO(n)` under its Haar probability
(`canonicalSO_meanPsiTwoProfile`, with constant `16384 e`) transfers to the Grassmannian of
subspaces through the orbit map, giving `GrassmannianSubspaceConcentration.Statement`; no concentration
statement is assumed. The equivalence with projector coordinates then gives the statement.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.GrassmannianProjectorConcentration

/-- Concentration on the Grassmannian of subspaces, derived from concentration on `SO(n)`. -/
theorem intrinsic_concentration : GrassmannianSubspaceConcentration.Statement.{u} := by
  exact NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit.ProfileTransfer.exists_full_law_grassmann_profile_of_so_profile
    ⟨16384 * Real.exp 1, by positivity,
      NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalMeanConcentration.canonicalSO_meanPsiTwoProfile⟩

/-- Concentration on the Grassmannian in projector coordinates. -/
theorem contract : Statement.{u} := coordinate_of_intrinsic intrinsic_concentration

end NumStability.HDP.Contract.GrassmannianProjectorConcentration
