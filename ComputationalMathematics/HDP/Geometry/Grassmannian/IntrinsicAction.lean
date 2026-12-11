import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalOrbit

/-!
# Orthogonal action on fixed-rank subspaces

An orthogonal coordinate change acts on actual real subspaces and preserves rank.
-/

namespace NumStability.HDP.RealSubspace.CanonicalLaw

/-- The orthogonal image of the actual subspace remains of the same rank. -/
noncomputable def rotateGrassmannian (n m : ℕ) (U : NumStability.RealOrthogonalGroup n)
    (E : Grassmannian n m) : Grassmannian n m :=
  ⟨rotateSubspace n U E.val, (SpecialOrthogonalOrbit.rotate_rank n U E.val).trans E.property⟩

end NumStability.HDP.RealSubspace.CanonicalLaw
