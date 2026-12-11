import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianProjectorCanonicalLaw.Signature
import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianProjectorConcentration.Contract

/-!
# Concentration on the Grassmannian in projector coordinates, with the law as a conclusion: proof

An invariant random subspace has the canonical law by `Canonical.invariant_iff_hasLaw`, so
the statement is equivalent to `GrassmannianProjectorConcentration.Statement`, with the same
constant, and follows from its proof.
-/

noncomputable section
universe u
namespace NumStability.HDP.Contract.GrassmannianProjectorCanonicalLaw

/-- Adding the canonical law of an invariant random subspace, which follows from invariance
alone and needs no concentration. -/
theorem canonical_law_of_invariant (h : GrassmannianProjectorConcentration.Statement.{u}) :
    Statement.{u} := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro n hn k hk Ω mΩ μ hμ X hX hInv
  exact ⟨(NumStability.HDP.Geometry.Grassmannian.Coordinates.Canonical.invariant_iff_hasLaw n k hk μ X hX).mp hInv,
    h n hn k hk Ω μ X hX hInv⟩

/-- Dropping the canonical-law conclusion gives `GrassmannianProjectorConcentration.Statement`. -/
theorem invariant_concentration_of_canonical_law (h : Statement.{u}) :
    GrassmannianProjectorConcentration.Statement.{u} := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro n hn k hk Ω mΩ μ hμ X hX hInv
  exact (h n hn k hk Ω μ X hX hInv).2

/-- The two formulations are equivalent, in the same universe and with the same constant. -/
theorem statement_equivalence : Statement.{u} ↔ GrassmannianProjectorConcentration.Statement.{u} :=
  ⟨invariant_concentration_of_canonical_law, canonical_law_of_invariant⟩

/-- Concentration on the Grassmannian in projector coordinates, with the canonical law of
invariant random subspaces. -/
theorem contract : Statement.{u} :=
  canonical_law_of_invariant GrassmannianProjectorConcentration.contract

end NumStability.HDP.Contract.GrassmannianProjectorCanonicalLaw
