import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionNormCanonicalLaw.Signature
import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionNormInvariantLaw.Contract

/-!
# Proof of the projection-norm bound with the uniform law as a conclusion

A random unit vector whose events are invariant under all orthogonal matrices has the uniform
law on the coordinate sphere. Hence the statement is equivalent to
`ProjectionNormInvariantLaw.Statement`, which only assumes invariance, and follows from it.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.ProjectionNormCanonicalLaw

theorem canonical_law_of_invariant (h : ProjectionNormInvariantLaw.Statement.{u}) : Statement.{u} := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  intro n hn m hm P hP
  obtain ⟨hLip, hTail⟩ := h n hn m hm P hP
  refine ⟨hLip, ?_⟩
  intro Ω mΩ μ hμ X hX hunit hInv
  refine ⟨?_, hTail Ω μ X hX hunit hInv⟩
  exact (NumStability.HDP.Metric.Sphere.Coordinates.invariant_iff_hasLaw n hn μ X hX hunit).mp hInv

theorem invariant_tail_of_canonical_law (h : Statement.{u}) : ProjectionNormInvariantLaw.Statement.{u} := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  intro n hn m hm P hP
  obtain ⟨hLip, hTail⟩ := h n hn m hm P hP
  refine ⟨hLip, ?_⟩
  intro Ω mΩ μ hμ X hX hunit hInv
  exact (hTail Ω μ X hX hunit hInv).2

theorem statement_equivalence : Statement.{u} ↔ ProjectionNormInvariantLaw.Statement.{u} :=
  ⟨invariant_tail_of_canonical_law, canonical_law_of_invariant⟩

theorem contract : Statement.{u} :=
  canonical_law_of_invariant ProjectionNormInvariantLaw.contract

end NumStability.HDP.Contract.ProjectionNormCanonicalLaw
