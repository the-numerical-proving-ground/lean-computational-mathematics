import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianProjectorConcentration.Signature
import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianSubspaceConcentration.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.Objects
import ComputationalMathematics.Analysis.Probability.Expectation.Bochner

/-!
# Equivalence of the projector and subspace formulations

The matrix-coordinate definitions of this namespace coincide definitionally with those of
`NumStability.HDP.Geometry.Grassmannian.Coordinates`. Through the measurable bijection
`toOld`/`fromOld` between projection matrices and subspaces, which preserves laws and
Lipschitz constants, the concentration statement in projector coordinates is equivalent to
`GrassmannianSubspaceConcentration.Statement`, in the same universe and with the same constant.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.GrassmannianProjectorConcentration
/-- The Borel σ-algebra of the projection metric on the subspace Grassmannian. -/
local instance (n k : ℕ) : MeasurableSpace (RealSubspace.Grassmannian n k) := RealSubspace.grassmannBorel n k
/-- The projection metric on the subspace Grassmannian. -/
local instance (n k : ℕ) : MetricSpace (RealSubspace.Grassmannian n k) := RealSubspace.ProjectionMetric.grassmannMetric n k
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
open NumStability.HDP.Geometry.Grassmannian.Coordinates (toOld fromOld from_toOld to_fromOld
  measurable_toOld measurable_fromOld invariant_iff_hasLaw admissible_eq_old)

lemma admissible_pullback (n k : ℕ) (f : RealSubspace.Grassmannian n k → ℝ) :
    Admissible (fun A => f (toOld n k A)) = nonnegativeAdmissible f := by
  have h := admissible_eq_old n k (fun A => f (toOld n k A))
  simp only [to_fromOld] at h
  exact h

/-- The subspace formulation implies the projector formulation, with the same constant, for
all dimensions, ranks, random subspaces and Lipschitz functions. -/
theorem coordinate_of_intrinsic (h : GrassmannianSubspaceConcentration.Statement.{u}) : Statement.{u} := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro n hn k hk Ω mΩ μ hμ X hX hInv f hf
  let g : RealSubspace.Grassmannian n k → ℝ := fun E => f (fromOld n k E)
  have hg : (nonnegativeAdmissible g).Nonempty := by
    rw [← admissible_eq_old n k f]
    exact hf
  have ht := h n hn k hk Ω μ (fun ω => toOld n k (X ω))
    ((measurable_toOld n k).comp hX)
    ((invariant_iff_hasLaw n k hk μ X hX).mp hInv) g hg
  simp only [g, from_toOld] at ht
  rw [← admissible_eq_old n k f] at ht
  dsimp only
  rw [LebesgueExpectation.expectation_eq_integral ht.1]
  exact ht

/-- The projector formulation implies the subspace formulation, with the same constant and in
the same universe of probability spaces; random subspaces are transported pointwise. -/
theorem intrinsic_of_coordinate (h : Statement.{u}) : GrassmannianSubspaceConcentration.Statement.{u} := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro n hn k hk Ω mΩ μ hμ X hX hLaw f hf
  let Z : Ω → Grassmannian n k := fun ω => fromOld n k (X ω)
  have hZ : Measurable Z := (measurable_fromOld n k).comp hX
  have hInv : Invariant n k μ Z := by
    apply (invariant_iff_hasLaw n k hk μ Z hZ).mpr
    simpa only [Z, to_fromOld] using hLaw
  let g : Grassmannian n k → ℝ := fun A => f (toOld n k A)
  have hg : (Admissible g).Nonempty := by
    rw [admissible_pullback]
    exact hf
  have ht := h n hn k hk Ω μ Z hZ hInv g hg
  simp only [g, Z, to_fromOld] at ht
  rw [admissible_pullback n k f] at ht
  rw [LebesgueExpectation.expectation_eq_integral ht.1] at ht
  exact ht

/-- The projector and subspace formulations of concentration on the Grassmannian are
equivalent. -/
theorem statement_equivalence : Statement.{u} ↔ GrassmannianSubspaceConcentration.Statement.{u} :=
  ⟨intrinsic_of_coordinate, coordinate_of_intrinsic⟩

end NumStability.HDP.Contract.GrassmannianProjectorConcentration
