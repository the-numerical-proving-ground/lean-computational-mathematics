import ComputationalMathematics.Source.RandomVectors.RandomProjections.NonadaptiveProjectionOperatorLaw.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.JohnsonLindenstrauss
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionMetric

/-!
# Proof of the nonadaptive random projection bound

The scaled projection depends continuously on the subspace for the projection metric on the
Grassmannian, hence is measurable, and its law is the image of the canonical law. A random
subspace with the canonical law is a uniformly random subspace, so the distance bound for a
fixed finite set is the Johnson–Lindenstrauss estimate for uniformly random subspaces.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Contract.NonadaptiveProjectionOperatorLaw
open NumStability.HDP.RealSubspace
attribute [local instance] grassmannMeasurableSpace operatorMeasurableSpace
/-- The Borel σ-algebra on subspaces of `ℝⁿ`. -/
local instance subspaceMeasurableSpace (n : ℕ) : MeasurableSpace (Subspace n) := subspaceBorel n

theorem contract : Statement.{u} := by
  obtain ⟨C, c, hC, hc, hJL⟩ := johnsonLindenstrauss_of_uniformRandomSubspace
  refine ⟨C, c, hC, hc, ?_⟩
  intro n m hm hmn
  let : MetricSpace (Grassmannian n m) := ProjectionMetric.grassmannMetric n m
  let : BorelSpace (Grassmannian n m) := ⟨(ProjectionMetric.grassmannMetric_borel n m).symm⟩
  have hπ : Continuous (fun V : Grassmannian n m => projectionOperator n V.val) :=
    continuous_induced_dom
  have hMeas : Measurable (reductionMap n m) :=
    (continuous_const.fun_smul hπ).measurable
  let μQ := (CanonicalLaw.intrinsicLaw n m hmn).map (reductionMap n m)
  have hProb : IsProbabilityMeasure μQ :=
    inferInstance
  have hMapLaw : HasLaw (reductionMap n m) μQ (CanonicalLaw.intrinsicLaw n m hmn) :=
    ⟨hMeas.aemeasurable, rfl⟩
  refine ⟨μQ, rfl, hProb, hMeas, ?_⟩
  intro Ω _ P _ E hE hLaw
  refine ⟨hMeas.comp hE, hMapLaw.fun_comp hLaw, ?_⟩
  intro N hN X hX ε hε hdim
  have hVal : HasLaw (Subtype.val : Grassmannian n m → Subspace n)
      (CanonicalLaw.ambientLaw n m hmn) (CanonicalLaw.intrinsicLaw n m hmn) :=
    ⟨(CanonicalLaw.measurableEmbedding_val n m).measurable.aemeasurable,
      CanonicalLaw.intrinsic_map_val n m hmn⟩
  have hUniform : UniformRandomSubspace n m P E :=
    (CanonicalLaw.uniform_iff_hasLaw n m hmn P E).mpr
      ⟨hE, hLaw, hVal.fun_comp hLaw⟩
  exact hJL n N (lt_of_lt_of_le hm hmn) hN X hX ε hε m hm hmn hdim Ω P E hUniform

end NumStability.HDP.Contract.NonadaptiveProjectionOperatorLaw
