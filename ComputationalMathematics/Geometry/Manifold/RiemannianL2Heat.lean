import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeat
import ComputationalMathematics.Geometry.Manifold.RiemannianComplexResolvent

/-!
# The actual complex L2 semigroup of the Riemannian energy resolvent

The actual metric and actual normalized metric volume construct the resolvent;
its positivity, norm bound, dense image and nontrivial probability L2 space
supply every premise of the genuine complex functional calculus construction.
The resulting concrete operators obey the semigroup law, are Hermitian
contractions and have jointly continuous nonnegative-time action. No heat-flow
profile is supplied. Real-subspace invariance, pointwise Markov properties,
spatial regularity and concentration remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold NNReal
namespace NumStability.Geometry.Manifold.RiemannianL2Heat
open RiemannianVolumeGluing RiemannianComplexResolvent
open NumStability.Analysis.InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : Nontrivial (Lp ℂ 2 (normalizedChartVolume g e)) := complexL2_nontrivial g e

/-- Actual continuous functional calculus of the actual geometric resolvent. -/
def complexMetricHeat (t : ℝ) : Lp ℂ 2 (normalizedChartVolume g e) →L[ℂ]
    Lp ℂ 2 (normalizedChartVolume g e) := DirichletCFCHeat.heat (complexMetricResolvent g e) t

set_option backward.isDefEq.respectTransparency false in
/-- Proved actual positivity and continuity exclude totalized fallback. -/
theorem complexMetricHeat_eq_cfcHom (t : ℝ) :
    complexMetricHeat g e t =
      cfcHom (R := ℝ) (complexMetricResolvent_isPositive g e).isSelfAdjoint
        ⟨fun r : spectrum ℝ (complexMetricResolvent g e) => DirichletHeatMultiplier.multiplier t r,
          (DirichletHeatMultiplier.multiplier_continuous t).continuousOn.domRestrict⟩ :=
  DirichletCFCHeat.heat_eq_cfcHom (complexMetricResolvent g e)
    (complexMetricResolvent_isPositive g e) t

/-- Actual time zero is the identity of the same normalized complex L2 space. -/
theorem complexMetricHeat_zero : complexMetricHeat g e 0 = 1 :=
  DirichletCFCHeat.heat_zero (complexMetricResolvent g e) (complexMetricResolvent_isPositive g e)

/-- The actual geometric operators form a nonnegative-time semigroup. -/
theorem complexMetricHeat_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    complexMetricHeat g e (s + t) = complexMetricHeat g e s * complexMetricHeat g e t :=
  DirichletCFCHeat.heat_add (complexMetricResolvent g e) hs ht

/-- Every actual geometric heat operator is Hermitian. -/
theorem complexMetricHeat_isSelfAdjoint (t : ℝ) : IsSelfAdjoint (complexMetricHeat g e t) :=
  DirichletCFCHeat.heat_isSelfAdjoint (complexMetricResolvent g e) t

/-- Genuine geometric positivity and the exact norm bound imply contraction. -/
theorem complexMetricHeat_opNorm_le_one {t : ℝ} (ht : 0 ≤ t) : ‖complexMetricHeat g e t‖ ≤ 1 :=
  DirichletCFCHeat.norm_heat_le_one (complexMetricResolvent g e)
    (complexMetricResolvent_isPositive g e) (complexMetricResolvent_opNorm_le_one g e) ht

/-- Contraction holds in the existing actual L2 norm. -/
theorem complexMetricHeat_norm_le {t : ℝ} (ht : 0 ≤ t)
    (u : Lp ℂ 2 (normalizedChartVolume g e)) : ‖complexMetricHeat g e t u‖ ≤ ‖u‖ := by
  calc
    _ ≤ ‖complexMetricHeat g e t‖ * ‖u‖ := (complexMetricHeat g e t).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (complexMetricHeat_opNorm_le_one g e ht) (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- The actual geometric heat action is jointly continuous for nonnegative time. -/
theorem complexMetricHeat_jointContinuous :
    Continuous (fun p : ℝ≥0 × Lp ℂ 2 (normalizedChartVolume g e) => complexMetricHeat g e p.1 p.2) :=
  DirichletCFCHeat.heat_jointContinuous (complexMetricResolvent g e)
    (complexMetricResolvent_isPositive g e) (complexMetricResolvent_opNorm_le_one g e)
    (complexMetricResolvent_denseRange g e)

/-- Every actual L2 vector has a strongly continuous actual heat orbit. -/
theorem complexMetricHeat_stronglyContinuous (u : Lp ℂ 2 (normalizedChartVolume g e)) :
    Continuous (fun t : ℝ≥0 => complexMetricHeat g e t u) :=
  DirichletCFCHeat.heat_stronglyContinuous (complexMetricResolvent g e)
    (complexMetricResolvent_isPositive g e) (complexMetricResolvent_opNorm_le_one g e)
    (complexMetricResolvent_denseRange g e) u

end NumStability.Geometry.Manifold.RiemannianL2Heat
