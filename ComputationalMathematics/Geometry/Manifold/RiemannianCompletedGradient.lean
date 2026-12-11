import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothFieldHilbert
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The actual completed metric gradient and its exact energy pairing

The actual smooth-representative witness in
each existing energy-core vector constructs its gradient in the actual field
Hilbert space. The proved representative independence gives genuine linearity;
the proved gradient norm bound gives a bounded map on the original energy core.
Mathlib's genuine completion extension then defines the gradient on the SAME
energy Hilbert space. Actual smooth Green and completion density give its full
bilinear inner-product identity, not a supplied gradient or Gamma profile.

All original model/tangent/L2/energy norms and the normalized metric volume are
retained, including zero-dimensional models. Bounded field multipliers, exact
nonlinear chain rules, Fisher identification and graph-core/curvature extension
remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianCompletedGradient

open SmoothScalarDensity RiemannianVolumeGluing RiemannianEnergyHilbert
open RiemannianLaplacianL2 RiemannianEnergyPositivePart RiemannianSmoothFieldHilbert
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def coreRepresentative (a : EnergyVector (actualOperator g e)) :
    scalarAlgebra (E := E) (M := M) := Classical.choose a.value.property

private theorem coreRepresentative_spec (a : EnergyVector (actualOperator g e)) :
    smoothInclusion g e (coreRepresentative g e a) =
      (a.value : Lp ℝ 2 (normalizedChartVolume g e)) :=
  Classical.choose_spec a.value.property

set_option backward.isDefEq.respectTransparency false in
private theorem smoothEnergyVector_representative (a : EnergyVector (actualOperator g e)) :
    smoothEnergyVector g e (coreRepresentative g e a) = a := by
  apply EnergyVector.ext
  apply Subtype.ext
  exact coreRepresentative_spec g e a

set_option backward.isDefEq.respectTransparency false in
/-- Actual representative independence and the actual norm bound construct the energy-core gradient CLM. -/
def coreGradient : EnergyVector (actualOperator g e) →L[ℝ] FieldHilbert g e := by
  let L : EnergyVector (actualOperator g e) →ₗ[ℝ] FieldHilbert g e := {
    toFun := fun a => gradientImage (E := E) (M := M) g e (coreRepresentative g e a)
    map_add' := by
      intro a b
      change gradientImage g e (coreRepresentative g e (a + b)) =
        gradientImage g e (coreRepresentative g e a) + gradientImage g e (coreRepresentative g e b)
      rw [← map_add]
      apply gradientImage_eq_of_smoothInclusion_eq g e
      rw [map_add, coreRepresentative_spec, coreRepresentative_spec, coreRepresentative_spec]
      rfl
    map_smul' := by
      intro c a
      change gradientImage g e (coreRepresentative g e (c • a)) =
        c • gradientImage g e (coreRepresentative g e a)
      rw [← map_smul]
      apply gradientImage_eq_of_smoothInclusion_eq g e
      rw [map_smul, coreRepresentative_spec, coreRepresentative_spec]
      rfl }
  refine L.mkContinuous 1 ?_
  intro a
  change ‖gradientImage g e (coreRepresentative g e a)‖ ≤ 1 * ‖a‖
  rw [one_mul]
  have hb := gradientImage_norm_le_energyVector g e (coreRepresentative g e a)
  rw [smoothEnergyVector_representative] at hb
  exact hb

set_option backward.isDefEq.respectTransparency false in
/-- The actual energy-core gradient returns the genuine smooth metric gradient on every smooth vector. -/
theorem coreGradient_on_smooth (f : scalarAlgebra (E := E) (M := M)) :
    coreGradient g e (smoothEnergyVector g e f) = gradientImage g e f := by
  change gradientImage g e (coreRepresentative g e (smoothEnergyVector g e f)) = gradientImage g e f
  apply gradientImage_eq_of_smoothInclusion_eq g e
  exact coreRepresentative_spec g e (smoothEnergyVector g e f)

set_option backward.isDefEq.respectTransparency false in
/-- The original energy-core norm bounds the actual gradient sharply. -/
theorem coreGradient_norm_le (a : EnergyVector (actualOperator g e)) :
    ‖coreGradient g e a‖ ≤ ‖a‖ := by
  change ‖gradientImage g e (coreRepresentative g e a)‖ ≤ ‖a‖
  have hb := gradientImage_norm_le_energyVector g e (coreRepresentative g e a)
  rw [smoothEnergyVector_representative] at hb
  exact hb

set_option backward.isDefEq.respectTransparency false in
/-- The actual bounded gradient extended by genuine completion density, not a totalized supplied operator. -/
def completedGradient : energyHilbert g e →L[ℝ] FieldHilbert g e :=
  (coreGradient g e).extend
    (UniformSpace.Completion.toComplL : EnergyVector (actualOperator g e) →L[ℝ] energyHilbert g e)

set_option backward.isDefEq.respectTransparency false in
/-- Actual density and uniform induction identify the constructed completion extension on the whole core. -/
theorem completedGradient_coe (a : EnergyVector (actualOperator g e)) :
    completedGradient g e (a : energyHilbert g e) = coreGradient g e a := by
  exact ContinuousLinearMap.extend_eq (coreGradient g e)
    (e := (UniformSpace.Completion.toComplL : EnergyVector (actualOperator g e) →L[ℝ] energyHilbert g e))
    (UniformSpace.Completion.denseRange_coe)
    (UniformSpace.Completion.isUniformInducing_coe (EnergyVector (actualOperator g e))) a

/-- The completed gradient is the SAME genuine metric gradient on every original smooth function. -/
theorem completedGradient_on_smooth (f : scalarAlgebra (E := E) (M := M)) :
    completedGradient g e ((smoothEnergyVector g e f : EnergyVector (actualOperator g e)) :
      energyHilbert g e) = gradientImage g e f := by
  rw [completedGradient_coe, coreGradient_on_smooth]

set_option backward.isDefEq.respectTransparency false in
private theorem coreGradient_inner_on_smooth (f h : scalarAlgebra (E := E) (M := M)) :
    inner ℝ (coreGradient g e (smoothEnergyVector g e f))
      (coreGradient g e (smoothEnergyVector g e h)) =
      inner ℝ (smoothEnergyVector g e f) (smoothEnergyVector g e h) -
        inner ℝ (smoothInclusion g e f) (smoothInclusion g e h) := by
  rw [coreGradient_on_smooth, coreGradient_on_smooth, gradientImage_inner]
  have hc := RiemannianDirichletEnergy.dirichletEnergyCore_on_smooth g e f h
  change inner ℝ (smoothEnergyVector g e f) (smoothEnergyVector g e h) =
    (∫ p, (f : M → ℝ) p * (h : M → ℝ) p ∂normalizedChartVolume g e) +
      (∫ p, g.inner p (FiniteModelRiemannianGradient.globalGradient g (f : M → ℝ) p)
        (FiniteModelRiemannianGradient.globalGradient g (h : M → ℝ) p)
          ∂normalizedChartVolume g e) at hc
  rw [hc, inner_smoothInclusion]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Actual normalized Green gives the full bilinear gradient identity on the original energy core. -/
theorem coreGradient_inner (a b : EnergyVector (actualOperator g e)) :
    inner ℝ (coreGradient g e a) (coreGradient g e b) =
      inner ℝ a b - inner ℝ (a.value : Lp ℝ 2 (normalizedChartVolume g e))
        (b.value : Lp ℝ 2 (normalizedChartVolume g e)) := by
  have h := coreGradient_inner_on_smooth g e (coreRepresentative g e a) (coreRepresentative g e b)
  rw [smoothEnergyVector_representative, smoothEnergyVector_representative,
    coreRepresentative_spec, coreRepresentative_spec] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Genuine completion density proves the exact completed bilinear energy identity for ALL energy vectors. -/
theorem completedGradient_inner (u v : energyHilbert g e) :
    inner ℝ (completedGradient g e u) (completedGradient g e v) =
      inner ℝ u v - inner ℝ (energyInclusion g e u) (energyInclusion g e v) := by
  refine UniformSpace.Completion.induction_on₂ u v ?_ ?_
  · exact isClosed_eq
      (((completedGradient g e).continuous.comp continuous_fst).inner
        ((completedGradient g e).continuous.comp continuous_snd))
      ((continuous_fst.inner continuous_snd).sub
        (((energyInclusion g e).continuous.comp continuous_fst).inner
          ((energyInclusion g e).continuous.comp continuous_snd)))
  · intro a b
    have ha : energyInclusion g e (a : energyHilbert g e) =
        (a.value : Lp ℝ 2 (normalizedChartVolume g e)) := completedInclusion_coe (actualOperator g e) a
    have hb : energyInclusion g e (b : energyHilbert g e) =
        (b.value : Lp ℝ 2 (normalizedChartVolume g e)) := completedInclusion_coe (actualOperator g e) b
    rw [completedGradient_coe, completedGradient_coe, UniformSpace.Completion.inner_coe, ha, hb]
    exact coreGradient_inner g e a b

/-- The constructed completed gradient has squared norm exactly the separate actual Dirichlet energy. -/
theorem completedGradient_norm_sq (u : energyHilbert g e) :
    ‖completedGradient g e u‖ ^ 2 = dirichletEnergy g e u := by
  rw [← real_inner_self_eq_norm_sq, completedGradient_inner,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rfl

/-- The SAME original energy Hilbert norm bounds its actual completed gradient. -/
theorem completedGradient_norm_le (u : energyHilbert g e) :
    ‖completedGradient g e u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [completedGradient_norm_sq]
  change ‖u‖ ^ 2 - ‖energyInclusion g e u‖ ^ 2 ≤ ‖u‖ ^ 2
  exact sub_le_self _ (sq_nonneg _)

end NumStability.Geometry.Manifold.RiemannianCompletedGradient
