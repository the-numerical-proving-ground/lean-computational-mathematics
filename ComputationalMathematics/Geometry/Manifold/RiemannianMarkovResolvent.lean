import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyPositivePart
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatMean
import ComputationalMathematics.Analysis.InnerProductSpace.ContractiveInclusionResolvent
import Mathlib.Tactic.LinearCombination

/-!
# Actual positive variational resolvents for normalized Riemannian volume

The actual energy inclusion discharges every contractivity premise of the
genuine all-step Lax--Milgram constructor. Actual completed positive-part
energy contraction and the genuine L2 distance-projection inequality prove
positivity by variational minimization and coercivity. Actual step-one unit
fixing proves unit fixing for every positive step. Linearity and positivity
then prove preservation of the actual AE unit interval. No positivity,
Markov, unit, variational, approximation or measure profile is supplied.
All original finite models including zero, norms and the actual normalized
volume are retained. Identification of these actual resolvents with CFC
rational multipliers and transfer of order to the actual heat remain separate.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianMarkovResolvent

open RiemannianVolumeGluing RiemannianVolumeMass RiemannianEnergyHilbert
open RiemannianEnergyPositivePart RiemannianHeatMean RiemannianResolvent
open NumStability.Analysis.InnerProductSpace.ContractiveInclusionResolvent

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem positivePart_distance_scalar (a b : ℝ) (hb : 0 ≤ b) :
    |max a 0 - b| ≤ |a - b| := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
  · have ha' : a ≤ 0 := le_of_not_ge ha
    rw [max_eq_right ha', zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (sub_nonpos.mpr (ha'.trans hb))]
    linarith

private theorem positivePart_distance_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (q f : Lp ℝ 2 μ) (hf : ∀ᵐ p ∂μ, 0 ≤ f p) :
    ‖Lp.posPart q - f‖ ≤ ‖q - f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (Lp.posPart q) f, Lp.coeFn_sub q f,
    Lp.coeFn_posPart q, hf] with p hsub1 hsub2 hpos hp
  rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hpos]
  simpa only [Real.norm_eq_abs] using positivePart_distance_scalar (q p) (f p) hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  normalizedChartVolume_probability g e

/-- Actual all-step energy solutions, with inclusion contractivity proved by the actual metric. -/
def metricEnergySolution (h : ℝ) (hh : 0 < h) :
    Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ] energyHilbert g e :=
  energySolution (energyInclusion g e) (energyInclusion_norm_le g e) h hh

/-- The actual all-positive-step bounded resolvent on the SAME original normalized L2 space. -/
def metricStepResolvent (h : ℝ) (hh : 0 < h) :
    Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ] Lp ℝ 2 (normalizedChartVolume g e) :=
  stepResolvent (energyInclusion g e) (energyInclusion_norm_le g e) h hh

/-- The actual all-step variational law, with no caller form or solution premise. -/
theorem metricEnergySolution_variational (h : ℝ) (hh : 0 < h)
    (f : Lp ℝ 2 (normalizedChartVolume g e)) (w : energyHilbert g e) :
    h * inner ℝ (metricEnergySolution g e h hh f) w +
      (1 - h) * inner ℝ (energyInclusion g e (metricEnergySolution g e h hh f))
        (energyInclusion g e w) = inner ℝ f (energyInclusion g e w) := by
  exact (stepForm_apply _ _ _ _).symm.trans
    (energySolution_variational (energyInclusion g e) (energyInclusion_norm_le g e) h hh f w)

/-- Original target-norm contraction, with the genuine metric inclusion premise discharged. -/
theorem metricStepResolvent_norm_le (h : ℝ) (hh : 0 < h)
    (f : Lp ℝ 2 (normalizedChartVolume g e)) :
    ‖metricStepResolvent g e h hh f‖ ≤ ‖f‖ :=
  stepResolvent_norm_le (energyInclusion g e) (energyInclusion_norm_le g e) h hh f

private def objective (h : ℝ) (f : Lp ℝ 2 (normalizedChartVolume g e))
    (u : energyHilbert g e) : ℝ :=
  h * dirichletEnergy g e u + ‖energyInclusion g e u - f‖ ^ 2

private theorem objective_gap (h : ℝ) (hh : 0 < h)
    (f : Lp ℝ 2 (normalizedChartVolume g e)) (y : energyHilbert g e) :
    stepForm (energyInclusion g e) h (y - metricEnergySolution g e h hh f)
      (y - metricEnergySolution g e h hh f) =
      objective g e h f y - objective g e h f (metricEnergySolution g e h hh f) := by
  let x := metricEnergySolution g e h hh f
  let J := energyInclusion g e
  change stepForm J h (y - x) (y - x) =
    (h * (‖y‖ ^ 2 - ‖J y‖ ^ 2) + ‖J y - f‖ ^ 2) -
      (h * (‖x‖ ^ 2 - ‖J x‖ ^ 2) + ‖J x - f‖ ^ 2)
  have hv := metricEnergySolution_variational g e h hh f (y - x)
  change h * inner ℝ x (y - x) + (1 - h) * inner ℝ (J x) (J (y - x)) =
    inner ℝ f (J (y - x)) at hv
  simp only [map_sub, inner_sub_right, real_inner_self_eq_norm_sq] at hv
  rw [stepForm_apply J h (y - x) (y - x)]
  simp only [real_inner_self_eq_norm_sq, map_sub, norm_sub_sq_real]
  rw [real_inner_comm x y]
  have hJ : inner ℝ (J y) (J x) = inner ℝ (J x) (J y) :=
    real_inner_comm (F := Lp ℝ 2 (normalizedChartVolume g e)) (J x) (J y)
  have hFy : inner ℝ (J y) f = inner ℝ f (J y) :=
    real_inner_comm (F := Lp ℝ 2 (normalizedChartVolume g e)) f (J y)
  have hFx : inner ℝ (J x) f = inner ℝ f (J x) :=
    real_inner_comm (F := Lp ℝ 2 (normalizedChartVolume g e)) f (J x)
  have hJscaled : (1 - h) * inner ℝ (J y) (J x) =
      (1 - h) * inner ℝ (J x) (J y) :=
    congrArg (fun r : ℝ => (1 - h) * r) hJ
  dsimp only [J] at hv hJscaled hFy hFx ⊢
  linear_combination (-2) * hv - 2 * hJscaled + 2 * hFy - 2 * hFx

private theorem objective_minimizer_unique (h : ℝ) (hh : 0 < h)
    (f : Lp ℝ 2 (normalizedChartVolume g e)) (y : energyHilbert g e)
    (hy : objective g e h f y ≤ objective g e h f (metricEnergySolution g e h hh f)) :
    y = metricEnergySolution g e h hh f := by
  have hgap : stepForm (energyInclusion g e) h (y - metricEnergySolution g e h hh f)
      (y - metricEnergySolution g e h hh f) ≤ 0 := by
    rw [objective_gap]
    exact sub_nonpos.mpr hy
  obtain ⟨c, hc, hcoercive⟩ := stepForm_coercive (energyInclusion g e)
    (energyInclusion_norm_le g e) h hh
  have hb := (hcoercive (y - metricEnergySolution g e h hh f)).trans hgap
  by_contra hne
  have hd : 0 < ‖y - metricEnergySolution g e h hh f‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact not_lt_of_ge hb (mul_pos (mul_pos hc hd) hd)

/-- Genuine positive-part contraction and variational minimality prove positivity of every
actual step resolvent. No order-preservation hypothesis is supplied. -/
theorem metricStepResolvent_nonneg (h : ℝ) (hh : 0 < h)
    (f : Lp ℝ 2 (normalizedChartVolume g e))
    (hf : ∀ᵐ p ∂normalizedChartVolume g e, 0 ≤ f p) :
    ∀ᵐ p ∂normalizedChartVolume g e, 0 ≤ metricStepResolvent g e h hh f p := by
  let x := metricEnergySolution g e h hh f
  let y := positivePartEnergy g e x
  have himage : energyInclusion g e y = Lp.posPart (energyInclusion g e x) :=
    positivePartEnergy_image g e x
  have he := positivePartEnergy_dirichlet_le g e x
  have hd : ‖energyInclusion g e y - f‖ ≤ ‖energyInclusion g e x - f‖ := by
    rw [himage]
    exact positivePart_distance_l2 _ f hf
  have hobj : objective g e h f y ≤ objective g e h f x := by
    exact add_le_add (mul_le_mul_of_nonneg_left he hh.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hd)
  have hyx : y = x := objective_minimizer_unique g e h hh f y hobj
  have hfixed : metricStepResolvent g e h hh f = Lp.posPart (metricStepResolvent g e h hh f) := by
    change energyInclusion g e x = Lp.posPart (energyInclusion g e x)
    exact (congrArg (energyInclusion g e) hyx).symm.trans himage
  have hp : ∀ᵐ p ∂normalizedChartVolume g e,
      0 ≤ Lp.posPart (metricStepResolvent g e h hh f) p := by
    filter_upwards [Lp.coeFn_posPart (metricStepResolvent g e h hh f)] with p hp
    rw [hp]
    exact le_max_right _ _
  simpa only [← hfixed] using hp

set_option backward.isDefEq.respectTransparency false in
/-- Actual Mean11 step-one unit fixing and adjoint duality prove unit fixing for ALL h>0. -/
theorem metricStepResolvent_unit (h : ℝ) (hh : 0 < h) :
    metricStepResolvent g e h hh (realUnit g e) = realUnit g e := by
  have hfixed : energyInclusion g e
      ((energyInclusion g e).adjoint (realUnit g e)) = realUnit g e := by
    change metricResolvent g e (realUnit g e) = realUnit g e
    exact metricResolvent_unit g e
  exact stepResolvent_fixed_of_step_one_fixed (energyInclusion g e)
    (energyInclusion_norm_le g e) h hh (realUnit g e) hfixed

/-- Genuine linearity, derived positivity and actual all-step unit fixing preserve the
actual normalized-volume unit interval. No Markov callback appears as a premise. -/
theorem metricStepResolvent_unitInterval (h : ℝ) (hh : 0 < h)
    (f : Lp ℝ 2 (normalizedChartVolume g e))
    (hf : ∀ᵐ p ∂normalizedChartVolume g e, 0 ≤ f p ∧ f p ≤ 1) :
    ∀ᵐ p ∂normalizedChartVolume g e,
      0 ≤ metricStepResolvent g e h hh f p ∧ metricStepResolvent g e h hh f p ≤ 1 := by
  have hone : (realUnit g e : M → ℝ) =ᵐ[normalizedChartVolume g e] fun _ => 1 :=
    Lp.coeFn_const (p := 2) (μ := normalizedChartVolume g e) (c := (1 : ℝ))
  have hnonneg : ∀ᵐ p ∂normalizedChartVolume g e, 0 ≤ f p := hf.mono fun _ hp => hp.1
  have hdiff : ∀ᵐ p ∂normalizedChartVolume g e, 0 ≤ (realUnit g e - f) p := by
    filter_upwards [hf, Lp.coeFn_sub (realUnit g e) f, hone] with p hp hsub hu
    rw [hsub, Pi.sub_apply, hu]
    exact sub_nonneg.mpr hp.2
  have hlo := metricStepResolvent_nonneg g e h hh f hnonneg
  have hhi := metricStepResolvent_nonneg g e h hh (realUnit g e - f) hdiff
  have heq : metricStepResolvent g e h hh (realUnit g e - f) =
      realUnit g e - metricStepResolvent g e h hh f := by
    rw [map_sub, metricStepResolvent_unit]
  rw [heq] at hhi
  filter_upwards [hlo, hhi, Lp.coeFn_sub (realUnit g e)
    (metricStepResolvent g e h hh f), hone] with p hp hq hsub hu
  rw [hsub, Pi.sub_apply, hu] at hq
  exact ⟨hp, by linarith⟩

end NumStability.Geometry.Manifold.RiemannianMarkovResolvent
