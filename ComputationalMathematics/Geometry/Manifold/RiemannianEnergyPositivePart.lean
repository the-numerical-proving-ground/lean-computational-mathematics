import ComputationalMathematics.Geometry.Manifold.RiemannianPositivePartEnergy
import ComputationalMathematics.Analysis.InnerProductSpace.HilbertWeakStrongEnergyLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Positivity

/-!
# Actual positive parts in the completed Riemannian energy space

Actual smooth energy density supplies approximants for every vector in the
existing energy completion. The concrete square-root regularizations converge
in the original L2 norm to the genuine `Lp.posPart`, while their actual
gradient energies remain separately bounded. Genuine weak compactness,
adjoint image identification and the supporting pairing inequality construct
an energy vector above that positive part, with the actual Dirichlet bound.
No completed-form contraction, approximation, Markov or separability profile
is supplied. All original finite models including zero and the same actual
normalized volume are retained. Resolvent order and the heat Markov law remain
separate downstream obligations.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianEnergyPositivePart

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianLaplacianL2 RiemannianEnergyHilbert RiemannianPositivePartEnergy
open FiniteModelRiemannianGradient
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion
open NumStability.Analysis.InnerProductSpace.HilbertWeakCompactness
open NumStability.Analysis.InnerProductSpace.HilbertWeakEnergyClosure
open NumStability.Analysis.SpecialFunctions.SmoothPositivePart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual Dirichlet quadratic form on the existing energy completion. -/
def dirichletEnergy (u : energyHilbert g e) : ℝ :=
  ‖u‖ ^ 2 - ‖energyInclusion g e u‖ ^ 2

private def smoothVector (f : scalarAlgebra (E := E) (M := M)) : energyHilbert g e :=
  (smoothEnergyVector g e f : EnergyVector (actualOperator g e))

set_option backward.isDefEq.respectTransparency false in
/-- The separate completed Dirichlet form has its actual gradient-integral value on smooth inputs. -/
theorem dirichletEnergy_smooth (f : scalarAlgebra (E := E) (M := M)) :
    dirichletEnergy g e ((smoothEnergyVector g e f : EnergyVector (actualOperator g e)) :
      energyHilbert g e) =
      ∫ p, g.inner p (globalGradient g (f : M → ℝ) p)
        (globalGradient g (f : M → ℝ) p) ∂normalizedChartVolume g e := by
  have hmass : ‖smoothInclusion g e f‖ ^ 2 =
      ∫ p, (f : M → ℝ) p * (f : M → ℝ) p ∂normalizedChartVolume g e := by
    rw [← real_inner_self_eq_norm_sq, inner_smoothInclusion]
  unfold dirichletEnergy
  rw [UniformSpace.Completion.norm_coe, energyInclusion_on_smooth,
    smoothEnergyVector_norm_sq, hmass]
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem smoothVector_surjective : Function.Surjective (smoothEnergyVector g e) := by
  intro a
  obtain ⟨f, hf⟩ := a.value.property
  refine ⟨f, ?_⟩
  apply EnergyVector.ext
  apply Subtype.ext
  exact hf

set_option backward.isDefEq.respectTransparency false in
private theorem smoothVector_denseRange : DenseRange (smoothVector g e) := by
  exact UniformSpace.Completion.denseRange_coe.comp
    (smoothVector_surjective g e).denseRange
    (UniformSpace.Completion.toComplL : EnergyVector (actualOperator g e) →L[ℝ]
      energyHilbert g e).continuous

set_option backward.isDefEq.respectTransparency false in
private theorem exists_smooth_approximation (u : energyHilbert g e) :
    ∃ f : ℕ → scalarAlgebra (E := E) (M := M),
      Tendsto (fun n => smoothVector g e (f n)) atTop (𝓝 u) := by
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (smoothVector_denseRange g e u)
  choose f hf using hs
  refine ⟨f, ?_⟩
  exact hlim.congr' (Eventually.of_forall fun n => (hf n).symm)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem smoothInclusion_ae (f : scalarAlgebra (E := E) (M := M)) :
    (smoothInclusion g e f : M → ℝ) =ᵐ[normalizedChartVolume g e] (f : M → ℝ) := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
  exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
    (μ := normalizedChartVolume g e) (f : C(M, ℝ))

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem regularization_l2_error (δ : ℝ) (hδ : 0 < δ)
    (f : scalarAlgebra (E := E) (M := M)) :
    ‖smoothInclusion g e (regularizedSmooth δ hδ f) - Lp.posPart (smoothInclusion g e f)‖ ≤
      δ / 2 := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
  have hae : ∀ᵐ p ∂normalizedChartVolume g e,
      ‖(smoothInclusion g e (regularizedSmooth δ hδ f) -
        Lp.posPart (smoothInclusion g e f)) p‖ ≤ δ / 2 := by
    filter_upwards [Lp.coeFn_sub (smoothInclusion g e (regularizedSmooth δ hδ f))
        (Lp.posPart (smoothInclusion g e f)),
      smoothInclusion_ae g e (regularizedSmooth δ hδ f),
      Lp.coeFn_posPart (smoothInclusion g e f), smoothInclusion_ae g e f]
      with p hsub hreg hpos hf
    rw [hsub, Pi.sub_apply, hreg, hpos, hf]
    change ‖regularization δ ((f : M → ℝ) p) - max ((f : M → ℝ) p) 0‖ ≤ δ / 2
    simpa only [Real.norm_eq_abs] using regularization_error_le hδ ((f : M → ℝ) p)
  have h := Lp.norm_le_of_ae_bound (show 0 ≤ δ / 2 by positivity) hae
  simpa [measureUnivNNReal] using h

set_option backward.isDefEq.respectTransparency false in
/-- Genuine smooth density and explicit scalar regularization produce a completed energy
vector above the actual L2 positive part, with the separate actual Dirichlet bound. -/
theorem exists_positivePart_energy (u : energyHilbert g e) :
    ∃ w : energyHilbert g e,
      energyInclusion g e w = Lp.posPart (energyInclusion g e u) ∧
      dirichletEnergy g e w ≤ dirichletEnergy g e u := by
  obtain ⟨f, hf⟩ := exists_smooth_approximation g e u
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := by intro n; dsimp [δ]; positivity
  let s : ℕ → energyHilbert g e := fun n => smoothVector g e (f n)
  let w : ℕ → energyHilbert g e := fun n =>
    smoothVector g e (regularizedSmooth (δ n) (hδ n) (f n))
  have hs : Tendsto s atTop (𝓝 u) := hf
  have hI : Tendsto (fun n => smoothInclusion g e (f n)) atTop
      (𝓝 (energyInclusion g e u)) := by
    simpa only [Function.comp_def, s, smoothVector, energyInclusion_on_smooth] using
      ((energyInclusion g e).continuous.tendsto u).comp hs
  have hdelta : Tendsto (fun n => δ n / 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have herr : Tendsto (fun n => smoothInclusion g e
      (regularizedSmooth (δ n) (hδ n) (f n)) - Lp.posPart (smoothInclusion g e (f n)))
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => regularization_l2_error g e (δ n) (hδ n) (f n)) hdelta
  have hpos := Lp.continuous_posPart.tendsto (energyInclusion g e u) |>.comp hI
  have hstrong : Tendsto (fun n => energyInclusion g e (w n)) atTop
      (𝓝 (Lp.posPart (energyInclusion g e u))) := by
    simpa only [Function.comp_def, w, smoothVector, energyInclusion_on_smooth,
      sub_add_cancel, zero_add] using
      herr.add hpos
  have hnorm : ∀ n, ‖w n‖ ≤ ‖s n‖ := by
    intro n
    simpa only [w, s, smoothVector, UniformSpace.Completion.norm_coe] using
      regularization_smoothEnergyVector_norm_le g e (δ n) (hδ n) (f n)
  have hbounded : ∀ᶠ n in atTop, ‖w n‖ ≤ ‖u‖ + 1 := by
    have hb := (tendsto_order.mp hs.norm).2 (‖u‖ + 1) (by linarith)
    filter_upwards [hb] with n hn
    exact (hnorm n).trans hn.le
  have henergy : ∀ n, dirichletEnergy g e (w n) ≤ dirichletEnergy g e (s n) := by
    intro n
    dsimp only [w, s, smoothVector]
    rw [dirichletEnergy_smooth, dirichletEnergy_smooth]
    exact (regularization_gradient_energy_integral_le g e (δ n) (hδ n) (f n)).2.2
  have henergy_lim : Tendsto (fun n => dirichletEnergy g e (s n)) atTop
      (𝓝 (dirichletEnergy g e u)) :=
    (hs.norm.pow 2).sub ((((energyInclusion g e).continuous.tendsto u).comp hs).norm.pow 2)
  obtain ⟨z, _hz, hcluster⟩ := exists_weakCluster_mem_ball atTop w (‖u‖ + 1) hbounded
  obtain ⟨U, hU, hweak⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hstrongU := hstrong.mono_left hU
  have himage := image_eq_of_weak_strong_tendsto (U : Filter ℕ) (energyInclusion g e) w z
    (Lp.posPart (energyInclusion g e u)) hweak hstrongU
  have hinner := tendsto_inner_of_weakRiesz (U : Filter ℕ) w z z hweak
  have hlim : Tendsto (fun n => 2 * inner ℝ (w n) z - ‖z‖ ^ 2 -
      ‖energyInclusion g e (w n)‖ ^ 2) (U : Filter ℕ)
      (𝓝 (2 * inner ℝ z z - ‖z‖ ^ 2 - ‖Lp.posPart (energyInclusion g e u)‖ ^ 2)) :=
    ((tendsto_const_nhds.mul hinner).sub tendsto_const_nhds).sub (hstrongU.norm.pow 2)
  have hsupport : ∀ᶠ n in (U : Filter ℕ),
      2 * inner ℝ (w n) z - ‖z‖ ^ 2 - ‖energyInclusion g e (w n)‖ ^ 2 ≤
        dirichletEnergy g e (s n) := by
    apply Eventually.of_forall
    intro n
    have hsq := sq_nonneg ‖w n - z‖
    rw [norm_sub_sq_real] at hsq
    have he := henergy n
    dsimp only [dirichletEnergy] at he ⊢
    linarith only [hsq, he]
  have hlimit := le_of_tendsto_of_tendsto hlim (henergy_lim.mono_left hU) hsupport
  rw [real_inner_self_eq_norm_sq] at hlimit
  refine ⟨z, himage, ?_⟩
  change ‖z‖ ^ 2 - ‖energyInclusion g e z‖ ^ 2 ≤ dirichletEnergy g e u
  rw [himage]
  linarith only [hlimit]

/-- The actual completed-energy positive part, chosen from the proved existence theorem. -/
def positivePartEnergy (u : energyHilbert g e) : energyHilbert g e :=
  Classical.choose (exists_positivePart_energy g e u)

/-- The constructed vector represents the genuine existing L2 positive part. -/
theorem positivePartEnergy_image (u : energyHilbert g e) :
    energyInclusion g e (positivePartEnergy g e u) = Lp.posPart (energyInclusion g e u) :=
  (Classical.choose_spec (exists_positivePart_energy g e u)).1

/-- The separate actual Dirichlet quadratic form contracts on the completed positive part. -/
theorem positivePartEnergy_dirichlet_le (u : energyHilbert g e) :
    dirichletEnergy g e (positivePartEnergy g e u) ≤ dirichletEnergy g e u :=
  (Classical.choose_spec (exists_positivePart_energy g e u)).2

set_option backward.isDefEq.respectTransparency false in
/-- The completed positive part contracts the existing energy norm as a derived consequence. -/
theorem positivePartEnergy_norm_le (u : energyHilbert g e) :
    ‖positivePartEnergy g e u‖ ≤ ‖u‖ := by
  have hpos : ‖Lp.posPart (energyInclusion g e u)‖ ≤ ‖energyInclusion g e u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_posPart (energyInclusion g e u)] with p hp
    rw [hp]
    by_cases hx : 0 ≤ energyInclusion g e u p
    · rw [max_eq_left hx]
    · rw [max_eq_right (le_of_not_ge hx), norm_zero]
      exact norm_nonneg _
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hpos
  have he := positivePartEnergy_dirichlet_le g e u
  unfold dirichletEnergy at he
  rw [positivePartEnergy_image] at he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [he, hsq]

end NumStability.Geometry.Manifold.RiemannianEnergyPositivePart
