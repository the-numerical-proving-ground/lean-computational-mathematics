import ComputationalMathematics.Analysis.PartialDifferentialEquations.FriedrichsCommutatorStrong
import Mathlib.MeasureTheory.Function.Holder

/-!
# Divergence-form mollification on the original Haar L2 space

The compact-test weak derivative of the actual input is used directly against
the translated compact kernel. Thus a derivative of its convolution equals the
convolution of its actual weak derivative, without H2. Genuine Holder on the
existing Haar L2 and L-infinity spaces constructs multiplication by a compact
continuous coefficient. Its lower-order convolution commutator tends strongly
to zero by actual Haar mollification. The existing first-order Friedrichs
commutator then gives the divergence-form residual, with every product-rule
term and distributional sign explicit.

Directions are any finite family in the original model space. In particular
an empty finite coordinate family gives the zero operator/residual. No model,
Haar, Lp norm or scalar instance is replaced; Haar need not be a probability.
The final geometric specialization must derive the weak input identity from
the genuine energy-coordinate readout. No bounded graph approximation, cutoff
source formula, partition contact, nonlinear chain, Fisher, heat regularity,
LSI or source-concentration conclusion is asserted here.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff ENNReal BigOperators Convolution

namespace NumStability.Analysis.PartialDifferentialEquations.DivergenceMollifierCommutator

open FriedrichsCommutator FriedrichsKernelDilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Literal right convolution, including its actual chosen input representative. -/
def mollify (ρ : E → ℝ) (w : Lp ℝ 2 μ) (x : E) : ℝ :=
  ∫ y, w y * ρ (x - y) ∂μ

/-- Ordinary distributional weak directional derivative, tested on every
actual smooth compact test. This is not a convergence or regularity callback. -/
def WeakDerivative (w v : Lp ℝ 2 μ) (e : E) : Prop :=
  ∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ y, w y * fderiv ℝ ψ y e ∂μ) = -(∫ y, v y * ψ y ∂μ)

private theorem mollify_smooth (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hcρ : HasCompactSupport ρ) (w : Lp ℝ 2 μ) :
    ContDiff ℝ ∞ (mollify μ ρ w) := by
  exact hcρ.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    ((Lp.memLp w).locallyIntegrable (by norm_num)) hρ

private theorem compact_product_integrable (w : Lp ℝ 2 μ) (f : E → ℝ)
    (hf : Continuous f) (hcf : HasCompactSupport f) :
    Integrable (fun y => w y * f y) μ := by
  simpa only [smul_eq_mul, mul_comm] using
    ((Lp.memLp w).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hf hcf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem translated_kernel_derivative (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (e x y : E) :
    fderiv ℝ (fun z => ρ (x - z)) y e = -fderiv ℝ ρ (x - y) e := by
  have h := kernelTest_fderiv_apply (fun _ : E => (1 : ℝ)) ρ contDiff_const hρ e x y
  have htest : kernelTest (fun _ : E => (1 : ℝ)) ρ x = fun z => ρ (x - z) := by
    funext z
    exact one_mul _
  have hconstant : fderiv ℝ (fun _ : E => (1 : ℝ)) y = 0 :=
    fderiv_const_apply (𝕜 := ℝ) (x := y) (1 : ℝ)
  rw [htest, hconstant] at h
  have hzero : fderiv ℝ (fun z => ρ (x - z)) y e =
      (0 : ℝ) - fderiv ℝ ρ (x - y) e := by
    simpa only [zero_apply, zero_mul, one_mul] using h
  exact hzero.trans (zero_sub _)

/-- Actual weak IBP against the translated compact kernel gives the derivative
of convolution. No second derivative, H1 oracle or representative smoothness is assumed. -/
theorem mollified_fderiv_eq_of_weak (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hcρ : HasCompactSupport ρ) (w v : Lp ℝ 2 μ) (e : E)
    (hv : WeakDerivative μ w v e) (x : E) :
    fderiv ℝ (mollify μ ρ w) x e = mollify μ ρ v x := by
  have ht : ContDiff ℝ ∞ (fun y => ρ (x - y)) :=
    hρ.comp (contDiff_const.sub contDiff_id)
  have htc : HasCompactSupport (fun y => ρ (x - y)) :=
    hcρ.comp_homeomorph (Homeomorph.subLeft x)
  have hw := hv (fun y => ρ (x - y)) ht htc
  have he : (fun y => w y * fderiv ℝ (fun z => ρ (x - z)) y e) =
      fun y => -(w y * fderiv ℝ ρ (x - y) e) := by
    funext y
    rw [translated_kernel_derivative ρ hρ e x y, mul_neg]
  rw [he, integral_neg] at hw
  change fderiv ℝ (fun z => ∫ y, w y * ρ (z - y) ∂μ) x e = _
  rw [mollified_fderiv_apply μ ρ hρ hcρ w x e]
  exact neg_injective hw

private def compactInfinity (b : E → ℝ) (hb : Continuous b)
    (hcb : HasCompactSupport b) : Lp ℝ ∞ μ := by
  let C : ℝ := (hb.bounded_above_of_compact_support hcb).choose
  have hC : ∀ x, ‖b x‖ ≤ C :=
    (hb.bounded_above_of_compact_support hcb).choose_spec
  exact (memLp_top_of_bound hb.aestronglyMeasurable C
    (Eventually.of_forall hC)).toLp b

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsAddHaarMeasure μ] in
private theorem compactInfinity_ae (b : E → ℝ) (hb : Continuous b)
    (hcb : HasCompactSupport b) :
    (compactInfinity μ b hb hcb : E → ℝ) =ᵐ[μ] b := by
  unfold compactInfinity
  exact MemLp.coeFn_toLp _

/-- Actual Holder multiplier on the ORIGINAL Haar L2 space. Compactness derives
boundedness; the measure is not assumed finite or a probability. -/
def compactMultiplier (b : E → ℝ) (hb : Continuous b) (hcb : HasCompactSupport b) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let B := compactInfinity μ b hb hcb
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := fun w => (B • w : Lp ℝ 2 μ)
    map_add' := fun u v => Lp.add_smul B u v
    map_smul' := fun c u => (Lp.smul_comm c B u).symm }
  exact L.mkContinuous ‖B‖ (fun w => Lp.norm_smul_le (r := (2 : ℝ≥0∞)) B w)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsAddHaarMeasure μ] in
private theorem compactMultiplier_ae (b : E → ℝ) (hb : Continuous b)
    (hcb : HasCompactSupport b) (w : Lp ℝ 2 μ) :
    (compactMultiplier μ b hb hcb w : E → ℝ) =ᵐ[μ] fun y => b y * w y := by
  filter_upwards [Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞))
    (compactInfinity μ b hb hcb) w, compactInfinity_ae μ b hb hcb] with y hy hb'
  change (compactInfinity μ b hb hcb • w : Lp ℝ 2 μ) y = b y * w y
  change (compactInfinity μ b hb hcb • w : Lp ℝ 2 μ) y =
    compactInfinity μ b hb hcb y * w y at hy
  rw [hy, hb']

/-- The literal zeroth-order coefficient commutator, before passage to L2 classes. -/
def zerothRaw (b ρ : E → ℝ) (w : Lp ℝ 2 μ) (x : E) : ℝ :=
  b x * mollify μ ρ w x - ∫ y, b y * w y * ρ (x - y) ∂μ

variable (κ : E → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
  (hκ0 : ∀ x, 0 ≤ κ x) (hκ1 : (∫ x, κ x ∂μ) = 1)

/-- An actual difference of two constructed original-L2 vectors, not a supplied
lower-order commutator action or convergence profile. -/
def zerothClass (b : E → ℝ) (hb : Continuous b) (hcb : HasCompactSupport b)
    (k : ℕ) (w : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  compactMultiplier μ b hb hcb (HaarMollificationL2.mollifier μ κ hκ hcκ hκ0 hκ1 k w) -
    HaarMollificationL2.mollifier μ κ hκ hcκ hκ0 hκ1 k
      (compactMultiplier μ b hb hcb w)

private theorem zerothClass_ae (b : E → ℝ) (hb : Continuous b)
    (hcb : HasCompactSupport b) (k : ℕ) (w : Lp ℝ 2 μ) :
    (zerothClass μ κ hκ hcκ hκ0 hκ1 b hb hcb k w : E → ℝ) =ᵐ[μ]
      zerothRaw μ b (HaarMollificationL2.kernel κ k) w := by
  let J := HaarMollificationL2.mollifier μ κ hκ hcκ hκ0 hκ1 k
  let B := compactMultiplier μ b hb hcb
  have he : ∀ x, mollify μ (HaarMollificationL2.kernel κ k) (B w) x =
      ∫ y, b y * w y * HaarMollificationL2.kernel κ k (x - y) ∂μ := by
    intro x
    apply integral_congr_ae
    filter_upwards [compactMultiplier_ae μ b hb hcb w] with y hy
    rw [hy]
  filter_upwards [Lp.coeFn_sub (B (J w)) (J (B w)),
    compactMultiplier_ae μ b hb hcb (J w),
    HaarMollificationL2.mollifier_ae μ κ hκ hcκ hκ0 hκ1 k w,
    HaarMollificationL2.mollifier_ae μ κ hκ hcκ hκ0 hκ1 k (B w)] with x hs hB hJ hBJ
  change (B (J w) - J (B w)) x = _
  change (B (J w) - J (B w)) x = B (J w) x - J (B w) x at hs
  change J w x = mollify μ (HaarMollificationL2.kernel κ k) w x at hJ
  change J (B w) x = mollify μ (HaarMollificationL2.kernel κ k) (B w) x at hBJ
  rw [hs, hB, hJ, hBJ, he]
  rfl

/-- Genuine Holder multiplication and genuine strong mollification give strong
zero for the lower-order coefficient commutator, for EVERY fixed Haar-L2 input. -/
theorem zerothClass_tendsto_zero (b : E → ℝ) (hb : Continuous b)
    (hcb : HasCompactSupport b) (w : Lp ℝ 2 μ) :
    Tendsto (fun k => zerothClass μ κ hκ hcκ hκ0 hκ1 b hb hcb k w)
      atTop (𝓝 0) := by
  have hleft : Tendsto
      (fun k => compactMultiplier μ b hb hcb
        (HaarMollificationL2.mollifier μ κ hκ hcκ hκ0 hκ1 k w))
      atTop (𝓝 (compactMultiplier μ b hb hcb w)) :=
    (compactMultiplier μ b hb hcb).continuous.continuousAt.tendsto.comp
      (HaarMollificationL2.mollifier_tendsto μ κ hκ hcκ hκ0 hκ1 w)
  have hright := HaarMollificationL2.mollifier_tendsto μ κ hκ hcκ hκ0 hκ1
    (compactMultiplier μ b hb hcb w)
  have hsub : Tendsto
      (fun k => zerothClass μ κ hκ hcκ hκ0 hκ1 b hb hcb k w) atTop
      (𝓝 (compactMultiplier μ b hb hcb w - compactMultiplier μ b hb hcb w)) :=
    hleft.sub hright
  have heq : compactMultiplier μ b hb hcb w - compactMultiplier μ b hb hcb w =
      (0 : Lp ℝ 2 μ) := sub_self _
  erw [heq] at hsub
  exact hsub

variable {ι : Type*} [Fintype ι] [decidableι : DecidableEq ι]

/-- The literal classical divergence-form operator along the given coordinate
directions. It will be applied only to genuinely smooth convolutions. -/
def divergenceOperator (A : ι → ι → E → ℝ) (d : ι → E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ j, ∑ i, fderiv ℝ (fun y => A i j y * fderiv ℝ f y (d j)) x (d i)

/-- Actual distributional div(A V), defined solely by compact-test IBP. -/
def weakFlux (A : ι → ι → E → ℝ) (d : ι → E) (V : ι → Lp ℝ 2 μ)
    (ψ : E → ℝ) : ℝ :=
  -(∑ j, ∑ i, ∫ y, A i j y * V j y * fderiv ℝ ψ y (d i) ∂μ)

/-- The actual first-order coefficient in the nondivergence expansion. -/
def drift (A : ι → ι → E → ℝ) (d : ι → E) (j : ι) (x : E) : ℝ :=
  ∑ i, fderiv ℝ (A i j) x (d i)

private theorem pair_integrable (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (w : Lp ℝ 2 μ) (e x : E) :
    Integrable (fun y => a y * w y * fderiv ℝ ρ (x - y) e) μ ∧
    Integrable (fun y => fderiv ℝ a y e * w y * ρ (x - y)) μ := by
  have hd : Continuous (fun y => fderiv ℝ ρ (x - y) e) :=
    ((hρ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id)
  have hdc : HasCompactSupport (fun y => fderiv ℝ ρ (x - y) e) :=
    (hcρ.fderiv_apply ℝ e).comp_homeomorph (Homeomorph.subLeft x)
  have hb : Continuous (fun y => fderiv ℝ a y e) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have ht : Continuous (fun y => ρ (x - y)) :=
    hρ.continuous.comp (continuous_const.sub continuous_id)
  have htc : HasCompactSupport (fun y => ρ (x - y)) :=
    hcρ.comp_homeomorph (Homeomorph.subLeft x)
  constructor
  · have hi := compact_product_integrable μ w
      (fun y => a y * fderiv ℝ ρ (x - y) e) (ha.continuous.mul hd) hdc.mul_left
    apply hi.congr
    exact Eventually.of_forall (fun y => by ring)
  · have hi := compact_product_integrable μ w
      (fun y => fderiv ℝ a y e * ρ (x - y)) (hb.mul ht) htc.mul_left
    apply hi.congr
    exact Eventually.of_forall (fun y => by ring)

private theorem firstOrder_split (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (w : Lp ℝ 2 μ) (e x : E) :
    commutator μ a ρ w e x =
      a x * fderiv ℝ (mollify μ ρ w) x e -
        (∫ y, a y * w y * fderiv ℝ ρ (x - y) e ∂μ) +
        (∫ y, fderiv ℝ a y e * w y * ρ (x - y) ∂μ) := by
  obtain ⟨hF, hB⟩ := pair_integrable μ a ρ ha hρ hcρ w e x
  have he : (fun y => w y * fderiv ℝ (kernelTest a ρ x) y e) =
      fun y => (fderiv ℝ a y e * w y * ρ (x - y)) -
        (a y * w y * fderiv ℝ ρ (x - y) e) := by
    funext y
    rw [kernelTest_fderiv_apply a ρ ha hρ e x y]
    ring
  unfold FriedrichsCommutator.commutator weakDirectional
  rw [he, integral_sub hB hF]
  change a x * (∫ y, w y * fderiv ℝ ρ (x - y) e ∂μ) - _ = _
  rw [show fderiv ℝ (mollify μ ρ w) x e =
    ∫ y, w y * fderiv ℝ ρ (x - y) e ∂μ from
      mollified_fderiv_apply μ ρ hρ hcρ w x e]
  ring

private theorem pair_identity (a ρ : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (w v : Lp ℝ 2 μ) (e q : E) (hv : WeakDerivative μ w v q) (x : E) :
    fderiv ℝ (fun y => a y * fderiv ℝ (mollify μ ρ w) y q) x e -
        (∫ y, a y * v y * fderiv ℝ ρ (x - y) e ∂μ) =
      commutator μ a ρ v e x + zerothRaw μ (fun y => fderiv ℝ a y e) ρ v x := by
  have hfun : (fun y => fderiv ℝ (mollify μ ρ w) y q) = mollify μ ρ v := by
    funext y
    exact mollified_fderiv_eq_of_weak μ ρ hρ hcρ w v q hv y
  have hproduct : (fun y => a y * fderiv ℝ (mollify μ ρ w) y q) =
      fun y => a y * mollify μ ρ v y := by
    funext y
    exact congrArg (fun t : ℝ => a y * t) (congrFun hfun y)
  rw [hproduct]
  rw [fderiv_fun_mul ((ha.differentiable (by simp)) x)
    (((mollify_smooth μ ρ hρ hcρ v).differentiable (by simp)) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [firstOrder_split μ a ρ ha hρ hcρ v e x]
  unfold zerothRaw
  ring

omit decidableι in
/-- Exact classical-minus-distributional divergence commutator identity.
The lower-order term is precisely [b_j,J]V_j, where b_j=sum_i partial_i A_ij.
All integrability and signs come from actual compact tests and weak derivatives. -/
theorem divergence_commutator_identity (A : ι → ι → E → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (d : ι → E)
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (w : Lp ℝ 2 μ) (V : ι → Lp ℝ 2 μ)
    (hV : ∀ j, WeakDerivative μ w (V j) (d j)) (x : E) :
    divergenceOperator A d (mollify μ ρ w) x -
      weakFlux μ A d V (fun y => ρ (x - y)) =
    (∑ j, ∑ i, commutator μ (A i j) ρ (V j) (d i) x) +
      ∑ j, zerothRaw μ (drift A d j) ρ (V j) x := by
  have hflux : weakFlux μ A d V (fun y => ρ (x - y)) =
      ∑ j, ∑ i, ∫ y, A i j y * V j y * fderiv ℝ ρ (x - y) (d i) ∂μ := by
    unfold weakFlux
    simp_rw [translated_kernel_derivative ρ hρ, mul_neg, integral_neg]
    simp only [Finset.sum_neg_distrib, neg_neg]
  have hzero : ∀ j, (∑ i, zerothRaw μ (fun y => fderiv ℝ (A i j) y (d i)) ρ (V j) x) =
      zerothRaw μ (drift A d j) ρ (V j) x := by
    intro j
    have hi : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun y => fderiv ℝ (A i j) y (d i) * V j y * ρ (x - y)) μ :=
      fun i _ => (pair_integrable μ (A i j) ρ (hA i j) hρ hcρ (V j) (d i) x).2
    have he : (∫ y, (∑ i, fderiv ℝ (A i j) y (d i)) * V j y * ρ (x - y) ∂μ) =
        ∑ i, ∫ y, fderiv ℝ (A i j) y (d i) * V j y * ρ (x - y) ∂μ := by
      calc
        _ = ∫ y, ∑ i, fderiv ℝ (A i j) y (d i) * V j y * ρ (x - y) ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun y => by simp only [Finset.sum_mul])
        _ = _ := integral_finsetSum Finset.univ hi
    unfold zerothRaw drift
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, he]
  rw [hflux]
  unfold divergenceOperator
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j, ∑ i, (commutator μ (A i j) ρ (V j) (d i) x +
        zerothRaw μ (fun y => fderiv ℝ (A i j) y (d i)) ρ (V j) x) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact pair_identity μ (A i j) ρ (hA i j) hρ hcρ w (V j) (d i) (d j) (hV j) x
    _ = _ := by simp only [Finset.sum_add_distrib, hzero]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [IsAddHaarMeasure μ] in
private theorem finite_ae_sum {α : Type*} (s : Finset α)
    (U : α → Lp ℝ 2 μ) (f : α → E → ℝ)
    (h : ∀ i ∈ s, (U i : E → ℝ) =ᵐ[μ] f i) :
    ((∑ i ∈ s, U i : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using! (Lp.coeFn_zero ℝ 2 μ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (U i) (∑ j ∈ s, U j), h i (Finset.mem_insert_self i s),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))] with x ha hb hc
    change (U i + ∑ j ∈ s, U j) x = _
    change (U i + ∑ j ∈ s, U j) x = U i x + (∑ j ∈ s, U j) x at ha
    rw [ha, hb, hc]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [IsAddHaarMeasure μ] in
private theorem finite_tendsto_zero {α : Type*} (s : Finset α)
    (U : α → ℕ → Lp ℝ 2 μ)
    (h : ∀ i ∈ s, Tendsto (U i) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ i ∈ s, U i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 μ)) atTop (𝓝 0))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, add_zero] using
      (h i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem firstClass_ae (a : E → ℝ) (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) (e : E) (k : ℕ) (v : Lp ℝ 2 μ) :
    (FriedrichsCommutatorStrong.commutatorClass μ a κ ha hca hκ hcκ e
      (HaarMollificationL2.scale k) v : E → ℝ) =ᵐ[μ]
        commutator μ a (HaarMollificationL2.kernel κ k) v e := by
  unfold FriedrichsCommutatorStrong.commutatorClass
  rw [dite_eq_left (HaarMollificationL2.scale_pos k)]
  exact MemLp.coeFn_toLp _

/-- The actual original-L2 residual, constructed from two genuine commutators.
Its zeroth-order coefficient is each actual partial derivative of A, not a
supplied drift action. Finite summation gives the actual drift b_j. -/
def residualClass (A : ι → ι → E → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hcA : ∀ i j, HasCompactSupport (A i j)) (d : ι → E)
    (k : ℕ) (V : ι → Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ∑ j, ∑ i,
    (FriedrichsCommutatorStrong.commutatorClass μ (A i j) κ (hA i j) (hcA i j)
      hκ hcκ (d i) (HaarMollificationL2.scale k) (V j) +
    zerothClass μ κ hκ hcκ hκ0 hκ1 (fun y => fderiv ℝ (A i j) y (d i))
      ((hA i j).continuous_fderiv (by simp) |>.clm_apply continuous_const)
      ((hcA i j).fderiv_apply ℝ (d i)) k (V j))

omit decidableι in
/-- This is the literal divergence-form residual of the SAME actual input.
Only ordinary weak derivative identities are hypotheses; in the energy-chart
specialization they are discharged by actual completion readouts. -/
theorem residualClass_ae (A : ι → ι → E → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hcA : ∀ i j, HasCompactSupport (A i j))
    (d : ι → E) (w : Lp ℝ 2 μ) (V : ι → Lp ℝ 2 μ)
    (hV : ∀ j, WeakDerivative μ w (V j) (d j)) (k : ℕ) :
    (residualClass μ κ hκ hcκ hκ0 hκ1 A hA hcA d k V : E → ℝ) =ᵐ[μ]
      fun x => divergenceOperator A d (mollify μ (HaarMollificationL2.kernel κ k) w) x -
        weakFlux μ A d V (fun y => HaarMollificationL2.kernel κ k (x - y)) := by
  have hρ := scaledKernel_contDiff κ hκ (HaarMollificationL2.scale k)
  have hcρ := scaledKernel_hasCompactSupport κ hcκ (HaarMollificationL2.scale_pos k)
  have hsum := finite_ae_sum μ Finset.univ
    (fun j => ∑ i, (FriedrichsCommutatorStrong.commutatorClass μ (A i j) κ (hA i j)
      (hcA i j) hκ hcκ (d i) (HaarMollificationL2.scale k) (V j) +
      zerothClass μ κ hκ hcκ hκ0 hκ1 (fun y => fderiv ℝ (A i j) y (d i))
        ((hA i j).continuous_fderiv (by simp) |>.clm_apply continuous_const)
        ((hcA i j).fderiv_apply ℝ (d i)) k (V j)))
    (fun j x => ∑ i, (commutator μ (A i j) (HaarMollificationL2.kernel κ k) (V j) (d i) x +
      zerothRaw μ (fun y => fderiv ℝ (A i j) y (d i)) (HaarMollificationL2.kernel κ k) (V j) x))
    (by
      intro j _
      apply finite_ae_sum μ Finset.univ
      intro i _
      filter_upwards [Lp.coeFn_add
        (FriedrichsCommutatorStrong.commutatorClass μ (A i j) κ (hA i j) (hcA i j)
          hκ hcκ (d i) (HaarMollificationL2.scale k) (V j))
        (zerothClass μ κ hκ hcκ hκ0 hκ1 (fun y => fderiv ℝ (A i j) y (d i))
          ((hA i j).continuous_fderiv (by simp) |>.clm_apply continuous_const)
          ((hcA i j).fderiv_apply ℝ (d i)) k (V j)),
        firstClass_ae μ κ hκ hcκ (A i j) (hA i j) (hcA i j) (d i) k (V j),
        zerothClass_ae μ κ hκ hcκ hκ0 hκ1 (fun y => fderiv ℝ (A i j) y (d i))
          ((hA i j).continuous_fderiv (by simp) |>.clm_apply continuous_const)
          ((hcA i j).fderiv_apply ℝ (d i)) k (V j)] with x hs hC hZ
      exact hs.trans (congrArg₂ (fun u v : ℝ => u + v) hC hZ))
  filter_upwards [hsum] with x hx
  change (residualClass μ κ hκ hcκ hκ0 hκ1 A hA hcA d k V) x = _ at hx
  rw [hx]
  have hp := divergence_commutator_identity μ A hA d (HaarMollificationL2.kernel κ k)
    hρ hcρ w V hV x
  have hzero : ∀ j, (∑ i, zerothRaw μ (fun y => fderiv ℝ (A i j) y (d i))
      (HaarMollificationL2.kernel κ k) (V j) x) =
      zerothRaw μ (drift A d j) (HaarMollificationL2.kernel κ k) (V j) x := by
    intro j
    have hi : ∀ i ∈ (Finset.univ : Finset ι), Integrable
        (fun y => fderiv ℝ (A i j) y (d i) * V j y *
          HaarMollificationL2.kernel κ k (x - y)) μ := fun i _ =>
      (pair_integrable μ (A i j) (HaarMollificationL2.kernel κ k) (hA i j)
        hρ hcρ (V j) (d i) x).2
    have he : (∫ y, (∑ i, fderiv ℝ (A i j) y (d i)) * V j y * HaarMollificationL2.kernel κ k (x - y) ∂μ) =
        ∑ i, ∫ y, fderiv ℝ (A i j) y (d i) * V j y * HaarMollificationL2.kernel κ k (x - y) ∂μ := by
      calc
        _ = ∫ y, ∑ i, fderiv ℝ (A i j) y (d i) * V j y * HaarMollificationL2.kernel κ k (x - y) ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun y => by simp only [Finset.sum_mul])
        _ = _ := integral_finsetSum Finset.univ hi
    unfold zerothRaw drift
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, he]
  simpa only [Finset.sum_add_distrib, hzero] using hp.symm

omit decidableι in
/-- Actual strong zero in the ORIGINAL Haar-L2 norm. The proof combines the
already proved genuine first-order Friedrichs limit with genuine Holder and
strong mollification for every drift term; no graph/convergence profile occurs. -/
theorem residualClass_tendsto_zero (A : ι → ι → E → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hcA : ∀ i j, HasCompactSupport (A i j))
    (d : ι → E) (V : ι → Lp ℝ 2 μ) :
    Tendsto (fun k => residualClass μ κ hκ hcκ hκ0 hκ1 A hA hcA d k V)
      atTop (𝓝 0) := by
  unfold residualClass
  apply finite_tendsto_zero μ Finset.univ
  intro j _
  apply finite_tendsto_zero μ Finset.univ
  intro i _
  have hfirst := FriedrichsCommutatorStrong.commutator_chosen_scales_tendsto_zero μ
    (A i j) κ (hA i j) (hcA i j) hκ hcκ hκ0 hκ1 (d i) (V j)
  have hzero := zerothClass_tendsto_zero μ κ hκ hcκ hκ0 hκ1
    (fun y => fderiv ℝ (A i j) y (d i))
    ((hA i j).continuous_fderiv (by simp) |>.clm_apply continuous_const)
    ((hcA i j).fderiv_apply ℝ (d i)) (V j)
  simpa only [add_zero] using hfirst.add hzero

omit decidableι in
/-- The literal chosen mollifiers give an actual graph sequence whenever the
ordinary distributional divergence equals an actual L2 right-hand side. The
sequence and its residual are constructed above; no convergence, H2 or graph
approximation property is supplied as a hypothesis. This is a local analytic
statement, not a global geometric graph-core or bounded approximation claim. -/
theorem mollified_graph_sequence (A : ι → ι → E → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) (hcA : ∀ i j, HasCompactSupport (A i j))
    (d : ι → E) (w : Lp ℝ 2 μ) (V : ι → Lp ℝ 2 μ)
    (hV : ∀ j, WeakDerivative μ w (V j) (d j)) (F : Lp ℝ 2 μ)
    (hF : ∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y, F y * ψ y ∂μ) = weakFlux μ A d V ψ) :
    ∃ G : ℕ → Lp ℝ 2 μ,
      (∀ k, (G k : E → ℝ) =ᵐ[μ] fun x =>
        divergenceOperator A d (mollify μ (HaarMollificationL2.kernel κ k) w) x) ∧
      (∀ k, ContDiff ℝ ∞ (mollify μ (HaarMollificationL2.kernel κ k) w)) ∧
      Tendsto (fun k => HaarMollificationL2.mollifier μ κ hκ hcκ hκ0 hκ1 k w)
        atTop (𝓝 w) ∧ Tendsto G atTop (𝓝 F) := by
  let J := HaarMollificationL2.mollifier μ κ hκ hcκ hκ0 hκ1
  let R := fun k => residualClass μ κ hκ hcκ hκ0 hκ1 A hA hcA d k V
  refine ⟨fun k => J k F + R k, ?_, ?_,
    HaarMollificationL2.mollifier_tendsto μ κ hκ hcκ hκ0 hκ1 w, ?_⟩
  · intro k
    have hρ := scaledKernel_contDiff κ hκ (HaarMollificationL2.scale k)
    have hcρ := scaledKernel_hasCompactSupport κ hcκ (HaarMollificationL2.scale_pos k)
    have hsource : ∀ x, mollify μ (HaarMollificationL2.kernel κ k) F x =
        weakFlux μ A d V (fun y => HaarMollificationL2.kernel κ k (x - y)) := by
      intro x
      exact hF _ (hρ.comp (contDiff_const.sub contDiff_id))
        (hcρ.comp_homeomorph (Homeomorph.subLeft x))
    filter_upwards [Lp.coeFn_add (J k F) (R k),
      HaarMollificationL2.mollifier_ae μ κ hκ hcκ hκ0 hκ1 k F,
      residualClass_ae μ κ hκ hcκ hκ0 hκ1 A hA hcA d w V hV k]
        with x hs hJ hR
    change (J k F + R k) x = J k F x + R k x at hs
    change J k F x = mollify μ (HaarMollificationL2.kernel κ k) F x at hJ
    change R k x = _ at hR
    rw [hs, hJ, hR, hsource]
    ring
  · intro k
    exact mollify_smooth μ _ (scaledKernel_contDiff κ hκ (HaarMollificationL2.scale k))
      (scaledKernel_hasCompactSupport κ hcκ (HaarMollificationL2.scale_pos k)) w
  · have hJF := HaarMollificationL2.mollifier_tendsto μ κ hκ hcκ hκ0 hκ1 F
    have hR := residualClass_tendsto_zero μ κ hκ hcκ hκ0 hκ1 A hA hcA d V
    simpa only [add_zero] using hJF.add hR

end NumStability.Analysis.PartialDifferentialEquations.DivergenceMollifierCommutator
