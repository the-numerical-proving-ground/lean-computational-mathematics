import ComputationalMathematics.Analysis.PartialDifferentialEquations.CoordinateMollifiedDivergence
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FriedrichsKernelDilation
import ComputationalMathematics.Geometry.Manifold.FiniteModelChartEllipticity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A fixed-input, scale-uniform local Friedrichs remainder bound

One outer compact ball and its actual localized Haar-L2 input remain fixed.
Compact smooth bump extensions of the density-times-inverse-Gram coefficients
agree with the actual coefficients on neighborhoods of the outer ball. Their
global derivative bounds follow from compact support. Supported coefficient
germs identify the distributional commutators without differentiating the input.

The scale-invariant Friedrichs estimate and finite Cauchy--Schwarz bound the
sum of squared component L2 integrals on the inner ball by C times the squared
norm of that same localized Haar-L2 input, with C chosen before the input and
positive scale. All coordinates use their original finite Pi norms; no new
norm is installed. Empty index types and zero inputs are retained. This is an
analytic remainder estimate, not a completed-energy lift or regularity theorem.
-/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Analysis.PartialDifferentialEquations.CoordinateUniformRemainder

open NumStability.Analysis.Geometry.CoordinateKoszul
open NumStability.Analysis.Geometry.CoordinateCoefficientRegularity
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Geometry.Manifold.FiniteModelChartEllipticity
open FriedrichsCommutator FriedrichsCommutatorL2 FriedrichsKernelDilation
open CoordinateLocalizedMollification CoordinateMollifiedDivergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev μ : Measure (CoordinateVector ι) := (Pi.basisFun ℝ ι).addHaar
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option backward.isDefEq.respectTransparency false in
private theorem coefficient_smooth
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef) (j i : ι) :
    ContDiffOn ℝ ∞ (ellipticMatrix G · j i) S :=
  contDiffOn_pi.mp (contDiffOn_pi.mp (ellipticMatrix_contDiffOn G S hG hpos) j) i

omit [DecidableEq ι] in
private theorem extend_scalar
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (p : CoordinateVector ι)
    (r : ℝ) (hr : 0 < r) (houter : Metric.closedBall p (4 * r) ⊆ S)
    (f : CoordinateVector ι → ℝ) (hf : ContDiffOn ℝ ∞ f S) :
    ∃ a : CoordinateVector ι → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      ∀ z ∈ Metric.closedBall p (2 * r), a =ᶠ[𝓝 z] f := by
  let χ : ContDiffBump p := ⟨3 * r, 4 * r, by linarith, by linarith⟩
  let a : CoordinateVector ι → ℝ := fun z => χ z * f z
  have hsupp : tsupport (χ : CoordinateVector ι → ℝ) ⊆ S := by
    rw [χ.tsupport_eq]
    exact houter
  have ha : ContDiff ℝ ∞ a := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ S
    · exact (χ.contDiff.contDiffOn.mul hf).contDiffAt (hS.mem_nhds hz)
    · have hzero := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hsupp h))
      have he : a =ᶠ[𝓝 z] (0 : CoordinateVector ι → ℝ) :=
        hzero.mono fun y hy => by
          change χ y * f y = 0
          have hy0 : χ y = (0 : ℝ) := by simpa only [Pi.zero_apply] using hy
          rw [hy0, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨a, ha, χ.hasCompactSupport.mul_right, ?_⟩
  intro z hz
  have hzball : z ∈ Metric.ball p χ.rIn :=
    (Metric.closedBall_subset_ball (by change 2 * r < 3 * r; linarith)) hz
  exact (χ.eventuallyEq_one_of_mem_ball hzball).mono fun y hy => by
    change χ y * f y = f y
    rw [show χ y = 1 from hy, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Actual compact bump extensions of EVERY actual coefficient, with one
finite derivative bound independent of all future inputs, centers and scales. -/
theorem exists_coefficient_extensions
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (p : CoordinateVector ι) (r : ℝ) (hr : 0 < r)
    (houter : Metric.closedBall p (4 * r) ⊆ S) :
    ∃ a : ι → ι → CoordinateVector ι → ℝ, ∃ A ≥ (0 : ℝ),
      (∀ j i, ContDiff ℝ ∞ (a j i) ∧ HasCompactSupport (a j i)) ∧
      (∀ j i z, ‖fderiv ℝ (a j i) z‖ ≤ A) ∧
      ∀ j i, ∀ z ∈ Metric.closedBall p (2 * r), a j i =ᶠ[𝓝 z] (ellipticMatrix G · j i) := by
  classical
  have hext (j i : ι) := extend_scalar S hS p r hr houter (ellipticMatrix G · j i)
    (coefficient_smooth G S hG hpos j i)
  choose a ha hc he using hext
  have hbounded (j i : ι) : ∃ B : ℝ, ∀ z, ‖fderiv ℝ (a j i) z‖ ≤ B :=
    ((ha j i).continuous_fderiv (by simp)).bounded_above_of_compact_support ((hc j i).fderiv ℝ)
  choose B hB using hbounded
  let A : ℝ := ∑ j, ∑ i, |B j i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨a, A, hA, fun j i => ⟨ha j i, hc j i⟩, ?_, he⟩
  intro j i z
  have hi : |B j i| ≤ ∑ k, |B j k| :=
    Finset.single_le_sum (f := fun k => |B j k|)
      (fun k _ => abs_nonneg (B j k)) (Finset.mem_univ i)
  have hj : (∑ k, |B j k|) ≤ A :=
    Finset.single_le_sum (f := fun k => ∑ i, |B k i|)
      (fun k _ => Finset.sum_nonneg fun i _ => abs_nonneg (B k i)) (Finset.mem_univ j)
  exact (hB j i z).trans ((le_abs_self _).trans (hi.trans hj))

set_option backward.isDefEq.respectTransparency false in
private theorem localized_zero_outside
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (hK : IsCompact K) (hKS : K ⊆ S) (w : Lp ℝ 2 (metricCoordinateMeasure G S)) :
    ∀ᵐ y ∂μ, y ∉ K → localizedInput G S hS hG hpos K hK hKS w y = 0 := by
  have he := (compact_indicator_memLp G S hS hG hpos K hK hKS w).coeFn_toLp
  filter_upwards [he] with y hy
  intro hn
  change localizedInput G S hS hG hpos K hK hKS w y = K.indicator w y at hy
  rw [hy, indicator_of_notMem hn]

omit [DecidableEq ι] in
/-- Germ equality of coefficients on the true input support identifies the
literal distributional commutator WITHOUT an H1 derivative of the input. -/
theorem commutator_eq_of_supported_germs
    (K : Set (CoordinateVector ι)) (u : Lp ℝ 2 μ)
    (hu : ∀ᵐ y ∂μ, y ∉ K → u y = 0)
    (a b κ : CoordinateVector ι → ℝ) (v x : CoordinateVector ι)
    (hx : a x = b x) (hK : ∀ y ∈ K, a =ᶠ[𝓝 y] b) :
    FriedrichsCommutator.commutator μ a κ u v x = FriedrichsCommutator.commutator μ b κ u v x := by
  unfold FriedrichsCommutator.commutator weakDirectional
  rw [hx]
  congr 1
  congr 1
  apply integral_congr_ae
  filter_upwards [hu] with y hy
  by_cases hyK : y ∈ K
  · have he : kernelTest a κ x =ᶠ[𝓝 y] kernelTest b κ x :=
      (hK y hyK).mono fun z hz => by change a z * κ (x - z) = b z * κ (x - z); rw [hz]
    rw [he.fderiv_eq]
  · rw [hy hyK, zero_mul, zero_mul]

omit [DecidableEq ι] in
private theorem integral_sq_toLp {f : CoordinateVector ι → ℝ} (hf : MemLp f 2 μ) :
    (∫ z, f z ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz]
  change f z ^ 2 = f z * f z
  ring

omit [DecidableEq ι] in
private theorem square_sum_le (f : ι → ℝ) :
    (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) f

set_option backward.isDefEq.respectTransparency false in
/-- For the ONE actual outer localization, the entire actual local matrix
remainder has a scale-INDEPENDENT squared component L2 bound on the inner
region. The fixed outer set/input and coefficient extensions do not depend
on the center or on the positive scale. Every MemLp/integrability assertion
used in the estimate follows from actual Young and coefficient germs. -/
theorem fixed_outer_remainder_bound
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ z ∈ S, (G z).PosDef)
    (p : CoordinateVector ι) (r : ℝ) (hr : 0 < r)
    (houter : Metric.closedBall p (4 * r) ⊆ S)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) :
    ∃ C ≥ (0 : ℝ), ∀ w : Lp ℝ 2 (metricCoordinateMeasure G S), ∀ δ : ℝ, 0 < δ →
      let K := Metric.closedBall p (2 * r)
      let hKS : K ⊆ S := (Metric.closedBall_subset_closedBall (by linarith)).trans houter
      let u := localizedInput G S hS hG hpos K (isCompact_closedBall p (2 * r)) hKS w
      (∀ j, MemLp (fun x => commutatorRemainder G (scaledKernel κ δ) u x j) 2
        (μ.restrict (Metric.closedBall p r))) ∧
      (∫ x in Metric.closedBall p r, ∑ j, (commutatorRemainder G (scaledKernel κ δ) u x j) ^ 2 ∂μ)
        ≤ C * ‖u‖ ^ 2 := by
  classical
  obtain ⟨a, A, hA, ha, hDa, he⟩ := exists_coefficient_extensions G S hS hG hpos p r hr houter
  let N : ℝ := Fintype.card ι
  let M : ι → ℝ := fun i => ∫ z, controlKernel κ (Pi.single i 1) z ∂μ
  let C : ℝ := N ^ 2 * A ^ 2 * ∑ i, (M i) ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro w δ hδ
  let K := Metric.closedBall p (2 * r)
  have hKS : K ⊆ S := (Metric.closedBall_subset_closedBall (by linarith)).trans houter
  let u := localizedInput G S hS hG hpos K (isCompact_closedBall p (2 * r)) hKS w
  let k := scaledKernel κ δ
  let c : ι → ι → CoordinateVector ι → ℝ := fun j i => FriedrichsCommutator.commutator μ (a j i) k u (Pi.single i 1)
  have hmem (j i : ι) : MemLp (c j i) 2 μ :=
    commutator_memLp μ (a j i) k (ha j i).1 (scaledKernel_contDiff κ hκ δ)
      (scaledKernel_hasCompactSupport κ hc hδ) A hA (hDa j i) u (Pi.single i 1)
  have hn (j i : ι) : ‖(hmem j i).toLp (c j i)‖ ≤ A * M i * ‖u‖ :=
    commutator_scaled_norm_le μ (a j i) κ (ha j i).1 hκ hc A hA (hDa j i) u hδ (Pi.single i 1)
  have hM (i : ι) : 0 ≤ M i := by
    apply integral_nonneg
    intro z
    exact add_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      (mul_nonneg (norm_nonneg _) (abs_nonneg _))
  have hsq (j i : ι) : (∫ z, (c j i z) ^ 2 ∂μ) ≤ (A * M i * ‖u‖) ^ 2 := by
    rw [integral_sq_toLp (hmem j i)]
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg hA (hM i)) (norm_nonneg u))).mpr (hn j i)
  let R : ι → CoordinateVector ι → ℝ := fun j z => ∑ i, c j i z
  have hR (j : ι) : MemLp (R j) 2 μ := memLp_finsetSum Finset.univ (fun i _ => hmem j i)
  have hRbound (j : ι) : (∫ z, (R j z) ^ 2 ∂μ) ≤
      N * (A ^ 2 * (∑ i, (M i) ^ 2)) * ‖u‖ ^ 2 := by
    calc
      _ ≤ ∫ z, N * ∑ i, (c j i z) ^ 2 ∂μ :=
        integral_mono (hR j).integrable_sq
          ((integrable_finsetSum Finset.univ (fun i _ => (hmem j i).integrable_sq)).const_mul N)
          (fun z => square_sum_le (fun i => c j i z))
      _ = N * ∑ i, ∫ z, (c j i z) ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => (hmem j i).integrable_sq)]
      _ ≤ N * ∑ i, (A * M i * ‖u‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsq j i) (by positivity)
      _ = _ := by
        simp_rw [mul_pow]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
  have hu := localized_zero_outside G S K hS hG hpos (isCompact_closedBall p (2 * r)) hKS w
  have hactual (j : ι) (x : CoordinateVector ι) (hx : x ∈ Metric.closedBall p r) :
      commutatorRemainder G k u x j = R j x := by
    change (∑ i, FriedrichsCommutator.commutator μ (ellipticMatrix G · j i) k u (Pi.single i 1) x) = ∑ i, c j i x
    apply Finset.sum_congr rfl
    intro i _
    exact (commutator_eq_of_supported_germs K u hu (a j i) (ellipticMatrix G · j i) k (Pi.single i 1) x
      ((he j i x ((Metric.closedBall_subset_closedBall (by linarith)) hx)).self_of_nhds)
      (he j i)).symm
  have hlocal (j : ι) : MemLp (fun x => commutatorRemainder G k u x j) 2
      (μ.restrict (Metric.closedBall p r)) := by
    refine MemLp.ae_eq ?_ ((hR j).restrict _)
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
    exact (hactual j x hx).symm
  refine ⟨hlocal, ?_⟩
  calc
    _ = ∫ x in Metric.closedBall p r, ∑ j, (R j x) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
      exact Finset.sum_congr rfl fun j _ => congrArg (fun z : ℝ => z ^ 2) (hactual j x hx)
    _ ≤ ∫ x, ∑ j, (R j x) ^ 2 ∂μ :=
      setIntegral_le_integral (integrable_finsetSum Finset.univ (fun j _ => (hR j).integrable_sq))
        (Eventually.of_forall fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)
    _ = ∑ j, ∫ x, (R j x) ^ 2 ∂μ :=
      integral_finsetSum Finset.univ (fun j _ => (hR j).integrable_sq)
    _ ≤ ∑ _j : ι, N * (A ^ 2 * (∑ i, (M i) ^ 2)) * ‖u‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => hRbound j
    _ = C * ‖u‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [C, N]
      ring

end NumStability.Analysis.PartialDifferentialEquations.CoordinateUniformRemainder
