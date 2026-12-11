import ComputationalMathematics.Analysis.PartialDifferentialEquations.CoordinateLocalizedMollification
import ComputationalMathematics.Analysis.Geometry.CoordinateCoefficientRegularity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Actual center-variable divergence of one fixed localized input

Compactness and the actual localized L2
support give genuinely integrable coefficient-times-input functions. The
pinned compact-kernel convolution derivative theorem, with its proved local
domination argument, then differentiates the actual distributional flux.
Actual mixed derivatives and actual inverse-Gram symmetry identify its center
divergence with the original kernel-test integral. The original literal weak
equation gives the actual source convolution, using ONE fixed outer compact
set and ONE localized input for all displayed centers/scales.

No center-divergence, regularity, coercivity, H1, graph-core, smoothing or
commutator-convergence profile is supplied. The local remainder-L2 bound and
eta-squared energy test remain subsequent obligations. Original norms and all
finite dimensions, including zero, are retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal Convolution

namespace NumStability.Analysis.PartialDifferentialEquations.CoordinateMollifiedDivergence

open NumStability.Analysis.Geometry.CoordinateKoszul
open NumStability.Analysis.Geometry.CoordinateCoefficientRegularity
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateCovariantDivergence
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Analysis.Geometry.EuclideanWeightedDivergence
open NumStability.Geometry.Manifold.RiemannianChartWeakEquation
open FriedrichsCommutator FriedrichsKernelDilation CoordinateLocalizedMollification
open NumStability.Geometry.Manifold.FiniteModelChartEllipticity (ellipticMatrix ellipticMatrix_contDiffOn)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev μ : Measure (CoordinateVector ι) := (Pi.basisFun ℝ ι).addHaar

private def coordinatePartial (κ : CoordinateVector ι → ℝ) (v z : CoordinateVector ι) : ℝ :=
  fderiv ℝ κ z v

private def conv (f κ : CoordinateVector ι → ℝ) (x : CoordinateVector ι) : ℝ :=
  ∫ y, f y * κ (x - y) ∂(μ (ι := ι))

private def scalarFlux (a κ : CoordinateVector ι → ℝ) (u : Lp ℝ 2 (μ (ι := ι)))
    (v x : CoordinateVector ι) : ℝ := weakDirectional (μ (ι := ι)) u v (kernelTest a κ x)

omit [DecidableEq ι] in
private theorem partial_smooth (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (v : CoordinateVector ι) : ContDiff ℝ ∞ (coordinatePartial κ v) :=
  (hκ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [DecidableEq ι] in
omit [Fintype ι] in
private theorem partial_compact (κ : CoordinateVector ι → ℝ) (hc : HasCompactSupport κ)
    (v : CoordinateVector ι) : HasCompactSupport (coordinatePartial κ v) := hc.fderiv_apply ℝ v

omit [DecidableEq ι] in
private theorem partial_derivative (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (z u v : CoordinateVector ι) :
    fderiv ℝ (coordinatePartial κ v) z u = fderiv ℝ (fderiv ℝ κ) z u v := by
  have hD := ((hκ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have he := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt (x := fderiv ℝ κ z)).comp z hD
  exact congrArg (fun L : CoordinateVector ι →L[ℝ] ℝ => L u) he.fderiv

omit [DecidableEq ι] in
private theorem partial_commute (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (z u v : CoordinateVector ι) : coordinatePartial (coordinatePartial κ v) u z = coordinatePartial (coordinatePartial κ u) v z := by
  change fderiv ℝ (coordinatePartial κ v) z u = fderiv ℝ (coordinatePartial κ u) z v
  rw [partial_derivative κ hκ z u v, partial_derivative κ hκ z v u]
  exact (hκ.contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)) u v

omit [DecidableEq ι] in
private theorem coefficient_input_integrable
    (K : Set (CoordinateVector ι)) (hK : IsCompact K) (u : Lp ℝ 2 (μ (ι := ι)))
    (hu : ∀ᵐ y ∂(μ (ι := ι)), y ∉ K → u y = 0) (a : CoordinateVector ι → ℝ)
    (ha : ContinuousOn a K) : Integrable (fun y => a y * u y) (μ (ι := ι)) := by
  have huK := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
  have hI : Integrable (K.indicator (fun y => a y * u y)) (μ (ι := ι)) :=
    (integrable_indicator_iff hK.measurableSet).mpr (IntegrableOn.continuousOn_mul ha huK hK)
  apply hI.congr
  filter_upwards [hu] with y hy
  by_cases hyK : y ∈ K
  · rw [indicator_of_mem hyK]
  · rw [indicator_of_notMem hyK, hy hyK, mul_zero]

omit [DecidableEq ι] in
private theorem conv_integrand (f κ : CoordinateVector ι → ℝ) (hf : Integrable f (μ (ι := ι)))
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x : CoordinateVector ι) :
    Integrable (fun y => f y * κ (x - y)) (μ (ι := ι)) :=
  hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf.locallyIntegrable hκ.continuous x

omit [DecidableEq ι] in
private theorem conv_differentiable (f κ : CoordinateVector ι → ℝ) (hf : Integrable f (μ (ι := ι)))
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) : Differentiable ℝ (conv f κ) := by
  intro x
  exact (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf.locallyIntegrable
    (hκ.of_le (by simp)) x).differentiableAt

omit [DecidableEq ι] in
private theorem conv_derivative (f κ : CoordinateVector ι → ℝ) (hf : Integrable f (μ (ι := ι)))
    (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x v : CoordinateVector ι) :
    fderiv ℝ (conv f κ) x v = conv f (coordinatePartial κ v) x := by
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf.locallyIntegrable (hκ.of_le (by simp)) x
  change fderiv ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, (μ (ι := ι))] κ) x v = _
  rw [hd.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ)
    hf.locallyIntegrable (hc.fderiv ℝ) (hκ.continuous_fderiv (by simp)) x v]
  rfl

omit [DecidableEq ι] in
private theorem kernelTest_derivative_at
    (a κ : CoordinateVector ι → ℝ) (y : CoordinateVector ι) (ha : DifferentiableAt ℝ a y)
    (hκ : ContDiff ℝ ∞ κ) (v x : CoordinateVector ι) :
    fderiv ℝ (kernelTest a κ x) y v =
      fderiv ℝ a y v * κ (x - y) - a y * coordinatePartial κ v (x - y) := by
  have hs : HasFDerivAt (fun z : CoordinateVector ι => x - z)
      (-ContinuousLinearMap.id ℝ (CoordinateVector ι)) y := by
    have hc : HasFDerivAt (fun _ : CoordinateVector ι => x) (0 : CoordinateVector ι →L[ℝ] CoordinateVector ι) y :=
      hasFDerivAt_const (𝕜 := ℝ) x y
    simpa only [zero_sub] using! hc.sub (hasFDerivAt_id (𝕜 := ℝ) y)
  have hk := ((hκ.differentiable (by simp)) (x - y)).hasFDerivAt.comp y hs
  have he := congrArg (fun L : CoordinateVector ι →L[ℝ] ℝ => L v) (ha.hasFDerivAt.mul hk).fderiv
  calc
    _ = a y * -(coordinatePartial κ v (x - y)) + κ (x - y) * fderiv ℝ a y v := by
      simpa only [coordinatePartial, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply, map_neg, smul_eq_mul] using! he
    _ = _ := by ring

omit [DecidableEq ι] in
private theorem scalarFlux_formula
    (S K : Set (CoordinateVector ι)) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (a : CoordinateVector ι → ℝ) (ha : ContDiffOn ℝ ∞ a S)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (u : Lp ℝ 2 (μ (ι := ι))) (hu : ∀ᵐ y ∂(μ (ι := ι)), y ∉ K → u y = 0) (v x : CoordinateVector ι) :
    Integrable (fun y => u y * fderiv ℝ (kernelTest a κ x) y v) (μ (ι := ι)) ∧
      scalarFlux a κ u v x = conv (fun y => a y * u y) (coordinatePartial κ v) x -
        conv (fun y => fderiv ℝ a y v * u y) κ x := by
  have hDa : ContinuousOn (fun y => fderiv ℝ a y v) K :=
    ((ha.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const).mono hKS
  have h1 := coefficient_input_integrable K hK u hu a (ha.continuousOn.mono hKS)
  have h2 := coefficient_input_integrable K hK u hu _ hDa
  have hI1 := conv_integrand _ _ h1 (partial_smooth κ hκ v) (partial_compact κ hc v) x
  have hI2 := conv_integrand _ _ h2 hκ hc x
  have he : (fun y => u y * fderiv ℝ (kernelTest a κ x) y v) =ᵐ[(μ (ι := ι))]
      fun y => (fderiv ℝ a y v * u y) * κ (x - y) -
        (a y * u y) * coordinatePartial κ v (x - y) := by
    filter_upwards [hu] with y hy
    by_cases hyK : y ∈ K
    · rw [kernelTest_derivative_at a κ y
        ((ha.contDiffAt (hS.mem_nhds (hKS hyK))).differentiableAt (by simp)) hκ v x]
      ring
    · simp [hy hyK]
  refine ⟨(hI2.sub hI1).congr he.symm, ?_⟩
  change -(∫ y, u y * fderiv ℝ (kernelTest a κ x) y v ∂(μ (ι := ι))) = _
  rw [integral_congr_ae he, integral_sub hI2 hI1]
  change -(conv _ κ x - conv _ (coordinatePartial κ v) x) = _
  ring

omit [DecidableEq ι] in
private theorem scalarFlux_differentiable
    (S K : Set (CoordinateVector ι)) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (a : CoordinateVector ι → ℝ) (ha : ContDiffOn ℝ ∞ a S)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (u : Lp ℝ 2 (μ (ι := ι))) (hu : ∀ᵐ y ∂(μ (ι := ι)), y ∉ K → u y = 0) (v : CoordinateVector ι) :
    Differentiable ℝ (scalarFlux a κ u v) := by
  have hDa : ContinuousOn (fun y => fderiv ℝ a y v) K :=
    ((ha.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const).mono hKS
  have h1 := coefficient_input_integrable K hK u hu a (ha.continuousOn.mono hKS)
  have h2 := coefficient_input_integrable K hK u hu _ hDa
  have he : scalarFlux a κ u v = fun x => conv (fun y => a y * u y) (coordinatePartial κ v) x -
      conv (fun y => fderiv ℝ a y v * u y) κ x :=
    funext fun x => (scalarFlux_formula S K hS hK hKS a ha κ hκ hc u hu v x).2
  rw [he]
  exact (conv_differentiable _ _ h1 (partial_smooth κ hκ v) (partial_compact κ hc v)).sub
    (conv_differentiable _ _ h2 hκ hc)

omit [DecidableEq ι] in
private theorem scalarFlux_center_derivative
    (S K : Set (CoordinateVector ι)) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (a : CoordinateVector ι → ℝ) (ha : ContDiffOn ℝ ∞ a S)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (u : Lp ℝ 2 (μ (ι := ι))) (hu : ∀ᵐ y ∂(μ (ι := ι)), y ∉ K → u y = 0) (v x t : CoordinateVector ι) :
    fderiv ℝ (scalarFlux a κ u v) x t = scalarFlux a (coordinatePartial κ t) u v x := by
  have hDa : ContinuousOn (fun y => fderiv ℝ a y v) K :=
    ((ha.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const).mono hKS
  have h1 := coefficient_input_integrable K hK u hu a (ha.continuousOn.mono hKS)
  have h2 := coefficient_input_integrable K hK u hu _ hDa
  have he : scalarFlux a κ u v = fun z => conv (fun y => a y * u y) (coordinatePartial κ v) z -
      conv (fun y => fderiv ℝ a y v * u y) κ z :=
    funext fun z => (scalarFlux_formula S K hS hK hKS a ha κ hκ hc u hu v z).2
  have h1d := conv_differentiable _ _ h1 (partial_smooth κ hκ v) (partial_compact κ hc v)
  have h2d := conv_differentiable _ _ h2 hκ hc
  rw [he, fderiv_fun_sub (h1d x) (h2d x), sub_apply,
    conv_derivative _ _ h1 (partial_smooth κ hκ v) (partial_compact κ hc v) x t,
    conv_derivative _ _ h2 hκ hc x t]
  have hmix : coordinatePartial (coordinatePartial κ v) t = coordinatePartial (coordinatePartial κ t) v :=
    funext fun z => partial_commute κ hκ z t v
  rw [hmix]
  exact (scalarFlux_formula S K hS hK hKS a ha (coordinatePartial κ t)
    (partial_smooth κ hκ t) (partial_compact κ hc t) u hu v x).2.symm

set_option backward.isDefEq.respectTransparency false in
private theorem entry_smooth
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ y ∈ S, (G y).PosDef) (j i : ι) :
    ContDiffOn ℝ ∞ (ellipticMatrix G · j i) S :=
  contDiffOn_pi.mp (contDiffOn_pi.mp (ellipticMatrix_contDiffOn G S hG hpos) j) i

private theorem divergence_components (F : CoordinateVector ι → CoordinateVector ι)
    (x : CoordinateVector ι) (hF : ∀ j, DifferentiableAt ℝ (fun z => F z j) x) :
    divergence F x = ∑ j, fderiv ℝ (fun z => F z j) x (Pi.single j 1) := by
  rw [divergence_eq_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  have he : fderiv ℝ F x = ContinuousLinearMap.pi
      (fun i => fderiv ℝ (fun z => F z i) x) := fderiv_pi hF
  exact congrArg (fun L : CoordinateVector ι →L[ℝ] CoordinateVector ι => L (Pi.single j 1) j) he

private theorem center_trace
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ y ∈ S, (G y).PosDef)
    (hK : IsCompact K) (hKS : K ⊆ S) (u : Lp ℝ 2 (μ (ι := ι)))
    (hu : ∀ᵐ y ∂(μ (ι := ι)), y ∉ K → u y = 0)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (x : CoordinateVector ι) :
    divergence (distributionFlux G κ u) x =
      ∑ j, ∑ i, scalarFlux (ellipticMatrix G · j i) (coordinatePartial κ (Pi.single j 1)) u (Pi.single i 1) x := by
  have hd (j i : ι) : Differentiable ℝ (scalarFlux (ellipticMatrix G · j i) κ u (Pi.single i 1)) :=
    scalarFlux_differentiable S K hS hK hKS _ (entry_smooth G S hG hpos j i) κ hκ hc u hu _
  have hF (j : ι) : DifferentiableAt ℝ (fun z => distributionFlux G κ u z j) x := by
    change DifferentiableAt ℝ (fun z => ∑ i, scalarFlux (ellipticMatrix G · j i) κ u (Pi.single i 1) z) x
    exact DifferentiableAt.fun_sum (fun i _hi => hd j i x)
  rw [divergence_components _ x hF]
  apply Finset.sum_congr rfl
  intro j _hj
  change fderiv ℝ (fun z => ∑ i, scalarFlux (ellipticMatrix G · j i) κ u (Pi.single i 1) z) x (Pi.single j 1) = _
  rw [fderiv_fun_sum (fun i _hi => hd j i x)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _hi
  exact scalarFlux_center_derivative S K hS hK hKS _ (entry_smooth G S hG hpos j i)
    κ hκ hc u hu (Pi.single i 1) x (Pi.single j 1)

omit [DecidableEq ι] in
private theorem translated_derivative
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (x y v : CoordinateVector ι) :
    fderiv ℝ (translatedKernel κ x) y v = -coordinatePartial κ v (x - y) := by
  have hs : HasFDerivAt (fun z : CoordinateVector ι => x - z)
      (-ContinuousLinearMap.id ℝ (CoordinateVector ι)) y := by
    have h0 : HasFDerivAt (fun _ : CoordinateVector ι => x) (0 : CoordinateVector ι →L[ℝ] CoordinateVector ι) y :=
      hasFDerivAt_const (𝕜 := ℝ) x y
    simpa only [zero_sub] using! h0.sub (hasFDerivAt_id (𝕜 := ℝ) y)
  have hd := ((hκ.differentiable (by simp)) (x - y)).hasFDerivAt.comp y hs
  simpa only [coordinatePartial, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] using!
      congrArg (fun L : CoordinateVector ι →L[ℝ] ℝ => L v) hd.fderiv

private theorem entry_symmetric
    (G : CoordinateVector ι → Matrix ι ι ℝ) (y : CoordinateVector ι)
    (hpos : (G y).PosDef) (i j : ι) : ellipticMatrix G y i j = ellipticMatrix G y j i := by
  have ht : ((G y)⁻¹).transpose = (G y)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hpos.inv.isHermitian.eq
  have he : (G y)⁻¹ j i = (G y)⁻¹ i j := congrArg (fun A : Matrix ι ι ℝ => A i j) ht
  exact congrArg (fun r => metricDensity G y * r) he.symm

omit [DecidableEq ι] in
private theorem kernelTest_differentiableAt
    (a κ : CoordinateVector ι → ℝ) (y : CoordinateVector ι) (ha : DifferentiableAt ℝ a y)
    (hκ : ContDiff ℝ ∞ κ) (x : CoordinateVector ι) :
    DifferentiableAt ℝ (kernelTest a κ x) y := by
  have hs : DifferentiableAt ℝ (fun z : CoordinateVector ι => x - z) y :=
    (differentiableAt_const x).sub differentiableAt_id
  exact ha.mul (((hκ.differentiable (by simp)) (x - y)).comp y hs)

private theorem kernel_divergence_eq_test_sum
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ y ∈ S, (G y).PosDef)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (x y : CoordinateVector ι) (hy : y ∈ S) :
    divergence (metricFlux G (translatedKernel κ x)) y =
      -(∑ i, ∑ j, fderiv ℝ
        (kernelTest (ellipticMatrix G · j i) (coordinatePartial κ (Pi.single j 1)) x) y (Pi.single i 1)) := by
  let T : CoordinateVector ι → CoordinateVector ι := fun z i =>
    -(∑ j, kernelTest (ellipticMatrix G · j i) (coordinatePartial κ (Pi.single j 1)) x z)
  have heT : T =ᶠ[𝓝 y] metricFlux G (translatedKernel κ x) := by
    filter_upwards [hS.mem_nhds hy] with z hz
    ext i
    change -(∑ j, ellipticMatrix G z j i * coordinatePartial κ (Pi.single j 1) (x - z)) = _
    rw [metricFlux_apply]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    rw [translated_derivative κ hκ x z (Pi.single j 1), entry_symmetric G z (hpos z hz) j i]
    simp only [ellipticMatrix, Matrix.smul_apply, smul_eq_mul]
    ring
  have htests (i j : ι) : DifferentiableAt ℝ
      (kernelTest (ellipticMatrix G · j i) (coordinatePartial κ (Pi.single j 1)) x) y :=
    kernelTest_differentiableAt _ _ y
      (((entry_smooth G S hG hpos j i).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp))
      (partial_smooth κ hκ (Pi.single j 1)) x
  have hT (i : ι) : DifferentiableAt ℝ (fun z => T z i) y :=
    (DifferentiableAt.fun_sum (fun j _hj => htests i j)).neg
  have hdiv : divergence T y = divergence (metricFlux G (translatedKernel κ x)) y := by
    rw [divergence_eq_sum, divergence_eq_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    exact congrArg (fun L : CoordinateVector ι →L[ℝ] CoordinateVector ι => L (Pi.single i 1) i)
      heT.fderiv_eq
  rw [← hdiv, divergence_components T y hT]
  have hcomponent (i : ι) : fderiv ℝ (fun z => T z i) y (Pi.single i 1) =
      -(∑ j, fderiv ℝ (kernelTest (ellipticMatrix G · j i) (coordinatePartial κ (Pi.single j 1)) x) y (Pi.single i 1)) := by
    change fderiv ℝ (fun z => -(∑ j, kernelTest (ellipticMatrix G · j i) (coordinatePartial κ (Pi.single j 1)) x z)) y _ = _
    rw [fderiv_fun_neg, fderiv_fun_sum (fun j _hj => htests i j)]
    simp only [neg_apply, sum_apply]
  simp only [hcomponent, Finset.sum_neg_distrib]

/-- Genuine compact-kernel differentiation and the actual symmetric Gram inverse identify the center divergence, with actual integrability derived. The input and outer K stay fixed. -/
theorem distributionFlux_divergence_eq_kernel_integral
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ y ∈ S, (G y).PosDef)
    (hK : IsCompact K) (hKS : K ⊆ S) (u : Lp ℝ 2 (μ (ι := ι)))
    (hu : ∀ᵐ y ∂(μ (ι := ι)), y ∉ K → u y = 0)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (x : CoordinateVector ι) :
    Integrable (fun y => u y * divergence (metricFlux G (translatedKernel κ x)) y) (μ (ι := ι)) ∧
      divergence (distributionFlux G κ u) x =
        ∫ y, u y * divergence (metricFlux G (translatedKernel κ x)) y ∂(μ (ι := ι)) := by
  have hI (i j : ι) : Integrable (fun y => u y * fderiv ℝ
      (kernelTest (ellipticMatrix G · j i) (coordinatePartial κ (Pi.single j 1)) x) y (Pi.single i 1)) (μ (ι := ι)) :=
    (scalarFlux_formula S K hS hK hKS _ (entry_smooth G S hG hpos j i)
      (coordinatePartial κ (Pi.single j 1)) (partial_smooth κ hκ (Pi.single j 1))
      (partial_compact κ hc (Pi.single j 1)) u hu (Pi.single i 1) x).1
  have hsumI : Integrable (fun y => -(∑ i, ∑ j, u y * fderiv ℝ
      (kernelTest (ellipticMatrix G · j i) (coordinatePartial κ (Pi.single j 1)) x) y (Pi.single i 1))) (μ (ι := ι)) :=
    (integrable_finsetSum Finset.univ (fun i _hi =>
      integrable_finsetSum Finset.univ (fun j _hj => hI i j))).neg
  have he : (fun y => u y * divergence (metricFlux G (translatedKernel κ x)) y) =ᵐ[(μ (ι := ι))]
      fun y => -(∑ i, ∑ j, u y * fderiv ℝ
        (kernelTest (ellipticMatrix G · j i) (coordinatePartial κ (Pi.single j 1)) x) y (Pi.single i 1)) := by
    filter_upwards [hu] with y hy
    by_cases hyK : y ∈ K
    · rw [kernel_divergence_eq_test_sum G S hS hG hpos κ hκ x y (hKS hyK)]
      simp only [mul_neg, Finset.mul_sum]
    · simp [hy hyK]
  refine ⟨hsumI.congr he.symm, ?_⟩
  rw [center_trace G S K hS hG hpos hK hKS u hu κ hκ hc x, Finset.sum_comm]
  symm
  calc
    _ = ∫ y, -(∑ i, ∑ j, u y * fderiv ℝ
        (kernelTest (ellipticMatrix G · j i) (coordinatePartial κ (Pi.single j 1)) x) y (Pi.single i 1)) ∂(μ (ι := ι)) :=
      integral_congr_ae he
    _ = -(∑ i, ∑ j, ∫ y, u y * fderiv ℝ
        (kernelTest (ellipticMatrix G · j i) (coordinatePartial κ (Pi.single j 1)) x) y (Pi.single i 1) ∂(μ (ι := ι))) := by
      rw [integral_neg, integral_finsetSum Finset.univ (fun i _hi =>
        integrable_finsetSum Finset.univ (fun j _hj => hI i j))]
      congr 1
      apply Finset.sum_congr rfl
      intro i _hi
      exact integral_finsetSum Finset.univ (fun j _hj => hI i j)
    _ = _ := by simp only [scalarFlux, weakDirectional, Finset.sum_neg_distrib]

private theorem localized_support
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ y ∈ S, (G y).PosDef)
    (hK : IsCompact K) (hKS : K ⊆ S) (w : Lp ℝ 2 (metricCoordinateMeasure G S)) :
    ∀ᵐ y ∂(μ (ι := ι)), y ∉ K → localizedInput G S hS hG hpos K hK hKS w y = 0 := by
  have he : (localizedInput G S hS hG hpos K hK hKS w : CoordinateVector ι → ℝ) =ᵐ[(μ (ι := ι))]
      K.indicator w := (compact_indicator_memLp G S hS hG hpos K hK hKS w).coeFn_toLp
  filter_upwards [he] with y hy
  intro hn
  rw [hy, indicator_of_notMem hn]

/-- The original weak equation gives the genuine center-variable mollified PDE for ONE fixed compact outer set and ONE actual localized input. -/
theorem fixed_outer_mollified_pde
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S K : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ y ∈ S, (G y).PosDef)
    (hK : IsCompact K) (hKS : K ⊆ S) (w : Lp ℝ 2 (metricCoordinateMeasure G S))
    (hw : ∀ ψ : CoordinateVector ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S →
      (∫ y in S, w y * (metricDensity G y * ψ y - divergence (metricFlux G ψ) y) ∂(μ (ι := ι))) = 0)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (x : CoordinateVector ι) (hkernel : tsupport (translatedKernel κ x) ⊆ K) :
    let u := localizedInput G S hS hG hpos K hK hKS w
    divergence (distributionFlux G κ u) x = ∫ y, u y * metricDensity G y * κ (x - y) ∂(μ (ι := ι)) := by
  let u := localizedInput G S hS hG hpos K hK hKS w
  have hu := localized_support G S K hS hG hpos hK hKS w
  have hD := distributionFlux_divergence_eq_kernel_integral G S K hS hG hpos hK hKS
    u hu κ hκ hc x
  have hz := (localized_weak_test G S hS hG hpos K hK hKS w hw
    (translatedKernel κ x) (hκ.comp (contDiff_const.sub contDiff_id))
      (hc.comp_homeomorph (Homeomorph.subLeft x)) hkernel).2
  have hρu := coefficient_input_integrable K hK u hu (metricDensity G)
    ((sqrt_det_contDiffOn G S hG hpos).continuousOn.mono hKS)
  have hSrc : Integrable (fun y => u y * metricDensity G y * κ (x - y)) (μ (ι := ι)) := by
    apply (conv_integrand _ _ hρu hκ hc x).congr
    filter_upwards [] with y
    ring
  have he : (∫ y, u y * (metricDensity G y * κ (x - y) -
      divergence (metricFlux G (translatedKernel κ x)) y) ∂(μ (ι := ι))) =
      (∫ y, u y * metricDensity G y * κ (x - y) ∂(μ (ι := ι))) -
        ∫ y, u y * divergence (metricFlux G (translatedKernel κ x)) y ∂(μ (ι := ι)) := by
    calc
      _ = ∫ y, (u y * metricDensity G y * κ (x - y) -
          u y * divergence (metricFlux G (translatedKernel κ x)) y) ∂(μ (ι := ι)) :=
        integral_congr_ae (Eventually.of_forall (fun y => by ring))
      _ = _ := integral_sub hSrc hD.1
  have hzero := he.symm.trans hz
  exact hD.2.trans (sub_eq_zero.mp hzero).symm

omit [DecidableEq ι] in
private theorem scaled_translated_support
    (κ : CoordinateVector ι → ℝ) {R δ r : ℝ} (p x : CoordinateVector ι)
    (hbound : tsupport κ ⊆ Metric.closedBall 0 R) (hδ : 0 < δ)
    (hx : x ∈ Metric.closedBall p r) (hscale : δ * R ≤ r) :
    tsupport (translatedKernel (scaledKernel κ δ) x) ⊆ Metric.closedBall p (2 * r) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hn : κ (δ⁻¹ • (x - y)) ≠ 0 := by
    change (δ ^ Module.finrank ℝ (CoordinateVector ι))⁻¹ * κ (δ⁻¹ • (x - y)) ≠ 0 at hy
    exact (mul_ne_zero_iff.mp hy).2
  have hN : ‖δ⁻¹ • (x - y)‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hbound (subset_tsupport κ hn)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)] at hN
  have hxy := mul_le_mul_of_nonneg_left hN hδ.le
  rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hxy
  have hyx : dist y x ≤ δ * R := by simpa only [dist_eq_norm, norm_sub_rev] using hxy
  have hxp : dist x p ≤ r := hx
  change dist y p ≤ 2 * r
  exact (dist_triangle y x p).trans (by linarith)

omit [DecidableEq ι] in
/-- Actual compact support and chart openness derive one fixed outer compact set, an inner region, and a positive scale interval valid for ALL inner centers. -/
theorem exists_fixed_outer_scales
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (p : CoordinateVector ι) (hp : p ∈ S)
    (κ : CoordinateVector ι → ℝ) (hc : HasCompactSupport κ) :
    ∃ r R δ₀ : ℝ, 0 < r ∧ 0 < R ∧ 0 < δ₀ ∧
      Metric.closedBall p (2 * r) ⊆ S ∧ tsupport κ ⊆ Metric.closedBall 0 R ∧
      ∀ x ∈ Metric.closedBall p r, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        tsupport (translatedKernel (scaledKernel κ δ) x) ⊆ Metric.closedBall p (2 * r) := by
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.mp hS p hp
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  let r : ℝ := ε / 4
  let R : ℝ := max 1 M
  have hr : 0 < r := div_pos hε (by norm_num)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have houter : Metric.closedBall p (2 * r) ⊆ S :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hεS
  have hbound : tsupport κ ⊆ Metric.closedBall 0 R := by
    intro z hz
    change dist z 0 ≤ R
    rw [dist_zero_right]
    exact (hM z hz).trans (le_max_right 1 M)
  refine ⟨r, R, r / R, hr, hR, div_pos hr hR, houter, hbound, ?_⟩
  intro x hx δ hδ hsmall
  exact scaled_translated_support κ p x hbound hδ hx ((lt_div_iff₀ hR).mp hsmall).le

/-- All displayed centers/scales share the SAME actual localized input in the SAME fixed outer compact set. Every localization premise is derived. -/
theorem exists_fixed_outer_mollified_pdes
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ y ∈ S, (G y).PosDef)
    (w : Lp ℝ 2 (metricCoordinateMeasure G S))
    (hw : ∀ ψ : CoordinateVector ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S →
      (∫ y in S, w y * (metricDensity G y * ψ y - divergence (metricFlux G ψ) y) ∂(μ (ι := ι))) = 0)
    (p : CoordinateVector ι) (hp : p ∈ S)
    (κ : CoordinateVector ι → ℝ) (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) :
    ∃ r R δ₀ : ℝ, ∃ houter : Metric.closedBall p (2 * r) ⊆ S,
      0 < r ∧ 0 < R ∧ 0 < δ₀ ∧ tsupport κ ⊆ Metric.closedBall 0 R ∧
      ∀ x ∈ Metric.closedBall p r, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        let u := localizedInput G S hS hG hpos (Metric.closedBall p (2 * r))
          (isCompact_closedBall p (2 * r)) houter w
        divergence (distributionFlux G (scaledKernel κ δ) u) x =
          ∫ y, u y * metricDensity G y * scaledKernel κ δ (x - y) ∂(μ (ι := ι)) := by
  obtain ⟨r, R, δ₀, hr, hR, hδ₀, houter, hbound, hadmissible⟩ :=
    exists_fixed_outer_scales S hS p hp κ hc
  refine ⟨r, R, δ₀, houter, hr, hR, hδ₀, hbound, ?_⟩
  intro x hx δ hδ hsmall
  exact fixed_outer_mollified_pde G S (Metric.closedBall p (2 * r)) hS hG hpos
    (isCompact_closedBall p (2 * r)) houter w hw (scaledKernel κ δ)
      (scaledKernel_contDiff κ hκ δ) (scaledKernel_hasCompactSupport κ hc hδ)
      x (hadmissible x hx δ hδ hsmall)

end NumStability.Analysis.PartialDifferentialEquations.CoordinateMollifiedDivergence
