import ComputationalMathematics.Analysis.Geometry.CoordinateLaplacianGreen
import ComputationalMathematics.Analysis.Geometry.CoordinateMetricBochner
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Product calculus of the actual coordinate metric Laplacian

The actual finite inverse-metric gradient, existing connection Leibniz rule
and literal trace prove the product rule, without an operator profile.
The original Pi norm and every finite index, including empty, are retained.
No graph-core approximation or convergence is asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Analysis.Geometry.CoordinateMetricProductCalculus

open CoordinateKoszul CoordinateMetricGradient CoordinateCovariantDerivative
open CoordinateCovariantDivergence CoordinateLaplacianGreen CoordinateMetricIntegrationByParts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual first derivatives and the actual inverse Gram give the pointwise
gradient product law. No smoothness or positivity of G is needed for this law. -/
theorem metricGradient_mul
    (G : CoordinateVector ι → Matrix ι ι ℝ) (f h : CoordinateVector ι → ℝ)
    (p : CoordinateVector ι) (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) :
    metricGradient G (f * h) p = f p • metricGradient G h p + h p • metricGradient G f p := by
  ext i
  change (∑ j, (G p)⁻¹ i j * fderiv ℝ (f * h) p (Pi.single j 1)) =
    f p * (∑ j, (G p)⁻¹ i j * fderiv ℝ h p (Pi.single j 1)) +
      h p * (∑ j, (G p)⁻¹ i j * fderiv ℝ f p (Pi.single j 1))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hd : fderiv ℝ (f * h) p (Pi.single j 1) =
      f p * fderiv ℝ h p (Pi.single j 1) + h p * fderiv ℝ f p (Pi.single j 1) := by
    exact congrArg (fun L : CoordinateVector ι →L[ℝ] ℝ => L (Pi.single j 1))
      (fderiv_mul hf hh)
  rw [hd]
  ring

/-- The actual coordinate connection trace is additive in differentiable
fields. This follows from its already proved actual connection sum rule. -/
theorem covariantDivergence_add
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (V W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hV : DifferentiableAt ℝ V p) (hW : DifferentiableAt ℝ W p) :
    covariantDivergence G (V + W) p = covariantDivergence G V p + covariantDivergence G W p := by
  have hrow (i : ι) :
      covariantDerivative G (fun _ => Pi.single i 1) (V + W) p i =
        covariantDerivative G (fun _ => Pi.single i 1) V p i +
          covariantDerivative G (fun _ => Pi.single i 1) W p i := by
    exact congrArg (fun v : CoordinateVector ι => v i)
      (covariantDerivative_add_right G _ V W p hV hW)
  rw [covariantDivergence_eq_sum, covariantDivergence_eq_sum, covariantDivergence_eq_sum]
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib]

/-- Genuine scalar-field Leibniz for the actual covariant-divergence trace,
with reconstruction of the actual directional derivative from the finite basis. -/
theorem covariantDivergence_smul
    (G : CoordinateVector ι → Matrix ι ι ℝ) (a : CoordinateVector ι → ℝ)
    (V : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (ha : DifferentiableAt ℝ a p) (hV : DifferentiableAt ℝ V p) :
    covariantDivergence G (fun q => a q • V q) p =
      a p * covariantDivergence G V p + fderiv ℝ a p (V p) := by
  have hrow (i : ι) :
      covariantDerivative G (fun _ => Pi.single i 1) (fun q => a q • V q) p i =
        a p * covariantDerivative G (fun _ => Pi.single i 1) V p i +
          fderiv ℝ a p (Pi.single i 1) * V p i := by
    exact congrArg (fun v : CoordinateVector ι => v i)
      (covariantDerivative_leibniz G a _ V p ha hV)
  rw [covariantDivergence_eq_sum, covariantDivergence_eq_sum]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp : (∑ i, fderiv ℝ a p (Pi.single i 1) * V p i) = fderiv ℝ a p (V p) :=
    differentialCoordinates_pairing a p (V p)
  rw [hp]

/-- Positive definiteness gives symmetry of the actual two differential /
metric-gradient pairings, with no replacement inner product or gradient. -/
theorem differential_metricGradient_symmetry
    (G : CoordinateVector ι → Matrix ι ι ℝ) (f h : CoordinateVector ι → ℝ)
    (p : CoordinateVector ι) (hp : (G p).PosDef) :
    fderiv ℝ f p (metricGradient G h p) = fderiv ℝ h p (metricGradient G f p) := by
  have he := metricGradient_pairing G f p (metricGradient G h p) hp
  rw [metricGradient_metric_image G h p hp, dotProduct_comm,
    differentialCoordinates_pairing] at he
  exact he.symm

/-- Product rule for the actual coordinate covariant div-grad Laplacian.
Only the actual local smooth positive metric and genuine smooth scalar data
are hypotheses; empty finite index sets and original norms remain unchanged. -/
theorem metricLaplacian_mul
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ p ∈ S, (G p).PosDef)
    (f h : CoordinateVector ι → ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    metricLaplacian G (f * h) p =
      f p * metricLaplacian G h p + h p * metricLaplacian G f p +
        2 * fderiv ℝ f p (metricGradient G h p) := by
  have hfd : DifferentiableAt ℝ f p := (hf.differentiable (by simp)) p
  have hhd : DifferentiableAt ℝ h p := (hh.differentiable (by simp)) p
  have hgfd : DifferentiableAt ℝ (metricGradient G f) p :=
    ((metricGradient_contDiffOn G f S hS hG hf.contDiffOn hpos).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hghd : DifferentiableAt ℝ (metricGradient G h) p :=
    ((metricGradient_contDiffOn G h S hS hG hh.contDiffOn hpos).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hgrad : metricGradient G (f * h) =
      (fun q => f q • metricGradient G h q) + (fun q => h q • metricGradient G f q) := by
    funext q
    exact metricGradient_mul G f h q ((hf.differentiable (by simp)) q)
      ((hh.differentiable (by simp)) q)
  have hfg : DifferentiableAt ℝ (fun q => f q • metricGradient G h q) p := hfd.smul hghd
  have hhg : DifferentiableAt ℝ (fun q => h q • metricGradient G f q) p := hhd.smul hgfd
  unfold metricLaplacian
  rw [hgrad, covariantDivergence_add G
    (fun q => f q • metricGradient G h q) (fun q => h q • metricGradient G f q) p hfg hhg,
    covariantDivergence_smul G f _ p hfd hghd,
    covariantDivergence_smul G h _ p hhd hgfd,
    differential_metricGradient_symmetry G h f p (hpos p hp)]
  ring

/-- The literal inverse-metric coefficient of a test derivative. -/
def inverseMetricTestCoefficient (G : CoordinateVector ι → Matrix ι ι ℝ)
    (σ : CoordinateVector ι → ℝ) (i j : ι) (q : CoordinateVector ι) : ℝ :=
  (G q)⁻¹ i j * fderiv ℝ σ q (Pi.single i 1)

/-- Actual inverse metric smoothness and the true compact derivative support
give a globally smooth compact coefficient, without a supplied extension. -/
theorem inverse_metric_test_coefficient_regular
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (σ : CoordinateVector ι → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hcσ : HasCompactSupport σ) (hsσ : tsupport σ ⊆ S) (i j : ι) :
    ContDiff ℝ ∞ (inverseMetricTestCoefficient G σ i j) ∧
      HasCompactSupport (inverseMetricTestCoefficient G σ i j) ∧
      tsupport (inverseMetricTestCoefficient G σ i j) ⊆ tsupport σ := by
  have hs : tsupport (inverseMetricTestCoefficient G σ i j) ⊆ tsupport σ := by
    apply closure_minimal _ (isClosed_tsupport σ)
    intro q hq
    by_contra hn
    apply hq
    simp only [inverseMetricTestCoefficient, fderiv_of_notMem_tsupport ℝ hn,
      zero_apply, mul_zero]
  have hd : ContDiff ℝ ∞ (fun q => fderiv ℝ σ q (Pi.single i 1)) :=
    (hσ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hl : ContDiffOn ℝ ∞ (inverseMetricTestCoefficient G σ i j) S :=
    (CoordinateCoefficientRegularity.inverse_metric_entry_contDiffOn G S hG hpos i j).mul
      hd.contDiffOn
  refine ⟨?_, hcσ.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ tsupport σ
  · exact hl.contDiffAt (hS.mem_nhds (hsσ hq))
  · have hn : q ∉ tsupport (inverseMetricTestCoefficient G σ i j) := fun h => hq (hs h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

/-- The literal full coefficient of one weak derivative in the cutoff
Laplacian cross term; both the factor two and the finite sum are actual. -/
def metricCrossCoefficient (G : CoordinateVector ι → Matrix ι ι ℝ)
    (σ : CoordinateVector ι → ℝ) (j : ι) (q : CoordinateVector ι) : ℝ :=
  2 * ∑ i, inverseMetricTestCoefficient G σ i j q

/-- Every actual summed cross coefficient is globally smooth and compact,
supported in the original cutoff, including an empty coordinate family. -/
theorem metric_cross_coefficient_regular
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (σ : CoordinateVector ι → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hcσ : HasCompactSupport σ) (hsσ : tsupport σ ⊆ S) (j : ι) :
    ContDiff ℝ ∞ (metricCrossCoefficient G σ j) ∧
      HasCompactSupport (metricCrossCoefficient G σ j) ∧
      tsupport (metricCrossCoefficient G σ j) ⊆ tsupport σ := by
  have hi (i : ι) := inverse_metric_test_coefficient_regular G S hS hG hpos σ hσ hcσ hsσ i j
  have hs : tsupport (metricCrossCoefficient G σ j) ⊆ tsupport σ := by
    apply closure_minimal _ (isClosed_tsupport σ)
    intro q hq
    by_contra hn
    apply hq
    have hz (i : ι) : inverseMetricTestCoefficient G σ i j q = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn ((hi i).2.2 h))
    simp only [metricCrossCoefficient, hz, Finset.sum_const_zero, mul_zero]
  refine ⟨?_, hcσ.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro i _
  exact (hi i).1

/-- Actual neighborhood equality gives equality of the actual div-grad
Laplacian, without any metric regularity premise outside that neighborhood. -/
theorem metricLaplacian_congr_germ
    (G : CoordinateVector ι → Matrix ι ι ℝ) (f h : CoordinateVector ι → ℝ)
    (p : CoordinateVector ι) (he : f =ᶠ[𝓝 p] h) :
    metricLaplacian G f p = metricLaplacian G h p := by
  have hgrad : metricGradient G f =ᶠ[𝓝 p] metricGradient G h := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr he] with q hq
    have hd : differentialCoordinates f q = differentialCoordinates h q := by
      funext i
      change fderiv ℝ f q (Pi.single i 1) = fderiv ℝ h q (Pi.single i 1)
      rw [hq.fderiv_eq]
    exact congrArg (fun v => (G q)⁻¹ *ᵥ v) hd
  unfold metricLaplacian covariantDivergence covariantEndomorphism
  rw [hgrad.fderiv_eq, hgrad.eq_of_nhds]

/-- The actual coordinate metric Laplacian annihilates every constant,
without needing metric regularity or positivity for this algebraic fact. -/
theorem metricLaplacian_const
    (G : CoordinateVector ι → Matrix ι ι ℝ) (c : ℝ) (p : CoordinateVector ι) :
    metricLaplacian G (fun _ => c) p = 0 := by
  have hgrad : metricGradient G (fun _ => c) = 0 := by
    funext q
    have hd : differentialCoordinates (fun _ : CoordinateVector ι => c) q = 0 := by
      ext i
      simp only [differentialCoordinates, fderiv_const_apply,
        zero_apply, Pi.zero_apply]
    rw [metricGradient, hd, Matrix.mulVec_zero]
    rfl
  rw [metricLaplacian, hgrad, covariantDivergence_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp [covariantDerivative]

/-- The actual Laplacian has no support outside the original scalar support.
No smoothness of the metric outside that support is required. -/
theorem metricLaplacian_tsupport_subset
    (G : CoordinateVector ι → Matrix ι ι ℝ) (σ : CoordinateVector ι → ℝ) :
    tsupport (metricLaplacian G σ) ⊆ tsupport σ := by
  apply closure_minimal _ (isClosed_tsupport σ)
  intro p hp
  by_contra hn
  exact hp ((metricLaplacian_congr_germ G σ (fun _ => 0) p
    (notMem_tsupport_iff_eventuallyEq.mp hn)).trans (metricLaplacian_const G 0 p))

/-- The literal principal coefficient that converts a density-weighted
local divergence into the normalized metric Laplacian cutoff term. -/
def inverseDensityTestCoefficient (G : CoordinateVector ι → Matrix ι ι ℝ)
    (σ : CoordinateVector ι → ℝ) (q : CoordinateVector ι) : ℝ :=
  σ q * (metricDensity G q)⁻¹

/-- Actual positive density, its actual smoothness and compact cutoff zero
germs derive the principal coefficient's global smoothness and compactness. -/
theorem inverse_density_test_coefficient_regular
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (σ : CoordinateVector ι → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hcσ : HasCompactSupport σ) (hsσ : tsupport σ ⊆ S) :
    ContDiff ℝ ∞ (inverseDensityTestCoefficient G σ) ∧
      HasCompactSupport (inverseDensityTestCoefficient G σ) ∧
      tsupport (inverseDensityTestCoefficient G σ) ⊆ tsupport σ := by
  have hs : tsupport (inverseDensityTestCoefficient G σ) ⊆ tsupport σ :=
    tsupport_mul_subset_left
  have hρ : ∀ q ∈ S, metricDensity G q ≠ 0 := fun q hq =>
    (Real.sqrt_pos.mpr (hpos q hq).det_pos).ne'
  have hl : ContDiffOn ℝ ∞ (inverseDensityTestCoefficient G σ) S :=
    hσ.contDiffOn.mul ((sqrt_det_contDiffOn G S hG hpos).inv hρ)
  refine ⟨?_, hcσ.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ tsupport σ
  · exact hl.contDiffAt (hS.mem_nhds (hsσ hq))
  · have hn : q ∉ tsupport (inverseDensityTestCoefficient G σ) := fun h => hq (hs h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

/-- The literal lower-order value coefficient is itself globally smooth and
compact when the original smooth cutoff lies in the actual metric domain. -/
theorem metric_laplacian_cutoff_regular
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (σ : CoordinateVector ι → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (hcσ : HasCompactSupport σ) (hsσ : tsupport σ ⊆ S) :
    ContDiff ℝ ∞ (metricLaplacian G σ) ∧ HasCompactSupport (metricLaplacian G σ) ∧
      tsupport (metricLaplacian G σ) ⊆ tsupport σ := by
  have hs := metricLaplacian_tsupport_subset G σ
  have hl := CoordinateMetricBochner.metricLaplacian_contDiffOn G S hS hG hpos σ hσ.contDiffOn
  refine ⟨?_, hcσ.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ tsupport σ
  · exact hl.contDiffAt (hS.mem_nhds (hsσ hq))
  · have hn : q ∉ tsupport (metricLaplacian G σ) := fun h => hq (hs h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)


end NumStability.Analysis.Geometry.CoordinateMetricProductCalculus
