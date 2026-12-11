import ComputationalMathematics.HDP.Scalar.SubGaussian.Limits
import ComputationalMathematics.HDP.Scalar.SubGaussianCentering
import Mathlib.Tactic

/-!
# Centered sub-Gaussian bounds under limits

A common finite positive centered gauge bound passes through almost-everywhere limits with bounded means, using the existing Fatou and centering APIs.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
open NumStability.HDP.Scalar.SubGaussian
namespace NumStability.HDP.Scalar.SubGaussian.CenteredLimits

/-- A finite positive centered gauge bound passes through almost-everywhere
limits, with a universal factor. Ordinary expectations stay on their finite
integral domains; no convergence of the expectations is assumed. -/
theorem centered_gauge_ae_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ) (Y : Ω → ℝ) (M R : ℝ)
    (hR : 0 < R) (hZ : ∀ k, Measurable (Z k))
    (_hZI : ∀ k, Integrable (Z k) μ) (hY : Measurable Y) (hYI : Integrable Y μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => Z k ω) atTop (𝓝 (Y ω)))
    (hcenters : ∀ k, (∫ ω, Z k ω ∂μ) ∈ Icc (-M) M)
    (hg : ∀ k, PsiTwoNorm μ (fun ω => Z k ω - ∫ η, Z k η ∂μ) ≤ ENNReal.ofReal R) :
    PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
      ENNReal.ofReal (2 * (1 + 32 * Real.exp 1) * R) := by
  have hbounds : ∀ k, (∫⁻ ω, ENNReal.ofReal
      (Real.exp ((Z k ω - ∫ η, Z k η ∂μ)^2/(2*R)^2)) ∂μ) ≤ 2 := by
    intro k
    exact Limits.lintegral_exp_square_of_gauge_le μ _ R hR (hg k)
  obtain ⟨c, _hc, hb⟩ := Limits.exists_center_of_ae_limit μ Z Y
    (fun k => ∫ ω, Z k ω ∂μ) M (2*R) hZ hlim hcenters hbounds
  let X : Ω → ℝ := fun ω => Y ω - c
  have hXm : Measurable X := hY.sub measurable_const
  have hp := Limits.squarePoint_of_lintegral_exp_bound μ X (2*R) hXm (by positivity) hb
  have hGauge : PsiTwoNorm μ X ≤ ENNReal.ofReal (2*R) :=
    psiTwoGauge_le_of_squarePoint hp
  have hSub : IsSubGaussian μ X := isSubGaussian_iff_psiTwoNorm_finite.mpr
    (hGauge.trans_lt ENNReal.ofReal_lt_top)
  have hCenter := (centeredSubGaussianPsiTwoNorm hSub).2
  have hMean : (∫ ω, X ω ∂μ) = (∫ ω, Y ω ∂μ) - c := by
    dsimp [X]
    rw [integral_sub hYI (integrable_const c)]
    simp
  have hEq : (fun ω => X ω - ∫ η, X η ∂μ) =
      (fun ω => Y ω - ∫ η, Y η ∂μ) := by
    funext ω
    rw [hMean]
    dsimp [X]
    ring
  rw [hEq] at hCenter
  calc
    PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
        ENNReal.ofReal (1+32*Real.exp 1) * PsiTwoNorm μ X := hCenter
    _ ≤ ENNReal.ofReal (1+32*Real.exp 1) * ENNReal.ofReal (2*R) :=
      mul_le_mul_right hGauge _
    _ = ENNReal.ofReal (2*(1+32*Real.exp 1)*R) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+32*Real.exp 1)]
      congr 1
      ring

end NumStability.HDP.Scalar.SubGaussian.CenteredLimits
end
