import ComputationalMathematics.HDP.Vector.GaussianNormConcentration
import ComputationalMathematics.HDP.Scalar.SubGaussianMinimality
import ComputationalMathematics.HDP.Scalar.SubGaussianCentering
import Mathlib.Tactic

/-! # Gaussian norm concentration around the actual expectation

A shell estimate around the square root of the dimension transfers to the
actual mean with one constant independent of the law, realization and dimension.
-/
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NumStability.HDP.Vector.Gaussian
open NumStability.HDP.Scalar.SubGaussian

/-- One positive universal constant bounds the actual expectation-centered Euclidean norm of every finite standard Gaussian vector, including dimension zero. -/
theorem standardGaussianNorm_centered_gauge_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) → IsStandardNormal P X →
      Integrable (fun ω => ‖WithLp.toLp 2 (fun i => X i ω)‖) P ∧
        PsiTwoGauge P (fun ω => ‖WithLp.toLp 2 (fun i => X i ω)‖ -
          ∫ z, ‖WithLp.toLp 2 (fun i => X i z)‖ ∂P) ≤ ENNReal.ofReal C := by
  obtain ⟨c, hc, htail⟩ := standardGaussianEuclideanNormDeviation_tail
  obtain ⟨D, hD, hGauge, _⟩ := psiTwoGauge_le_of_property_absolute.{u,u}
  let K : ℝ := (Real.sqrt c)⁻¹
  have hK : 0 < K := inv_pos.mpr (Real.sqrt_pos.mpr hc)
  let C : ℝ := (1 + 32 * Real.exp 1) * (D * K)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n Ω _ P _ X hmeas hX
  by_cases hn : n = 0
  · subst n
    have hz : ∀ ω, ‖WithLp.toLp 2 (fun i => X i ω)‖ = (0 : ℝ) := by
      intro ω
      have he : WithLp.toLp 2 (fun i => X i ω) =
          (0 : EuclideanSpace ℝ (Fin 0)) := Subsingleton.elim _ _
      rw [he, norm_zero]
    simp only [hz, integral_zero, sub_zero]
    exact ⟨integrable_zero _ _ _, by rw [psiTwoGauge_zero]; exact bot_le⟩
  · let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    let Y : Ω → ℝ := fun ω => ‖WithLp.toLp 2 (fun i => X i ω)‖
    let g : Ω → ℝ := fun ω => Y ω - Real.sqrt n
    have hYmeas : Measurable Y :=
      ((WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval hmeas)).norm
    have hgmeas : Measurable g := hYmeas.sub measurable_const
    have hnorm : ∀ ω, Y ω = NumStability.vecNorm2 (fun i => X i ω) := by
      intro ω
      simp [Y, EuclideanSpace.norm_eq, NumStability.vecNorm2, NumStability.vecNorm2Sq,
        Real.norm_eq_abs, sq_abs]
    have hKsq : K ^ 2 = c⁻¹ := by
      dsimp [K]
      rw [inv_pow, Real.sq_sqrt hc.le]
    have ht : SubGaussianProperty P g .tail K := by
      refine ⟨hgmeas, hK, ?_⟩
      intro t ht
      have h := htail X hmeas hX ht
      have hexp : -t ^ 2 / K ^ 2 = -(c * t ^ 2) := by rw [hKsq, div_inv_eq_mul]; ring
      simpa only [g, hnorm, hexp] using h
    have hb : PsiTwoGauge P g ≤ ENNReal.ofReal (D * K) :=
      hGauge hgmeas .tail (by intro h; cases h) hK ht
    have hfinite : PsiTwoGauge P g < ∞ := hb.trans_lt ENNReal.ofReal_lt_top
    have hsub : IsSubGaussian P g :=
      (isSubGaussian_iff_psiTwoNorm_finite).mpr hfinite
    have hgint : Integrable g P := by
      have h := (psiTwoGaugeToLpMomentGrowth hgmeas hfinite).2 1 (by norm_num)
      apply (integrable_norm_iff hgmeas.aestronglyMeasurable).mp
      simpa only [Real.rpow_one, Real.norm_eq_abs] using h.1
    have hYint : Integrable Y P := by
      convert hgint.add (integrable_const (Real.sqrt (n : ℝ))) using 1
      funext ω
      dsimp [g]
      ring
    have hcenter : (fun ω => g ω - ∫ z, g z ∂P) =
        (fun ω => Y ω - ∫ z, Y z ∂P) := by
      dsimp only [g]
      rw [integral_sub hYint (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      funext ω
      ring
    have hcb := (centeredSubGaussianPsiTwoNorm hsub).2
    change PsiTwoGauge P (fun ω => g ω - ∫ z, g z ∂P) ≤
      ENNReal.ofReal (1 + 32 * Real.exp 1) * PsiTwoGauge P g at hcb
    rw [hcenter] at hcb
    refine ⟨hYint, hcb.trans ?_⟩
    calc
      ENNReal.ofReal (1 + 32 * Real.exp 1) * PsiTwoGauge P g ≤
          ENNReal.ofReal (1 + 32 * Real.exp 1) * ENNReal.ofReal (D * K) :=
        mul_le_mul_right hb _
      _ = ENNReal.ofReal C := by rw [← ENNReal.ofReal_mul (by positivity)]


end NumStability.HDP.Vector.Gaussian
