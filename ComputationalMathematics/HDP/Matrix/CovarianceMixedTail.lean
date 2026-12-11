import ComputationalMathematics.HDP.Matrix.MixedTail
import ComputationalMathematics.HDP.Matrix.CovarianceBernsteinApplication
import ComputationalMathematics.HDP.Matrix.CovarianceIncrement
import ComputationalMathematics.HDP.Matrix.CovarianceMomentSteps
import ComputationalMathematics.HDP.Matrix.CovarianceIntrinsicDimension
import Mathlib.Tactic

/-! Intrinsic mixed-tail estimates for actual iid sample second moments.

The trace-to-norm ratio uses total real division, giving zero when the population
matrix is zero. The probability estimate retains that case and singular matrices.
This convention is stated explicitly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.CovarianceMixedTail
open NumStability
open RankOneSamples RankOneMoments RealSpectral CenteredRankOneVariance

/-- Real `n × n` matrices form a real normed space for the elementwise norm. -/
local instance realMatrixNormedSpace {n : ℕ} : NormedSpace ℝ (Mat n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

/-- The totalized trace ratio satisfies the exact product identity even at R=0,
provided the genuine PSD trace bounds hold. No inverse of R is used at zero. -/
lemma trace_eq_totalized_ratio_mul {n : ℕ} {t R : ℝ}
    (ht : 0 ≤ t) (htr : t ≤ (n : ℝ) * R) :
    t = (t / R) * R := by
  by_cases hzero : R = 0
  · have htzero : t = 0 := by
      rw [hzero, mul_zero] at htr
      exact le_antisymm htr ht
    simp only [htzero, hzero, div_zero, zero_mul]
  · exact (div_mul_cancel₀ t hzero).symm

/-- Scalar normalization of the exact Bernstein threshold. It uses the true
variance bound and increment constant, not a hypothesized covariance tail. -/
lemma normalized_mixed_rate_le_two {m K t R d s v : ℝ}
    (hm : 0 < m) (hR : 0 ≤ R) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (htd : t = d * R) (hv : v ≤ K ^ 2 * m * t * R) :
    m⁻¹ * (Real.sqrt (2 * v * s) + (2 / 3 : ℝ) * (2 * K ^ 2 * t) * s) ≤
      2 * (Real.sqrt (K ^ 2 * d * s / m) + K ^ 2 * d * s / m) * R := by
  let a : ℝ := K ^ 2 * d * s / m
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hrad : 2 * v * s ≤ 2 * m ^ 2 * a * R ^ 2 := by
    calc
      2 * v * s ≤ 2 * (K ^ 2 * m * t * R) * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hs
      _ = 2 * m ^ 2 * a * R ^ 2 := by
        rw [htd]
        dsimp only [a]
        field_simp [hm.ne']
  have hroot : Real.sqrt (2 * v * s) ≤ 2 * m * Real.sqrt a * R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hrad.trans ?_⟩
    calc
      2 * m ^ 2 * a * R ^ 2 ≤ 4 * m ^ 2 * a * R ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg m) ha) (sq_nonneg R)]
      _ = (2 * m * Real.sqrt a * R) ^ 2 := by
        ring_nf
        rw [Real.sq_sqrt ha]
        ring
  have hlin : m⁻¹ * ((2 / 3 : ℝ) * (2 * K ^ 2 * t) * s) = (4 / 3 : ℝ) * a * R := by
    rw [htd]
    dsimp only [a]
    field_simp [hm.ne']
    ring
  calc
    _ = m⁻¹ * Real.sqrt (2 * v * s) + (4 / 3 : ℝ) * a * R := by rw [mul_add, hlin]
    _ ≤ m⁻¹ * (2 * m * Real.sqrt a * R) + (4 / 3 : ℝ) * a * R :=
      add_le_add (mul_le_mul_of_nonneg_left hroot (inv_nonneg.mpr hm.le)) le_rfl
    _ = 2 * Real.sqrt a * R + (4 / 3 : ℝ) * a * R := by
      field_simp [hm.ne']
    _ ≤ 2 * (Real.sqrt a + a) * R := by nlinarith [mul_nonneg ha hR]

/-- Actual iid covariance error has an intrinsic mixed tail, with universal C=2.
All population/sample laws are arbitrary, vectors need not have mean zero, and
zero/singular populations are included. The ratio uses an explicit mathematical
zero convention, with its zero convention explicitly recorded. -/
theorem iid_covariance_error_mixed_tail_two {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ωs) [IsProbabilityMeasure Q]
    (X : Ω → Vec n) (hX : Measurable X) (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P))
    (Xi : Fin m → Ωs → Vec n) (hXi : ∀ i, Measurable (Xi i))
    (hind : iIndepFun Xi Q) (hid : ∀ i, IdentDistrib (Xi i) X Q P) :
    let S : Mat n := meanOuter P X
    let d : ℝ := Matrix.trace S / realMatrixOperatorNorm S
    let error : Ωs → ℝ := fun ω => realMatrixOperatorNorm
      ((m : ℝ)⁻¹ • (∑ i : Fin m, outer (Xi i ω)) - S)
    0 ≤ d ∧ d ≤ (n : ℝ) ∧
    (S = 0 → d = 0) ∧ Integrable error Q ∧
    ∀ u : ℝ, 0 ≤ u →
      1 - 2 * Real.exp (-u) ≤ Q.real {ω | error ω ≤
        2 * (Real.sqrt (K ^ 2 * d * (Real.log (n : ℝ) + u) / (m : ℝ)) +
          K ^ 2 * d * (Real.log (n : ℝ) + u) / (m : ℝ)) * realMatrixOperatorNorm S} := by
  classical
  let S : Mat n := meanOuter P X
  let R : ℝ := realMatrixOperatorNorm S
  let t : ℝ := Matrix.trace S
  let d : ℝ := t / R
  let M : ℝ := 2 * K ^ 2 * t
  let Zpop : Ω → Mat n := fun ω => outer (X ω) - S
  let Z : Fin m → Ωs → Mat n := fun i ω => outer (Xi i ω) - S
  let error : Ωs → ℝ := fun ω => realMatrixOperatorNorm
    ((m : ℝ)⁻¹ • (∑ i : Fin m, outer (Xi i ω)) - S)
  let v : ℝ := realMatrixOperatorNorm (∑ i : Fin m, ∫ ω, (Z i ω) ^ 2 ∂Q)
  obtain ⟨hAi, hS, htrace, hLower, hUpper, _, hChain⟩ :=
    CovarianceIncrement.population_increment_chain P X hX h2 K hK hb
  have hR : 0 ≤ R := norm_nonneg (realMatrixContinuousLinearMap S)
  have ht : 0 ≤ t := hR.trans hLower
  have htd : t = d * R := trace_eq_totalized_ratio_mul ht hUpper
  have hbPop : ∀ᵐ ω ∂P, realMatrixOperatorNorm (Zpop ω) ≤ M := by
    filter_upwards [hChain] with ω hω
    exact hω.2.2
  obtain ⟨hM, _, _, _, hiPop, _, _, hmeanPop⟩ :=
    CovarianceBernsteinApplication.population_centered_data_of_bound P X hX h2 hbPop
  have hmap : Measurable (fun x : Vec n => outer x - S) := by
    unfold outer
    fun_prop
  have hmZ : ∀ i, Measurable (Z i) := fun i => hmap.comp (hXi i)
  have hlawZ (i : Fin m) : IdentDistrib (Z i) Zpop Q P := (hid i).comp hmap
  have hmeanZ (i : Fin m) : (∫ ω, Z i ω ∂Q) = 0 := by
    rw [(hlawZ i).integral_eq]
    exact hmeanPop
  have hsymZ : ∀ i, ∀ᵐ ω ∂Q, ∀ a b, Z i ω a b = Z i ω b a := by
    intro i
    apply Filter.Eventually.of_forall
    intro ω a b
    change outer (Xi i ω) a b - S a b = outer (Xi i ω) b a - S b a
    dsimp only [S]
    rw [(rawPSD_outer (Xi i ω)).1 a b, hS.1 a b]
  have hindZ : iIndepFun Z Q := by
    simpa only [Function.comp_def, Z] using
      hind.comp (fun _ => fun x : Vec n => outer x - S) (fun _ => hmap)
  have hbZ : ∀ i, ∀ᵐ ω ∂Q, realMatrixOperatorNorm (Z i ω) ≤ M :=
    CovarianceIncrement.sample_increment_bound P Q X Xi hX h2 hid K hK hb
  obtain ⟨_, _, _, _, hvariance⟩ :=
    CovarianceMomentSteps.variance_proxy_of_population_bound P Q X Xi hX h2 hid K hK hb
  have hv : v ≤ K ^ 2 * (m : ℝ) * t * R := by
    simpa only [v, Z, S, t, R, pow_two] using hvariance
  obtain ⟨hd, hdN, hiError, _⟩ :=
    CovarianceIntrinsicDimension.expected_iid_secondMoment_error_le_intrinsic_192
      hn hm P Q X hX h2 K hK hb Xi hXi hind hid
  have hd0 : 0 ≤ d := hd
  have hdUpper : d ≤ (n : ℝ) := hdN
  have hdZero : S = 0 → d = 0 := by
    intro hzero
    simp only [d, t, R, hzero, Matrix.trace_zero, zero_div]
  have hmreal : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmInv : 0 ≤ (m : ℝ)⁻¹ := (inv_pos.mpr hmreal).le
  have herror (ω : Ωs) : error ω =
      (m : ℝ)⁻¹ * realMatrixOperatorNorm (∑ i : Fin m, Z i ω) := by
    simpa only [error, Z, real_operatorNorm_smul, abs_of_nonneg hmInv] using
      congrArg (fun B : Mat n => realMatrixOperatorNorm B)
        (BoundedSampleSecondMoment.sample_error_eq_scaled_centered_sum hm
          (fun i : Fin m => outer (Xi i ω)) S)
  refine ⟨hd0, hdUpper, hdZero, hiError, ?_⟩
  intro u hu
  have hs : 0 ≤ Real.log (n : ℝ) + u := by
    have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    exact add_nonneg (Real.log_pos hnR).le hu
  have hraw := MixedTail.real_symmetric_sum_mixed_tail hn Q Z hmZ hsymZ hmeanZ hM hbZ hindZ u hu
  have hrate := normalized_mixed_rate_le_two hmreal hR hd0 hs htd hv
  refine hraw.trans (measureReal_mono (μ := Q) ?_)
  intro ω hω
  change error ω ≤ _
  rw [herror ω]
  exact (mul_le_mul_of_nonneg_left hω hmInv).trans hrate

end NumStability.HDP.Matrix.CovarianceMixedTail
