import ComputationalMathematics.Analysis.Calculus.WeakDerivativePrimitives
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Actual one-dimensional weak derivative representatives

An actual normalized smooth bump and mean subtraction turn arbitrary tests
into zero-mean tests. The genuinely constructed compact smooth primitives of
those tests convert zero weak derivative into an a.e. constant, using the
pinned fundamental lemma. For an integrable force the actual interval
primitive is absolutely continuous; true integration by parts then subtracts
it from the momentum. The first result identifies an a.e. constant; the
second constructs the actual absolutely continuous momentum representative.
There is no continuity assumption on the original momentum or on Q'.
These are scalar real analysis results; coordinate momentum extraction and
strong Euler--Lagrange/curve smoothness remain later geometric obligations.
-/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Function Metric
open scoped Topology ContDiff NNReal
namespace NumStability.Analysis.Calculus.WeakDerivativeRepresentative

open WeakDerivativePrimitives

private theorem test_mul_integrable {H ψ : ℝ → ℝ} {U : Set ℝ}
    (hH : LocallyIntegrableOn H U) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    Integrable (fun t => ψ t * H t) := by
  have hind : (tsupport ψ).indicator (fun t => ψ t • H t) =
      (fun t => ψ t • H t) := by
    apply indicator_eq_self.mpr
    intro t ht
    by_contra hmem
    have hz := image_eq_zero_of_notMem_tsupport hmem
    exact ht (by simp only [hz, zero_smul])
  change Integrable (fun t => ψ t • H t)
  rw [← hind, indicator_smul]
  have hi : Integrable ((tsupport ψ).indicator H) (volume : Measure ℝ) := by
    rw [integrable_indicator_iff hψc.measurableSet]
    exact hH.integrableOn_compact_subset hψU hψc
  have hp : Integrable (ψ • (tsupport ψ).indicator H) (volume : Measure ℝ) :=
    hi.smul_of_top_right (hψ.memLp_top_of_hasCompactSupport hψc volume)
  simpa only [Pi.smul_apply] using! hp

private theorem exists_normalized_test {a b : ℝ} (hab : a < b) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      tsupport β ⊆ Ioo a b ∧ (∫ t, β t) = 1 := by
  let m : ℝ := (a + b) / 2
  let r : ℝ := (b - a) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  let f : ContDiffBump m := ⟨r / 2, r, half_pos hr, by linarith⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, ?_,
    f.integral_normed⟩
  rw [f.tsupport_normed_eq]
  intro t ht
  have ht' : |t - m| ≤ r := by
    simpa only [mem_closedBall, Real.dist_eq] using ht
  have hbounds := abs_le.mp ht'
  dsimp [m, r] at hbounds
  constructor <;> linarith

private theorem exists_inner_support_interval {a b : ℝ} (hab : a < b)
    {ψ β : ℝ → ℝ} (hψc : HasCompactSupport ψ) (hβc : HasCompactSupport β)
    (hψU : tsupport ψ ⊆ Ioo a b) (hβU : tsupport β ⊆ Ioo a b) :
    ∃ c d : ℝ, a < c ∧ d < b ∧
      tsupport ψ ∪ tsupport β ⊆ Ioo c d := by
  let m : ℝ := (a + b) / 2
  let K := (tsupport ψ ∪ tsupport β) ∪ {m}
  have hK : IsCompact K := (hψc.union hβc).union isCompact_singleton
  have hne : K.Nonempty := ⟨m, Or.inr (mem_singleton m)⟩
  have hKU : K ⊆ Ioo a b := by
    intro t ht
    rcases ht with (hψ | hβ) | hm
    · exact hψU hψ
    · exact hβU hβ
    · have htm : t = m := mem_singleton_iff.mp hm
      subst t
      dsimp [m]
      constructor <;> linarith
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
  refine ⟨(a + u) / 2, (v + b) / 2, ?_, ?_, ?_⟩
  · have := (hKU hu).1
    linarith
  · have := (hKU hv).2
    linarith
  · intro t ht
    have htu : u ≤ t := hmin (Or.inl ht)
    have htv : t ≤ v := hmax (Or.inl ht)
    have hau := (hKU hu).1
    have hvb := (hKU hv).2
    constructor <;> linarith

/-- Zero weak derivative implies an actual a.e. constant on an open interval.
The constant is derived using an actual normalized bump and mean-subtracted
tests; no constancy, regularity or primitive oracle is a premise. -/
theorem ae_eq_const_of_integral_deriv_mul_eq_zero (H : ℝ → ℝ) (a b : ℝ)
    (hab : a < b) (hH : LocallyIntegrableOn H (Ioo a b))
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → (∫ t, deriv η t * H t) = 0) :
    ∃ c : ℝ, ∀ᵐ t, t ∈ Ioo a b → H t = c := by
  obtain ⟨β, hβ, hβc, hβU, hβone⟩ := exists_normalized_test hab
  let c : ℝ := ∫ t, β t * H t
  have hβH := test_mul_integrable hH hβ.continuous hβc hβU
  have hmean (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψU : tsupport ψ ⊆ Ioo a b) :
      (∫ t, ψ t * H t) = (∫ t, ψ t) * c := by
    let M : ℝ := ∫ t, ψ t
    let f : ℝ → ℝ := fun t => ψ t - M * β t
    have hf : ContDiff ℝ ∞ f := hψ.sub (hβ.const_smul M)
    have hψi : Integrable ψ (volume : Measure ℝ) :=
      hψ.continuous.integrable_of_hasCompactSupport hψc
    have hβi : Integrable β (volume : Measure ℝ) :=
      hβ.continuous.integrable_of_hasCompactSupport hβc
    have hzero : (∫ t, f t) = 0 := by
      rw [show f = (fun t => ψ t - M * β t) from rfl,
        integral_sub hψi (hβi.const_mul M), integral_const_mul, hβone]
      dsimp [M]
      ring
    obtain ⟨u, v, hau, hvb, hsupports⟩ :=
      exists_inner_support_interval hab hψc hβc hψU hβU
    have hfu : support f ⊆ Ioo u v := by
      intro t ht
      by_cases hψt : ψ t = 0
      · have hβt : β t ≠ 0 := by
          intro hz
          exact ht (by simp only [f, hψt, hz, mul_zero, sub_self])
        exact hsupports (Or.inr (subset_tsupport β hβt))
      · exact hsupports (Or.inl (subset_tsupport ψ hψt))
    obtain ⟨η, hη, hηc, hηsupp, hηderiv⟩ :=
      exists_smooth_compact_primitive f hf u v hfu hzero
    have hηU : tsupport η ⊆ Ioo a b := fun t ht =>
      ⟨hau.trans_le (hηsupp ht).1, (hηsupp ht).2.trans_lt hvb⟩
    have hw := hweak η hη hηc hηU
    have hd : deriv η = f := funext fun t => (hηderiv t).deriv
    rw [hd] at hw
    have hψH := test_mul_integrable hH hψ.continuous hψc hψU
    have he : (fun t => f t * H t) =
        (fun t => ψ t * H t) - (fun t => M * (β t * H t)) := by
      funext t
      dsimp [f]
      ring
    rw [he] at hw
    change (∫ t, ψ t * H t - M * (β t * H t)) = 0 at hw
    rw [integral_sub hψH (hβH.const_mul M), integral_const_mul] at hw
    exact sub_eq_zero.mp hw
  have hconstant : LocallyIntegrableOn (fun _ : ℝ => c) (Ioo a b) :=
    continuous_const.locallyIntegrable.locallyIntegrableOn _
  have hz : ∀ᵐ t, t ∈ Ioo a b → H t - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hH.sub hconstant)
    intro ψ hψ hψc hψU
    have hψi : Integrable ψ (volume : Measure ℝ) :=
      hψ.continuous.integrable_of_hasCompactSupport hψc
    have hψH := test_mul_integrable hH hψ.continuous hψc hψU
    have he : (fun t => ψ t • (H t - c)) =
        (fun t => ψ t * H t) - (fun t => ψ t * c) := by
      funext t
      simp only [smul_eq_mul, Pi.sub_apply]
      ring
    change (∫ t, ψ t • (H t - c)) = 0
    rw [he]
    change (∫ t, ψ t * H t - ψ t * c) = 0
    rw [integral_sub hψH (hψi.mul_const c), integral_mul_const,
      hmean ψ hψ hψc hψU]
    ring
  refine ⟨c, ?_⟩
  filter_upwards [hz] with t ht hmem
  exact sub_eq_zero.mp (ht hmem)

/-- The actual integrable force constructs an actual absolutely continuous
representative of any scalar weak derivative on an interval. In particular,
no continuity or absolute continuity of the original momentum is assumed. -/
theorem exists_absolutelyContinuous_representative_of_weakDerivative
    (P F : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hP : IntegrableOn P (Icc a b)) (hF : IntervalIntegrable F volume a b)
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b →
        (∫ t, deriv η t * P t) = -(∫ t, η t * F t)) :
    ∃ c : ℝ,
      (∀ᵐ t, t ∈ Ioo a b → P t = c + ∫ s in a..t, F s) ∧
      AbsolutelyContinuousOnInterval (fun t => c + ∫ s in a..t, F s) a b ∧
      (∀ᵐ t, t ∈ uIcc a b →
        HasDerivAt (fun t => c + ∫ s in a..t, F s) (F t) t) := by
  let U : ℝ → ℝ := fun t => ∫ s in a..t, F s
  obtain ⟨hUAC, hUd⟩ := intervalPrimitive_absolutelyContinuous_ae_hasDerivAt F a b hF
  have hUc : ContinuousOn U (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hUAC.continuousOn
  have hUi : IntegrableOn U (Icc a b) := hUc.integrableOn_Icc
  have hlocalP : LocallyIntegrableOn P (Ioo a b) :=
    hP.locallyIntegrableOn.mono_set (fun t ht => ⟨ht.1.le, ht.2.le⟩)
  have hlocalU : LocallyIntegrableOn U (Ioo a b) :=
    hUi.locallyIntegrableOn.mono_set (fun t ht => ⟨ht.1.le, ht.2.le⟩)
  have hlocalH : LocallyIntegrableOn (fun t => P t - U t) (Ioo a b) :=
    hlocalP.sub hlocalU
  have hweakH : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → (∫ t, deriv η t * (P t - U t)) = 0 := by
    intro η hη hηc hηU
    obtain ⟨K, hηLip⟩ :=
      ContDiff.lipschitzWith_of_hasCompactSupport hηc hη (by simp)
    have hηAC : AbsolutelyContinuousOnInterval η a b :=
      hηLip.lipschitzOnWith.absolutelyContinuousOnInterval
    have hηa : η a = 0 := image_eq_zero_of_notMem_tsupport
      (fun ha => (lt_irrefl a) (hηU ha).1)
    have hηb : η b = 0 := image_eq_zero_of_notMem_tsupport
      (fun hb => (lt_irrefl b) (hηU hb).2)
    have hηdU : tsupport (deriv η) ⊆ Ioo a b := tsupport_deriv_subset.trans hηU
    have hηdC : Continuous (deriv η) := (contDiff_infty_iff_deriv.mp hη).2.continuous
    have hηdP := test_mul_integrable hlocalP hηdC hηc.deriv hηdU
    have hηdUt := test_mul_integrable hlocalU hηdC hηc.deriv hηdU
    have hderivInt : (∫ t in a..b, deriv U t * η t) =
        ∫ t in a..b, F t * η t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hUd] with t ht hmem
      exact congrArg (fun z : ℝ => z * η t) (ht (uIoc_subset_uIcc hmem)).deriv
    have hleft : (∫ t in a..b, U t * deriv η t) = ∫ t, deriv η t * U t := by
      calc
        _ = ∫ t in a..b, deriv η t * U t := by
          apply intervalIntegral.integral_congr_ae
          exact Filter.Eventually.of_forall fun t _ => mul_comm _ _
        _ = _ := intervalIntegral.integral_eq_integral_of_support_subset (by
          intro t ht
          have hdt : deriv η t ≠ 0 := by
            intro hz
            exact ht (by simp only [hz, zero_mul])
          have htu := hηU (support_deriv_subset hdt)
          exact ⟨htu.1, htu.2.le⟩)
    have hright : (∫ t in a..b, F t * η t) = ∫ t, η t * F t := by
      calc
        _ = ∫ t in a..b, η t * F t := by
          apply intervalIntegral.integral_congr_ae
          exact Filter.Eventually.of_forall fun t _ => mul_comm _ _
        _ = _ := intervalIntegral.integral_eq_integral_of_support_subset (by
          intro t ht
          have hnt : η t ≠ 0 := by
            intro hz
            exact ht (by simp only [hz, zero_mul])
          have htu := hηU (subset_tsupport η hnt)
          exact ⟨htu.1, htu.2.le⟩)
    have hIBP : (∫ t in a..b, U t * deriv η t) =
        U b * η b - U a * η a - (∫ t in a..b, deriv U t * η t) :=
      hUAC.integral_mul_deriv_eq_deriv_mul hηAC
    simp only [hηa, hηb, mul_zero, sub_self, zero_sub] at hIBP
    rw [hderivInt, hleft, hright] at hIBP
    have he : (fun t => deriv η t * (P t - U t)) =
        (fun t => deriv η t * P t) - (fun t => deriv η t * U t) := by
      funext t
      simp only [Pi.sub_apply]
      ring
    rw [he]
    change (∫ t, deriv η t * P t - deriv η t * U t) = 0
    rw [integral_sub hηdP hηdUt, hweak η hη hηc hηU, hIBP]
    ring
  obtain ⟨c, hc⟩ := ae_eq_const_of_integral_deriv_mul_eq_zero
    (fun t => P t - U t) a b hab hlocalH hweakH
  refine ⟨c, ?_, ?_, ?_⟩
  · filter_upwards [hc] with t ht hmem
    have he := ht hmem
    dsimp [U] at he
    linarith
  · simpa only [AbsolutelyContinuousOnInterval, dist_add_left] using hUAC
  · filter_upwards [hUd] with t ht hmem
    exact (ht hmem).const_add c

end NumStability.Analysis.Calculus.WeakDerivativeRepresentative
