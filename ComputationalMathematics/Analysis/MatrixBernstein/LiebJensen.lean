import ComputationalMathematics.Analysis.MatrixInequalities.LiebTrace.Concavity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lieb Jensen inequality for arbitrary probability laws

The closed order band `positiveBand a b` is compact and uniformly strictly
positive when `a > 0`. Continuity on this band supplies the integrability needed
to integrate Lieb trace concavity for arbitrary measurable probability laws.

The main APIs are `integral_liebTrace_le_liebTrace_integral_of_positiveBand`
and `integral_trace_exp_add_le_of_exp_positiveBand`, in
`NumStability.MatrixBernsteinGeneralLaw`. No finite-support assumption is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ComplexOrder MatrixOrder

namespace NumStability.MatrixBernsteinGeneralLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex C⋆-matrices as a normed algebra over `ℚ`, by restriction of scalars from `ℂ`. -/
local instance cstarRatNormedAlgebra : NormedAlgebra ℚ (CStarMatrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (CStarMatrix ι ι ℂ)

local instance cstarContinuousStar : ContinuousStar (CStarMatrix ι ι ℂ) := by
  change ContinuousStar (Matrix ι ι ℂ)
  infer_instance

/-- Closed uniformly positive matrix order band. -/
def positiveBand (a b : ℝ) : Set (CStarMatrix ι ι ℂ) :=
  Icc ((a : ℂ) • (1 : CStarMatrix ι ι ℂ)) ((b : ℂ) • (1 : CStarMatrix ι ι ℂ))

lemma real_smul_mono {A B : CStarMatrix ι ι ℂ} (hAB : A ≤ B)
    {r : ℝ} (hr : 0 ≤ r) : r • A ≤ r • B := by
  change (r : ℂ) • A ≤ (r : ℂ) • B
  exact smul_le_smul_of_nonneg_left hAB (by exact_mod_cast hr)

lemma positiveBand_convex (a b : ℝ) : Convex ℝ (positiveBand (ι := ι) a b) := by
  intro A hA B hB r s hr hs hrs
  constructor
  · calc
      (a : ℂ) • (1 : CStarMatrix ι ι ℂ) =
          r • ((a : ℂ) • (1 : CStarMatrix ι ι ℂ)) +
            s • ((a : ℂ) • (1 : CStarMatrix ι ι ℂ)) := by
              change (a : ℂ) • (1 : CStarMatrix ι ι ℂ) =
                (r : ℂ) • ((a : ℂ) • (1 : CStarMatrix ι ι ℂ)) +
                  (s : ℂ) • ((a : ℂ) • (1 : CStarMatrix ι ι ℂ))
              rw [← add_smul, ← Complex.ofReal_add, hrs, Complex.ofReal_one, one_smul]
      _ ≤ r • A + s • B := add_le_add (real_smul_mono hA.1 hr) (real_smul_mono hB.1 hs)
  · calc
      r • A + s • B ≤ r • ((b : ℂ) • (1 : CStarMatrix ι ι ℂ)) +
          s • ((b : ℂ) • (1 : CStarMatrix ι ι ℂ)) :=
        add_le_add (real_smul_mono hA.2 hr) (real_smul_mono hB.2 hs)
      _ = (b : ℂ) • (1 : CStarMatrix ι ι ℂ) := by
        change (r : ℂ) • ((b : ℂ) • (1 : CStarMatrix ι ι ℂ)) +
            (s : ℂ) • ((b : ℂ) • (1 : CStarMatrix ι ι ℂ)) =
              (b : ℂ) • (1 : CStarMatrix ι ι ℂ)
        rw [← add_smul, ← Complex.ofReal_add, hrs, Complex.ofReal_one, one_smul]

lemma positiveBand_isClosed (a b : ℝ) : IsClosed (positiveBand (ι := ι) a b) :=
  isClosed_Icc

lemma positiveBand_strictlyPositive {a b : ℝ} (ha : 0 < a)
    {A : CStarMatrix ι ι ℂ} (hA : A ∈ positiveBand a b) : IsStrictlyPositive A := by
  have hbase := cstarMatrix_pos_real_smul_one_isStrictlyPositive (ι := ι) ha
  have hp := hbase.add_nonneg (sub_nonneg.mpr hA.1)
  convert hp using 1; abel

lemma positiveBand_spectrum_subset {a b : ℝ} {A : CStarMatrix ι ι ℂ}
    (hA : A ∈ positiveBand a b) : spectrum ℝ A ⊆ Icc a b := by
  intro x hx
  constructor
  · have hn : 0 ≤ A - algebraMap ℝ (CStarMatrix ι ι ℂ) a := by
      simpa [Algebra.algebraMap_eq_smul_one] using sub_nonneg.mpr hA.1
    have hxsub : x - a ∈ spectrum ℝ (A - algebraMap ℝ (CStarMatrix ι ι ℂ) a) := by
      rw [← spectrum.sub_singleton_eq A a]
      exact ⟨x, hx, a, by simp, rfl⟩
    have hp := cstarMatrix_spectrum_nonneg_of_nonneg hn hxsub
    linarith
  · exact cstarMatrix_spectrum_le_of_le_real_smul_one hA.2 hx

lemma continuousOn_log_positiveBand {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (CFC.log : CStarMatrix ι ι ℂ → CStarMatrix ι ι ℂ)
      (positiveBand a b) := by
  have hlog : ContinuousOn Real.log (Icc a b) :=
    Real.continuousOn_log.mono (fun x hx => ne_of_gt (ha.trans_le hx.1))
  change ContinuousOn (cfc Real.log) (positiveBand a b)
  exact (continuousOn_cfc (CStarMatrix ι ι ℂ) isCompact_Icc Real.log hlog).mono
    (fun A hA => ⟨(positiveBand_strictlyPositive ha hA).isSelfAdjoint,
      positiveBand_spectrum_subset hA⟩)

omit [DecidableEq ι] in
lemma continuous_liebTrace_realTrace :
    Continuous (fun A : CStarMatrix ι ι ℂ => (cstarMatrixTrace A).re) := by
  unfold cstarMatrixTrace
  fun_prop

lemma continuousOn_liebTrace_positiveBand {a b : ℝ} (ha : 0 < a)
    {H : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H) :
    ContinuousOn (liebTraceFunctional H) (positiveBand (ι := ι) a b) := by
  have he : ContinuousOn
      (fun A : CStarMatrix ι ι ℂ => NormedSpace.exp (H + CFC.log A))
      (positiveBand a b) :=
    NormedSpace.exp_continuous.comp_continuousOn
      (continuousOn_const.add (continuousOn_log_positiveBand ha))
  exact (continuous_liebTrace_realTrace.comp_continuousOn he).congr
    (fun A _ => liebTraceFunctional_eq_normedSpace_exp hH)

/-- Arbitrary-law Jensen for the actual Lieb functional on a closed positive
band. Every mathematical premise is a domain or integrability condition. -/
theorem integral_liebTrace_le_liebTrace_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 < a) {H : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H)
    {M : Ω → CStarMatrix ι ι ℂ}
    (hband : ∀ᵐ ω ∂μ, M ω ∈ positiveBand a b)
    (hM : Integrable M μ)
    (hF : Integrable (fun ω => liebTraceFunctional H (M ω)) μ) :
    (∫ ω, liebTraceFunctional H (M ω) ∂μ) ≤
      liebTraceFunctional H (∫ ω, M ω ∂μ) := by
  have hsubset : positiveBand (ι := ι) a b ⊆ strictPositiveCStarMatrixCone := by
    intro A hA
    exact positiveBand_strictlyPositive ha hA
  have hc : ConcaveOn ℝ (positiveBand (ι := ι) a b) (liebTraceFunctional H) :=
    (liebTraceConcavityTarget_all hH).subset hsubset (positiveBand_convex a b)
  exact hc.le_map_integral (continuousOn_liebTrace_positiveBand ha hH)
    (positiveBand_isClosed a b) hband hM hF


/-- In finite matrix dimension a closed positive band is compact. -/
lemma positiveBand_isCompact {a b : ℝ} (ha : 0 < a) :
    IsCompact (positiveBand (ι := ι) a b) := by
  let : FiniteDimensional ℂ (CStarMatrix ι ι ℂ) :=
    (CStarMatrix.ofMatrixL : Matrix ι ι ℂ ≃L[ℂ] CStarMatrix ι ι ℂ).toLinearEquiv.finiteDimensional
  let : FiniteDimensional ℝ (CStarMatrix ι ι ℂ) :=
    FiniteDimensional.trans ℝ ℂ (CStarMatrix ι ι ℂ)
  have hbdd : Bornology.IsBounded (positiveBand (ι := ι) a b) := by
    apply (isBounded_iff_forall_norm_le).2
    refine ⟨‖(b : ℂ) • (1 : CStarMatrix ι ι ℂ)‖, ?_⟩
    intro A hA
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
      hA.2 (positiveBand_strictlyPositive ha hA).nonneg
  exact Metric.isCompact_iff_isClosed_bounded.2 ⟨positiveBand_isClosed a b, hbdd⟩

/-- The band itself supplies integrability of a measurable matrix-valued law. -/
lemma integrable_of_positiveBand
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 < a) {M : Ω → CStarMatrix ι ι ℂ}
    (hm : AEStronglyMeasurable M μ) (hband : ∀ᵐ ω ∂μ, M ω ∈ positiveBand a b) :
    Integrable M μ := by
  apply (integrable_const ‖(b : ℂ) • (1 : CStarMatrix ι ι ℂ)‖).mono' hm
  filter_upwards [hband] with ω hω
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    hω.2 (positiveBand_strictlyPositive ha hω).nonneg

/-- Continuity and compactness derive scalar Lieb-functional integrability;
no separate scalar-integrability or Jensen bound is assumed. -/
lemma integrable_liebTrace_of_positiveBand
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 < a) {H : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H)
    {M : Ω → CStarMatrix ι ι ℂ} (hm : AEStronglyMeasurable M μ)
    (hband : ∀ᵐ ω ∂μ, M ω ∈ positiveBand a b) :
    Integrable (fun ω => liebTraceFunctional H (M ω)) μ := by
  classical
  borelize (CStarMatrix ι ι ℂ)
  let g : CStarMatrix ι ι ℂ → ℝ :=
    (positiveBand a b).piecewise (liebTraceFunctional H) (fun _ => 0)
  have hc := continuousOn_liebTrace_positiveBand (ι := ι) (b := b) ha hH
  have hg : Measurable g :=
    hc.measurable_piecewise continuousOn_const (positiveBand_isClosed a b).measurableSet
  have hgm : AEStronglyMeasurable (fun ω => g (M ω)) μ :=
    (hg.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
  have hfm : AEStronglyMeasurable (fun ω => liebTraceFunctional H (M ω)) μ := by
    apply hgm.congr
    filter_upwards [hband] with ω hω
    simp only [g, Set.piecewise, ite_eq_left hω]
  obtain ⟨C, hC⟩ := (positiveBand_isCompact (ι := ι) (b := b) ha).exists_bound_of_continuousOn hc
  apply (integrable_const C).mono' hfm
  filter_upwards [hband] with ω hω
  exact hC (M ω) hω

/-- General-law positive-band Jensen with both integrabilities derived. -/
theorem integral_liebTrace_le_liebTrace_integral_of_positiveBand
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 < a) {H : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H)
    {M : Ω → CStarMatrix ι ι ℂ} (hm : AEStronglyMeasurable M μ)
    (hband : ∀ᵐ ω ∂μ, M ω ∈ positiveBand a b) :
    (∫ ω, liebTraceFunctional H (M ω) ∂μ) ≤ liebTraceFunctional H (∫ ω, M ω ∂μ) :=
  integral_liebTrace_le_liebTrace_integral μ ha hH hband
    (integrable_of_positiveBand μ ha hm hband)
    (integrable_liebTrace_of_positiveBand μ ha hH hm hband)

/-- Bounded general-law one-step trace-exponential domination. Uniformly positive
order-band bounds ensure continuity and integrability of the Lieb functional. -/
theorem integral_trace_exp_add_le_of_exp_positiveBand
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 < a) {H : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H)
    {Z : Ω → CStarMatrix ι ι ℂ} (hZ : ∀ᵐ ω ∂μ, IsSelfAdjoint (Z ω))
    (hm : AEStronglyMeasurable (fun ω => NormedSpace.exp (Z ω)) μ)
    (hband : ∀ᵐ ω ∂μ, NormedSpace.exp (Z ω) ∈ positiveBand a b) :
    (∫ ω, (cstarMatrixTrace (NormedSpace.exp (H + Z ω))).re ∂μ) ≤
      (cstarMatrixTrace (NormedSpace.exp
        (H + CFC.log (∫ ω, NormedSpace.exp (Z ω) ∂μ)))).re := by
  have hj := integral_liebTrace_le_liebTrace_integral_of_positiveBand μ ha hH hm hband
  have heq : (fun ω => liebTraceFunctional H (NormedSpace.exp (Z ω))) =ᵐ[μ]
      (fun ω => (cstarMatrixTrace (NormedSpace.exp (H + Z ω))).re) := by
    filter_upwards [hZ] with ω hω
    rw [liebTraceFunctional_eq_normedSpace_exp hH,
      cstarMatrix_log_normedSpace_exp_of_isSelfAdjoint (Z ω) hω]
  rw [integral_congr_ae heq, liebTraceFunctional_eq_normedSpace_exp hH] at hj
  exact hj

end NumStability.MatrixBernsteinGeneralLaw

end
