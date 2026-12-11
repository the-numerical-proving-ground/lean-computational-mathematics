import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Basic

/-!
# Conditional integration for an independent pair

The actual conditional expectation given the full first variable is the integral
against the actual law of the second variable. Arbitrary measurable source spaces
are retained; only the second codomain needs the standard Borel hypothesis used
by the genuine regular conditional-distribution construction.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NumStability.Probability.IndependentConditionalIntegration

/-- Independence makes the actual conditional expectation an ordinary integral
in the independent second input, almost everywhere on the original space. -/
theorem condExp_pair_of_indep
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → A} {Y : Ω → B} (hT : Measurable T) (hY : Measurable Y)
    (hind : IndepFun T Y μ) {f : A × B → ℝ} (hf : StronglyMeasurable f)
    (hi : Integrable (fun o => f (T o, Y o)) μ) :
    condExp (MeasurableSpace.comap T inferInstance) μ (fun o => f (T o, Y o)) =ᵐ[μ]
      (fun o => ∫ z, f (T o, Y z) ∂μ) := by
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hT.aemeasurable hY.aemeasurable).mp hind
  have hk : condDistrib Y T μ =ᵐ[μ.map T] Kernel.const A (μ.map Y) := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hT hY
    simpa only [Measure.compProd_const] using hjoint
  have hko := ae_of_ae_map hT.aemeasurable hk
  have hc := condExp_prod_ae_eq_integral_condDistrib hT hY.aemeasurable hf hi
  filter_upwards [hc, hko] with o ho hkernel
  rw [hkernel] at ho
  change condExp (MeasurableSpace.comap T inferInstance) μ (fun z => f (T z, Y z)) o =
    ∫ y, f (T o, y) ∂μ.map Y at ho
  have hfs : AEStronglyMeasurable (fun y : B => f (T o, y)) (μ.map Y) :=
    (hf.comp_measurable
      (show Measurable (fun y : B => (T o, y)) from measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact ho.trans (integral_map hY.aemeasurable hfs)

end NumStability.Probability.IndependentConditionalIntegration
