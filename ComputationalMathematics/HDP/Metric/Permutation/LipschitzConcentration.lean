import ComputationalMathematics.HDP.Metric.Permutation.Lipschitz
import ComputationalMathematics.HDP.Metric.Permutation.Concentration

/-!
# Uniform-permutation concentration at the real Lipschitz infimum

The attained least nonnegative real constant supplies the existing witness-based
concentration bound for every function on the finite permutation group. The same
universal constant works for every measurable uniform realization.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Equiv
open scoped BigOperators ENNReal
namespace NumStability.HDP.Metric.Permutation
open NumStability.HDP.Metric
open NumStability.HDP.Scalar.SubGaussian

/-- Uniform permutation concentration at the least nonnegative real constant,
for every function and every measurable uniform realization. -/
theorem integrable_and_psiTwoNorm_le_sInf_of_hasLaw
    (n : ℕ) (hn : 0 < n) (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Perm (Fin n))
    (hX : Measurable X) (hLaw : HasLaw X (uniformLaw n) P) (f : Perm (Fin n) → ℝ) :
    Integrable (fun ω => f (X ω)) P ∧
    PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
      ENNReal.ofReal ((12288 * Real.exp 1) *
        sInf (nonnegativeLipschitzConstants f) / Real.sqrt (n : ℝ)) := by
  have hL := sInf_nonnegativeLipschitzConstants_mem n hn f
  exact Permutation.integrable_and_psiTwoNorm_le_of_hasLaw n hn Ω P X hX hLaw f
    (sInf (nonnegativeLipschitzConstants f)) hL.1 hL.2

/-- One positive absolute constant works for every positive dimension, probability
space, measurable uniform realization and real function, at its least
nonnegative real Lipschitz constant. -/
theorem exists_universal_sInf_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ), 0 < n →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Perm (Fin n)),
        Measurable X → HasLaw X (uniformLaw n) P →
          ∀ f : Perm (Fin n) → ℝ,
            Integrable (fun ω => f (X ω)) P ∧
              PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
                ENNReal.ofReal (D * sInf (nonnegativeLipschitzConstants f) /
                  Real.sqrt (n : ℝ)) := by
  obtain ⟨D, hD, hall⟩ := Permutation.exists_universal_witness_bound
  refine ⟨D, hD, ?_⟩
  intro n hn Ω _ P _ X hX hLaw f
  have hL := sInf_nonnegativeLipschitzConstants_mem n hn f
  exact hall n hn Ω P X hX hLaw f (sInf (nonnegativeLipschitzConstants f)) hL.1 hL.2


end NumStability.HDP.Metric.Permutation
