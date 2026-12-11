import ComputationalMathematics.HDP.Metric.Permutation.Insertion
import ComputationalMathematics.HDP.Scalar.IndependentSums.FiniteProduct
import ComputationalMathematics.HDP.Scalar.SubGaussian.MGF
import ComputationalMathematics.HDP.Scalar.SubGaussian.Law

/-!
# Concentration of Lipschitz functions of a uniform permutation

Independent insertion coordinates give oscillation at most 3L/n for the
normalized Hamming metric. Finite-product tensorization and the existing
intrinsic-gauge API yield a universal, explicitly nonoptimal bound. The
Lipschitz parameter is an explicit nonnegative real witness.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Equiv
open scoped BigOperators NNReal ENNReal
namespace NumStability.HDP.Metric.Permutation
open NumStability.HDP.Probability
open NumStability.HDP.Scalar.IndependentSums.FiniteProduct
open NumStability.HDP.Scalar.SubGaussian

/-- Witness-based uniform-permutation concentration with one loose numerical
factor, valid for every n>0 (including the singleton n=1) and every L>=0. -/
theorem psiTwoNorm_le_uniform_of_lipschitz
    (n : ℕ) (hn : 0 < n) (f : Perm (Fin n) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ p q, |f p - f q| ≤ L * normalizedDistance p q) :
    Integrable f (uniformLaw n) ∧
    PsiTwoNorm (uniformLaw n)
      (fun p => f p - ∫ q, f q ∂uniformLaw n) ≤
        ENNReal.ofReal ((12288 * Real.exp 1) * L / Real.sqrt (n : ℝ)) := by
  classical
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let F : Choices n → ℝ := fun x => f (choicePermEquiv n x)
  let c : Fin n → ℝ≥0 := fun _ => NNReal.mk (3 * L / (n : ℝ)) (div_nonneg (by positivity) hnR.le)
  have hosc : CoordinateOscillation F c := by
    intro i x y hxy
    have hd := choicePermEquiv_coordinate_hamming n i x y hxy
    change |f (choicePermEquiv n x) - f (choicePermEquiv n y)| ≤ 3 * L / (n : ℝ)
    calc
      _ ≤ L * normalizedDistance (choicePermEquiv n x) (choicePermEquiv n y) := hf _ _
      _ ≤ L * (3 / (n : ℝ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by exact_mod_cast hd) hnR.le) hL
      _ = _ := by ring
  have hsg := canonical_product_subgaussian n (fun i => Fin (i.val + 1))
    (fun i => FiniteUniform.law (Fin (i.val + 1))) F c hosc
  change HasSubgaussianMGF (fun x => F x - ∫ y, F y ∂choiceProductLaw n)
    (∑ i, c i ^ 2) (choiceProductLaw n) at hsg
  have hm : (∫ x, (F x - ∫ y, F y ∂choiceProductLaw n) ∂choiceProductLaw n) = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _)]
    simp
  have hb := psiTwoNorm_le_of_centered_mgf (measurable_of_finite _) hsg hm
  have hsigma : ((∑ i : Fin n, c i ^ 2 : ℝ≥0) : ℝ) = (3 * L) ^ 2 / (n : ℝ) := by
    simp [c, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hsigma] at hb
  have hsqrt : Real.sqrt ((3 * L) ^ 2 / (n : ℝ)) = (3 * L) / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 3 * L)]
  rw [hsqrt] at hb
  have hconstant : (4096 * Real.exp 1) * (3 * L / Real.sqrt (n : ℝ)) =
      (12288 * Real.exp 1) * L / Real.sqrt (n : ℝ) := by ring
  rw [hconstant] at hb
  have hLaw := choicePermEquiv_hasLaw n
  have hfmeas : Measurable f := measurable_of_finite _
  have hmean : (∫ y, F y ∂choiceProductLaw n) = ∫ p, f p ∂uniformLaw n :=
    hLaw.integral_comp hfmeas.aestronglyMeasurable
  change PsiTwoNorm (choiceProductLaw n)
    (fun x => f (choicePermEquiv n x) - ∫ y, F y ∂choiceProductLaw n) ≤ _ at hb
  rw [hmean, psiTwoNorm_comp_hasLaw (measurable_of_finite _) hLaw
    (hfmeas.sub_const _)] at hb
  exact ⟨Integrable.of_finite, hb⟩

/-- Every measurable uniform realization inherits the same witness-based bound. -/
@[nolint unusedArguments]
theorem integrable_and_psiTwoNorm_le_of_hasLaw
    (n : ℕ) (hn : 0 < n) (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Perm (Fin n))
    (hX : Measurable X) (hLaw : HasLaw X (uniformLaw n) P)
    (f : Perm (Fin n) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ p q, |f p - f q| ≤ L * normalizedDistance p q) :
    Integrable (fun ω => f (X ω)) P ∧
    PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
      ENNReal.ofReal ((12288 * Real.exp 1) * L / Real.sqrt (n : ℝ)) := by
  have hfmeas : Measurable f := measurable_of_finite _
  have hpres : MeasurePreserving X P (uniformLaw n) := ⟨hX, hLaw.map_eq⟩
  obtain ⟨hi, hb⟩ := psiTwoNorm_le_uniform_of_lipschitz n hn f L hL hf
  have hmean : (∫ z, f (X z) ∂P) = ∫ y, f y ∂uniformLaw n :=
    hLaw.integral_comp hfmeas.aestronglyMeasurable
  refine ⟨hpres.integrable_comp_of_integrable hi, ?_⟩
  rw [hmean, psiTwoNorm_comp_hasLaw hX hLaw (hfmeas.sub_const _)]
  exact hb

/-- One constant is chosen before all dimensions, probability spaces, realizations,
functions and explicit nonnegative Lipschitz witnesses. -/
theorem exists_universal_witness_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ), 0 < n →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Perm (Fin n)),
        Measurable X → HasLaw X (uniformLaw n) P →
          ∀ (f : Perm (Fin n) → ℝ) (L : ℝ), 0 ≤ L →
            (∀ p q, |f p - f q| ≤ L * normalizedDistance p q) →
              Integrable (fun ω => f (X ω)) P ∧
                PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
                  ENNReal.ofReal (D * L / Real.sqrt (n : ℝ)) := by
  refine ⟨12288 * Real.exp 1, by positivity, ?_⟩
  intro n hn Ω _ P _ X hX hLaw f L hL hf
  exact integrable_and_psiTwoNorm_le_of_hasLaw n hn Ω P X hX hLaw f L hL hf


end NumStability.HDP.Metric.Permutation
