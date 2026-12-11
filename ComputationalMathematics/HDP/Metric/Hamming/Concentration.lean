import ComputationalMathematics.HDP.Metric.Hamming.Basic
import ComputationalMathematics.HDP.Scalar.IndependentSums.FiniteProduct
import ComputationalMathematics.HDP.Scalar.SubGaussian.MGF
import ComputationalMathematics.HDP.Scalar.SubGaussian.Law

/-!
# Intrinsic concentration on the normalized Hamming cube

A normalized Hamming Lipschitz bound controls each coordinate oscillation.
Finite-product tensorization gives the actual centered MGF, which controls the
existing intrinsic psi2 norm. Uniform counting measure and law transport then
cover every real function and every measurable uniform realization.
-/

noncomputable section
namespace NumStability.HDP.Metric.Hamming
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Coding
open NumStability.HDP.Scalar.IndependentSums.FiniteProduct
open NumStability.HDP.Scalar.SubGaussian
open scoped NNReal ENNReal BigOperators

/-- A normalized Hamming Lipschitz bound controls the intrinsic norm under arbitrary
independent binary probability factors, with an explicitly nonoptimal universal factor. -/
theorem psiTwoNorm_le_of_lipschitz
    (n : ℕ) (hn : 0 < n)
    (μ : Fin n → Measure (Fin 2)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : BinaryWord n → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * ((hammingDist x y : ℝ) / n)) :
    PsiTwoNorm (Measure.pi μ) (fun x => f x - ∫ y, f y ∂Measure.pi μ) ≤
      ENNReal.ofReal ((4096 * Real.exp 1) * L / Real.sqrt (n : ℝ)) := by
  classical
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let c : Fin n → ℝ≥0 := fun _ => NNReal.mk (L / (n : ℝ)) (div_nonneg hL hnR.le)
  have hosc : CoordinateOscillation f c := by
    intro i x y hxy
    have hd : hammingDist x y ≤ 1 := by
      change (Finset.univ.filter fun j => x j ≠ y j).card ≤ 1
      apply (Finset.card_le_card (t := {i}) ?_).trans
      · simp
      · intro j hj
        simp only [Finset.mem_singleton]
        by_contra hji
        have hne := (Finset.mem_filter.mp hj).2
        exact hne (hxy j hji)
    change |f x - f y| ≤ L / (n : ℝ)
    calc
      |f x - f y| ≤ L * ((hammingDist x y : ℝ) / n) := hf x y
      _ ≤ L * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by exact_mod_cast hd) hnR.le) hL
      _ = L / (n : ℝ) := by ring
  have hsg := canonical_product_subgaussian n (fun _ => Fin 2) μ f c hosc
  have hm : (∫ x, (f x - ∫ y, f y ∂Measure.pi μ) ∂Measure.pi μ) = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _)]
    simp
  have hb := psiTwoNorm_le_of_centered_mgf
    (measurable_of_finite _) hsg hm
  have hsigma : ((∑ i : Fin n, c i ^ 2 : ℝ≥0) : ℝ) = L ^ 2 / (n : ℝ) := by
    simp [c, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hsigma] at hb
  have hsqrt : Real.sqrt (L ^ 2 / (n : ℝ)) = L / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL]
  simpa only [hsqrt, mul_div_assoc] using hb

/-- Every scalar function on the uniform cube obeys the intrinsic bound at its literal real infimum. -/
theorem integrable_and_psiTwoNorm_le_uniform (n : ℕ) (hn : 0 < n) (f : BinaryWord n → ℝ) :
    Integrable f (cubeUniformLaw n) ∧
    PsiTwoNorm (cubeUniformLaw n) (fun x => f x - ∫ y, f y ∂cubeUniformLaw n) ≤
      ENNReal.ofReal ((4096 * Real.exp 1) * sInf (realLipschitzConstants f) / Real.sqrt (n : ℝ)) := by
  refine ⟨Integrable.of_finite, ?_⟩
  have hL := sInf_mem_realLipschitzConstants hn f
  have hL0 := realLipschitzConstant_nonneg hn hL
  have hb := psiTwoNorm_le_of_lipschitz n hn
    (fun _ => bitLaw) f (sInf (realLipschitzConstants f)) hL0 hL
  change PsiTwoNorm (cubeProductLaw n)
    (fun x => f x - ∫ y, f y ∂cubeProductLaw n) ≤ _ at hb
  rwa [product_eq_uniform n] at hb

/-- The same mean-centered bound holds for every measurable realization of the uniform cube law. -/
@[nolint unusedArguments]
theorem integrable_and_psiTwoNorm_le_of_hasLaw
    (n : ℕ) (hn : 0 < n) (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → BinaryWord n)
    (hX : Measurable X) (hLaw : HasLaw X (cubeUniformLaw n) P)
    (f : BinaryWord n → ℝ) :
    Integrable (fun ω => f (X ω)) P ∧
    PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
      ENNReal.ofReal ((4096 * Real.exp 1) * sInf (realLipschitzConstants f) / Real.sqrt (n : ℝ)) := by
  have hf : Measurable f := measurable_of_finite _
  have hpres : MeasurePreserving X P (cubeUniformLaw n) := ⟨hX,hLaw.map_eq⟩
  obtain ⟨hi,hg⟩ := integrable_and_psiTwoNorm_le_uniform n hn f
  have hmean : (∫ z, f (X z) ∂P) = ∫ y, f y ∂cubeUniformLaw n :=
    hLaw.integral_comp hf.aestronglyMeasurable
  refine ⟨hpres.integrable_comp_of_integrable hi, ?_⟩
  rw [hmean, psiTwoNorm_comp_hasLaw hX hLaw (hf.sub_const _)]
  exact hg

/-- One positive numerical constant works before all dimensions, probability spaces,
uniform realizations and scalar functions. No Lipschitz or integrability premise is needed. -/
theorem exists_psiTwoNorm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → BinaryWord n),
        Measurable X → HasLaw X (cubeUniformLaw n) P →
          ∀ f : BinaryWord n → ℝ,
            Integrable (fun ω => f (X ω)) P ∧
              PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
                ENNReal.ofReal (C * sInf (realLipschitzConstants f) / Real.sqrt (n : ℝ)) := by
  refine ⟨4096 * Real.exp 1, by positivity, ?_⟩
  intro n hn Ω _ P _ X hX hLaw f
  exact integrable_and_psiTwoNorm_le_of_hasLaw n hn Ω P X hX hLaw f

end NumStability.HDP.Metric.Hamming
