import ComputationalMathematics.HDP.Matrix.ConditionalLieb
import ComputationalMathematics.HDP.Matrix.RealSpectral.LogMGF

/-!
# Conditional real matrix trace-MGF iteration

Every partial trace is integrable for actual bounded real matrices. Conditioning
on the full earlier real tuple and eliminating the next independent matrix gives
an almost-everywhere conditional Lieb bound and its integrated inequality. Finite
iteration yields the single-trace MGF bound for every genuine spectral logarithm
of the exponential means. Centering is unnecessary; empty families are retained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.RealSpectral.ConditionalIteration
open NumStability
open NumStability.HDP.Matrix.RealSpectral
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.CGF
open NumStability.MatrixBernsteinGeneralLaw.SumMGF
open NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization

/-- Sigma-algebra of the complete earlier real matrix tuple, including the
empty tuple at zero. -/
@[instance_reducible]
def earlierSigma {n N : ℕ} {Ω : Type u}
    (X : Fin N → Ω → RealMatrix n) (k : ℕ) : MeasurableSpace Ω :=
  letI : MeasurableSpace (RealMatrix n) := borel _
  MeasurableSpace.comap (fun o => fun i : {i : Fin N // i.val < k} => X i.val o)
    inferInstance

/-- The real normed space structure `Matrix.normedSpace` on real `n × n` matrices. -/
local instance realNS (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMS (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _
local instance realBS (n : ℕ) : BorelSpace (RealMatrix n) := ⟨rfl⟩
/-- The Borel σ-algebra on complex `n × n` C⋆-matrices. -/
local instance complexMS (n : ℕ) : MeasurableSpace (CStarMatrix (Fin n) (Fin n) ℂ) := borel _
local instance complexBS (n : ℕ) : BorelSpace (CStarMatrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
local instance complexFD (n : ℕ) : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ]
    CStarMatrix (Fin n) (Fin n) ℂ).toLinearEquiv.finiteDimensional
local instance realFD (n : ℕ) : FiniteDimensional ℝ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  FiniteDimensional.trans ℝ ℂ _
/-- The rational normed algebra structure on complex C⋆-matrices, by restriction of scalars from
`ℂ`. -/
local instance ratNA (n : ℕ) : NormedAlgebra ℚ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private theorem complex_exp_smul {n : ℕ} (θ : ℝ) (A : RealMatrix n) :
    NormedSpace.exp (θ • finiteComplexCStarMatrix A) =
      finiteComplexCStarMatrix (finiteMatrixExp (θ • A)) := by
  have hs : finiteComplexCStarMatrix (θ • A) = θ • finiteComplexCStarMatrix A :=
    map_smul realMatrixComplexificationCLM θ A
  have he : finiteComplexCStarMatrix (finiteMatrixExp (θ • A)) =
      NormedSpace.exp (finiteComplexCStarMatrix (θ • A)) :=
    finiteComplexCStarMatrix_finiteMatrixExp (θ • A)
  rw [hs] at he
  exact he.symm

/-- Sum with the earlier summands retained and every later summand replaced
by its prescribed spectral logarithm. -/
def partialMatrix {n N : ℕ} {Ω : Type u}
    (X : Fin N → Ω → RealMatrix n) (L : Fin N → RealMatrix n) (θ : ℝ)
    (k : ℕ) (o : Ω) : RealMatrix n :=
  ∑ i : Fin N, if i.val < k then θ • X i o else L i

/-- Actual unnormalized trace of the matrix exponential at a partial stage. -/
def partialTrace {n N : ℕ} {Ω : Type u}
    (X : Fin N → Ω → RealMatrix n) (L : Fin N → RealMatrix n) (θ : ℝ)
    (k : ℕ) (o : Ω) : ℝ := Matrix.trace (finiteMatrixExp (partialMatrix X L θ k o))

private theorem trace_bridge {n : ℕ} (A : RealMatrix n) :
    trExp (finiteComplexCStarMatrix A) = Matrix.trace (finiteMatrixExp A) := by
  change (cstarMatrixTrace (NormedSpace.exp (finiteComplexCStarMatrix A))).re = _
  rw [cstarMatrixTrace_normed_exp_finiteComplexCStarMatrix_re]
  rfl

private theorem tuple_indep_single {n N : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Fin N → Ω → RealMatrix n)
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (k : ℕ) (hk : k < N) (θ : ℝ) :
    IndepFun (fun o => fun i : {i : Fin N // i.val < k} => X i.val o)
      (fun o => θ • finiteComplexCStarMatrix (X ⟨k, hk⟩ o)) μ := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun i => i.val < k)
  let j : Fin N := ⟨k, hk⟩
  have hdis : Disjoint S {j} := by
    apply Finset.disjoint_singleton_right.mpr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, j, lt_self_iff_false, not_false_eq_true]
  have hi := iIndepFun.indepFun_finset S {j} hdis hind hm
  have hmT : Measurable (fun z : (i : S) → RealMatrix n =>
      fun i : {i : Fin N // i.val < k} => z ⟨i.val, by simp [S, i.property]⟩) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
  have hmY : Measurable (fun z : (i : ({j} : Finset (Fin N))) → RealMatrix n =>
      θ • finiteComplexCStarMatrix (z ⟨j, by simp⟩)) := by
    have he : Measurable (fun z : (i : ({j} : Finset (Fin N))) → RealMatrix n => z ⟨j, by simp⟩) :=
      measurable_pi_apply _
    exact (realMatrixComplexificationCLM.continuous.measurable.comp he).const_smul θ
  exact hi.comp hmT hmY

private theorem partial_integrable {n N : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin N → Ω → RealMatrix n)
    (L : Fin N → RealMatrix n) (θ K : ℝ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ o ∂μ, realMatrixOperatorNorm (X i o) ≤ K) (k : ℕ) :
    Integrable (partialTrace X L θ k) μ := by
  classical
  let B : Fin N → ℝ := fun i => |θ| * max K 0 + ‖finiteComplexCStarMatrix (L i)‖
  have hmA : Measurable (fun o => finiteComplexCStarMatrix (partialMatrix X L θ k o)) := by
    apply realMatrixComplexificationCLM.continuous.measurable.comp
    apply Finset.measurable_sum
    intro i _
    by_cases hi : i.val < k
    · simpa only [ite_eq_left hi] using! (hm i).const_smul θ
    · simpa only [ite_eq_right hi] using (measurable_const : Measurable (fun _ : Ω => L i))
  have hbound : ∀ᵐ o ∂μ, ‖finiteComplexCStarMatrix (partialMatrix X L θ k o)‖ ≤ ∑ i, B i := by
    filter_upwards [ae_all_iff.mpr hb] with o ho
    have hsum : finiteComplexCStarMatrix (partialMatrix X L θ k o) =
        ∑ i, finiteComplexCStarMatrix (if i.val < k then θ • X i o else L i) :=
      map_sum realMatrixComplexificationCLM _ _
    rw [hsum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val < k
    · rw [ite_eq_left hi]
      have hs : finiteComplexCStarMatrix (θ • X i o) = θ • finiteComplexCStarMatrix (X i o) :=
        map_smul realMatrixComplexificationCLM _ _
      rw [hs, norm_smul, Real.norm_eq_abs, norm_complexification_eq_real_operatorNorm]
      exact (mul_le_mul_of_nonneg_left ((ho i).trans (le_max_left K 0)) (abs_nonneg θ)).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    · rw [ite_eq_right hi]
      exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg θ) (le_max_right K 0))
  have hi := integrable_trExp_add_of_bound μ 0 hmA.aestronglyMeasurable hbound
  have heq : (fun o => trExp (0 + finiteComplexCStarMatrix (partialMatrix X L θ k o))) =
      partialTrace X L θ k := by
    funext o
    rw [zero_add, trace_bridge]
    rfl
  rwa [heq] at hi

private theorem partial_next {n N : ℕ} {Ω : Type u}
    (X : Fin N → Ω → RealMatrix n) (L : Fin N → RealMatrix n) (θ : ℝ)
    (k : ℕ) (hk : k < N) (o : Ω) :
    partialMatrix X L θ (k+1) o = partialMatrix X L θ k o - L ⟨k, hk⟩ + θ • X ⟨k, hk⟩ o := by
  classical
  let j : Fin N := ⟨k, hk⟩
  have hterm (i : Fin N) : (if i.val < k+1 then θ • X i o else L i) =
      (if i.val < k then θ • X i o else L i) + (if i = j then θ • X i o - L i else 0) := by
    by_cases hij : i = j
    · subst i
      simp only [j, Nat.lt_succ_self, ite_eq_left, lt_self_iff_false, ite_false]
      abel
    · have hneq : i.val ≠ k := by
        intro he
        exact hij (Fin.ext he)
      have hi : i.val < k+1 ↔ i.val < k := by omega
      simp only [hi, ite_eq_right hij, add_zero]
  calc
    partialMatrix X L θ (k+1) o = ∑ i, ((if i.val < k then θ • X i o else L i) +
        (if i = j then θ • X i o - L i else 0)) :=
      Finset.sum_congr rfl (fun i _ => hterm i)
    _ = partialMatrix X L θ k o + (θ • X j o - L j) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, partialMatrix]
    _ = _ := by change _ = partialMatrix X L θ k o - L j + θ • X j o; abel

private theorem partial_symmetric {n N : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Fin N → Ω → RealMatrix n) (L : Fin N → RealMatrix n) (θ : ℝ)
    (hsym : ∀ i, ∀ᵐ o ∂μ, RawSymmetric (X i o)) (hLsym : ∀ i, RawSymmetric (L i)) (k : ℕ) :
    ∀ᵐ o ∂μ, RawSymmetric (partialMatrix X L θ k o) := by
  filter_upwards [ae_all_iff.mpr hsym] with o ho
  intro r s
  dsimp only [partialMatrix]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k
  · simp only [ite_eq_left hi, Matrix.smul_apply, smul_eq_mul]
    rw [ho i r s]
  · simp only [ite_eq_right hi]
    exact hLsym i r s

private theorem log_mean_complex {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → RealMatrix n) (θ : ℝ) (L : RealMatrix n)
    (hi : Integrable (fun o => finiteMatrixExp (θ • X o)) μ)
    (hs : RawSymmetric (∫ o, finiteMatrixExp (θ • X o) ∂μ))
    (hL : RawSpectralImage (∫ o, finiteMatrixExp (θ • X o) ∂μ) Real.log L) :
    CFC.log (∫ o, NormedSpace.exp (θ • finiteComplexCStarMatrix (X o)) ∂μ) =
      finiteComplexCStarMatrix L := by
  have hMean : (∫ o, NormedSpace.exp (θ • finiteComplexCStarMatrix (X o)) ∂μ) =
      finiteComplexCStarMatrix (∫ o, finiteMatrixExp (θ • X o) ∂μ) := by
    simp_rw [complex_exp_smul θ]
    exact integral_complexification hi
  rw [hMean]
  change cfc (p := IsSelfAdjoint) Real.log _ = _
  rw [← LogOrder.complex_cfc _ Real.log hs, ← LogOrder.image_eq_cfc hL]

private theorem one_step_conditional {n N : ℕ} (hn : 0 < n)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → RealMatrix n) (L : Fin N → RealMatrix n) (θ K : ℝ)
    (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ o ∂μ, RawSymmetric (X i o))
    (hb : ∀ i, ∀ᵐ o ∂μ, realMatrixOperatorNorm (X i o) ≤ K)
    (hind : iIndepFun X μ) (hθ : 0 ≤ θ)
    (hLog : ∀ i, RawSpectralImage (∫ o, finiteMatrixExp (θ • X i o) ∂μ) Real.log (L i))
    (k : ℕ) (hk : k < N) :
    ∀ᵐ o ∂μ, condExp (earlierSigma X k) μ (partialTrace X L θ (k+1)) o ≤
      partialTrace X L θ k o := by
  classical
  let j : Fin N := ⟨k, hk⟩
  let T : Ω → ({i : Fin N // i.val < k} → RealMatrix n) :=
    fun o i => X i.val o
  let Y : Ω → CStarMatrix (Fin n) (Fin n) ℂ := fun o => θ • finiteComplexCStarMatrix (X j o)
  let H : ({i : Fin N // i.val < k} → RealMatrix n) → CStarMatrix (Fin n) (Fin n) ℂ :=
    fun z => finiteComplexCStarMatrix ((∑ i : Fin N,
      if h : i.val < k then θ • z ⟨i, h⟩ else L i) - L j)
  have hT : Measurable T := measurable_pi_iff.mpr (fun i => hm i.val)
  have hY : Measurable Y :=
    (realMatrixComplexificationCLM.continuous.measurable.comp (hm j)).const_smul θ
  have hHt (o : Ω) : H (T o) = finiteComplexCStarMatrix (partialMatrix X L θ k o - L j) := by
    have he : (∑ i : Fin N, if h : i.val < k then θ • T o ⟨i, h⟩ else L i) =
        partialMatrix X L θ k o := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> rfl
    exact congrArg (fun A : RealMatrix n => finiteComplexCStarMatrix (A - L j)) he
  have hHcont : Continuous H := by
    apply realMatrixComplexificationCLM.continuous.comp
    apply Continuous.sub (f := fun z : {i : Fin N // i.val < k} → RealMatrix n =>
      ∑ i : Fin N, if h : i.val < k then θ • z ⟨i, h⟩ else L i) ?_ continuous_const
    apply continuous_finsetSum _ (fun i _ => ?_)
    split_ifs with hi
    · exact (continuous_apply (⟨i, hi⟩ : {i : Fin N // i.val < k})).const_smul θ
    · exact continuous_const
  have hF : Continuous (fun p : ({i : Fin N // i.val < k} → RealMatrix n) ×
      CStarMatrix (Fin n) (Fin n) ℂ => trExp (H p.1 + p.2)) :=
    continuous_trExp.comp ((hHcont.comp continuous_fst).add continuous_snd)
  have hLsym (i : Fin N) : RawSymmetric (L i) := by
    obtain ⟨lam, U, _, he⟩ := hLog i
    rw [he]
    exact rawSpectralSum_symmetric Real.log lam U
  have hH : ∀ᵐ o ∂μ, IsSelfAdjoint (H (T o)) := by
    filter_upwards [partial_symmetric μ X L θ hsym hLsym k] with o ho
    rw [hHt]
    have hsub : finiteComplexCStarMatrix (partialMatrix X L θ k o - L j) =
        finiteComplexCStarMatrix (partialMatrix X L θ k o) - finiteComplexCStarMatrix (L j) :=
      map_sub realMatrixComplexificationCLM _ _
    rw [hsub]
    exact (finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric _ ho).sub
      (finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric _ (hLsym j))
  have hYs : ∀ᵐ o ∂μ, IsSelfAdjoint (Y o) :=
    (hsym j).mono (fun _ h => cstarMatrix_real_smul_isSelfAdjoint
      (finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric _ h) θ)
  have hYb : ∀ᵐ o ∂μ, ‖Y o‖ ≤ θ * max K 0 := by
    filter_upwards [hb j] with o ho
    change ‖θ • finiteComplexCStarMatrix (X j o)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ, norm_complexification_eq_real_operatorNorm]
    exact mul_le_mul_of_nonneg_left (ho.trans (le_max_left K 0)) hθ
  have hNext (o : Ω) : trExp (H (T o) + Y o) = partialTrace X L θ (k+1) o := by
    have hadd : finiteComplexCStarMatrix (partialMatrix X L θ k o - L j + θ • X j o) =
        finiteComplexCStarMatrix (partialMatrix X L θ k o - L j) + θ • finiteComplexCStarMatrix (X j o) := by
      change realMatrixComplexificationCLM (_ + _) = _
      rw [map_add, map_smul]
      rfl
    change trExp (H (T o) + θ • finiteComplexCStarMatrix (X j o)) = _
    rw [hHt, ← hadd, ← partial_next X L θ k hk o, trace_bridge]
    rfl
  have hNextFun : (fun o => trExp (H (T o) + Y o)) = partialTrace X L θ (k+1) := funext hNext
  have hiNative : Integrable (fun o => trExp (H (T o) + Y o)) μ := by
    rw [hNextFun]
    exact partial_integrable μ X L θ K hm hb (k+1)
  have hNative := NumStability.HDP.Matrix.ConditionalLieb.conditional_lieb_step μ hT hY
    (tuple_indep_single μ X hm hind k hk θ) H hH hYs
    (mul_nonneg hθ (le_max_right K 0)) hYb hF.stronglyMeasurable hiNative
  rw [hNextFun] at hNative
  have hmgf := LogMGF.real_log_mgf hn μ X K hm hsym hb hind θ hθ
  have hLogC : CFC.log (∫ o, NormedSpace.exp (Y o) ∂μ) = finiteComplexCStarMatrix (L j) :=
    log_mean_complex μ (X j) θ (L j) (hmgf.1 j) (hmgf.2.1 j).1.1 (hLog j)
  filter_upwards [hNative] with o ho
  change condExp (earlierSigma X k) μ (partialTrace X L θ (k+1)) o ≤ _ at ho
  apply ho.trans_eq
  rw [hLogC, hHt]
  have hsub : finiteComplexCStarMatrix (partialMatrix X L θ k o - L j) =
      finiteComplexCStarMatrix (partialMatrix X L θ k o) - finiteComplexCStarMatrix (L j) :=
    map_sub realMatrixComplexificationCLM _ _
  rw [hsub, sub_add_cancel, trace_bridge]
  rfl

private theorem one_step_integrated {n N : ℕ} (hn : 0 < n)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → RealMatrix n) (L : Fin N → RealMatrix n) (θ K : ℝ)
    (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ o ∂μ, RawSymmetric (X i o))
    (hb : ∀ i, ∀ᵐ o ∂μ, realMatrixOperatorNorm (X i o) ≤ K)
    (hind : iIndepFun X μ) (hθ : 0 ≤ θ)
    (hLog : ∀ i, RawSpectralImage (∫ o, finiteMatrixExp (θ • X i o) ∂μ) Real.log (L i))
    (k : ℕ) (hk : k < N) :
    (∀ᵐ o ∂μ, condExp (earlierSigma X k) μ (partialTrace X L θ (k+1)) o ≤
      partialTrace X L θ k o) ∧
    (∫ o, partialTrace X L θ (k+1) o ∂μ) ≤ (∫ o, partialTrace X L θ k o ∂μ) := by
  have hAE := one_step_conditional hn μ X L θ K hm hsym hb hind hθ hLog k hk
  refine ⟨hAE, ?_⟩
  have hTuple : Measurable (fun o => fun i : {i : Fin N // i.val < k} => X i.val o) :=
    measurable_pi_iff.mpr (fun i => hm i.val)
  have hle : earlierSigma X k ≤ ‹MeasurableSpace Ω› := hTuple.comap_le
  have hi := integral_mono_ae integrable_condExp (partial_integrable μ X L θ K hm hb k) hAE
  rwa [integral_condExp hle] at hi

/-- Complete conditional trace-MGF iteration for arbitrary independent bounded
real matrix laws. All moments and positivity are derived; every valid choice of
spectral logarithms satisfies the same actual conditional comparisons. -/
theorem real_conditional_mgf_iteration {n N : ℕ} (hn : 0 < n)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → RealMatrix n) (K : ℝ)
    (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ o ∂μ, RawSymmetric (X i o))
    (hb : ∀ i, ∀ᵐ o ∂μ, realMatrixOperatorNorm (X i o) ≤ K)
    (hind : iIndepFun X μ) (θ : ℝ) (hθ : 0 ≤ θ) :
    let M : Fin N → RealMatrix n := fun i => ∫ o, finiteMatrixExp (θ • X i o) ∂μ
    (∀ i, Integrable (fun o => finiteMatrixExp (θ • X i o)) μ) ∧
    (∀ i, RawPSD (M i) ∧ IsUnit (M i)) ∧
    Integrable (fun o => Real.exp (θ * largestEigenvalue (∑ i, X i o))) μ ∧
    (∃ L : Fin N → RealMatrix n, ∀ i, RawSpectralImage (M i) Real.log (L i)) ∧
    (∀ L : Fin N → RealMatrix n, (∀ i, RawSpectralImage (M i) Real.log (L i)) →
      (∀ k : ℕ, k ≤ N → Integrable (partialTrace X L θ k) μ) ∧
      (∀ k : ℕ, k < N →
        (∀ᵐ o ∂μ, condExp (earlierSigma X k) μ (partialTrace X L θ (k+1)) o ≤
          partialTrace X L θ k o) ∧
        (∫ o, partialTrace X L θ (k+1) o ∂μ) ≤ (∫ o, partialTrace X L θ k o ∂μ)) ∧
      (∫ o, Matrix.trace (finiteMatrixExp (θ • ∑ i, X i o)) ∂μ) ≤
        Matrix.trace (finiteMatrixExp (∑ i, L i)) ∧
      (∫ o, Real.exp (θ * largestEigenvalue (∑ i, X i o)) ∂μ) ≤
        Matrix.trace (finiteMatrixExp (∑ i, L i))) := by
  have hmgf := LogMGF.real_log_mgf hn μ X K hm hsym hb hind θ hθ
  refine ⟨hmgf.1, hmgf.2.1, hmgf.2.2.1, hmgf.2.2.2.1, ?_⟩
  intro L hLog
  refine ⟨?_, ?_, ?_, hmgf.2.2.2.2 L hLog⟩
  · intro k _
    exact partial_integrable μ X L θ K hm hb k
  · intro k hk
    exact one_step_integrated hn μ X L θ K hm hsym hb hind hθ hLog k hk
  · have hchain : ∀ k : ℕ, k ≤ N →
        (∫ o, partialTrace X L θ k o ∂μ) ≤ (∫ o, partialTrace X L θ 0 o ∂μ) := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hk
        exact ((one_step_integrated hn μ X L θ K hm hsym hb hind hθ hLog k
          (Nat.lt_of_succ_le hk)).2).trans (ih (Nat.le_of_succ_le hk))
    have hN (o : Ω) : partialMatrix X L θ N o = θ • ∑ i, X i o := by
      calc
        partialMatrix X L θ N o = ∑ i, θ • X i o :=
          Finset.sum_congr rfl (fun i _ => ite_eq_left i.isLt)
        _ = _ := by rw [Finset.smul_sum]
    have h0 : partialTrace X L θ 0 = (fun _ : Ω => Matrix.trace (finiteMatrixExp (∑ i, L i))) := by
      funext o
      unfold partialTrace partialMatrix
      simp only [Nat.not_lt_zero, ite_false]
    change (∫ o, Matrix.trace (finiteMatrixExp (θ • ∑ i, X i o)) ∂μ) ≤ Matrix.trace (finiteMatrixExp (∑ i, L i))
    calc
      _ = ∫ o, partialTrace X L θ N o ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with o
        unfold partialTrace
        rw [hN]
      _ ≤ ∫ o, partialTrace X L θ 0 o ∂μ := hchain N le_rfl
      _ = _ := by rw [h0]; simp

end NumStability.HDP.Matrix.RealSpectral.ConditionalIteration
