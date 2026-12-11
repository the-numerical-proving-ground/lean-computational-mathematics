import ComputationalMathematics.Analysis.MatrixBernstein.LawTransport
import ComputationalMathematics.HDP.Scalar.IndependentSums.Bernstein.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bernstein log-MGF and independent trace-MGF bounds

For a bounded, centered self-adjoint matrix with an arbitrary probability law,
`CGF.log_integral_exp_le_bernstein_variance` bounds its log-MGF by the actual
second moment, with coefficient `theta^2 / (2 * (1 - theta*K/3))`.
Exponential positivity, order bands and all necessary integrability are derived.

`SumMGF.trace_mgf_finset_le` iterates the arbitrary-law Lieb Jensen inequality
through a finite mutually independent family, using its actual product-marginal
law and Fubini. The laws may differ. The resulting Bernstein MGF bound uses the
norm of the sum of the actual second moments, with no finite-support assumption.
The namespaces extend `NumStability.MatrixBernsteinGeneralLaw`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ComplexOrder MatrixOrder
namespace NumStability.MatrixBernsteinGeneralLaw.CGF
open NumStability.MatrixBernsteinGeneralLaw
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normed `ℚ`-algebra on complex `CStarMatrix` matrices, by restricting scalars from `ℂ`. -/
local instance cstarRatNormedAlgebra : NormedAlgebra ℚ (CStarMatrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (CStarMatrix ι ι ℂ)

/-- The exact rational Bernstein coefficient, with no division by K. -/
def bernsteinG (theta K : ℝ) : ℝ := (theta^2/2)/(1-theta*K/3)

lemma bernsteinG_eq (theta K : ℝ) :
    bernsteinG theta K = theta^2/(2*(1-theta*K/3)) := by
  unfold bernsteinG
  rw [div_div]

lemma bernsteinG_nonneg {theta K : ℝ} (hwin : theta*K < 3) :
    0 ≤ bernsteinG theta K := by
  unfold bernsteinG
  exact div_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (by linarith)

lemma scalar_exp_le_bernstein_polynomial {theta K x : ℝ}
    (htheta : 0 ≤ theta) (_hK : 0 ≤ K) (hwin : theta*K < 3) (hx : |x| ≤ K) :
    Real.exp (theta*x) ≤ 1 + theta*x + bernsteinG theta K*x^2 := by
  have habs : |theta*x| ≤ theta*K := by
    rw [abs_mul, abs_of_nonneg htheta]
    exact mul_le_mul_of_nonneg_left hx htheta
  have hsmall : |theta*x| < 3 := habs.trans_lt hwin
  have hden : 0 < 1-theta*K/3 := by linarith
  have hdenle : 1-theta*K/3 ≤ 1-|theta*x|/3 := by linarith
  have hrem := NumStability.HDP.Scalar.IndependentSums.Bernstein.exp_le_one_add_add_geometric hsmall
  have hfrac : ((theta*x)^2/2)/(1-|theta*x|/3) ≤
      ((theta*x)^2/2)/(1-theta*K/3) :=
    div_le_div_of_nonneg_left (by positivity) hden hdenle
  have heq : ((theta*x)^2/2)/(1-theta*K/3) = bernsteinG theta K*x^2 := by
    unfold bernsteinG
    ring
  linarith [hfrac.trans_eq heq]

private lemma cfc_real_constant {A : CStarMatrix ι ι ℂ} (hA : IsSelfAdjoint A) (c : ℝ) :
    cfc (p := IsSelfAdjoint) (fun _ : ℝ => c) A =
      (c : ℂ) • (1 : CStarMatrix ι ι ℂ) := by
  rw [cfc_const (R := ℝ) (A := CStarMatrix ι ι ℂ) (p := IsSelfAdjoint)
    (r := c) (a := A) (ha := hA)]
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  by_cases hij : i=j
  · subst j
    simp
  · simp [hij]

/-- A deterministic norm bound implies a uniformly positive band for exp(theta A). -/
lemma exp_smul_mem_positiveBand {A : CStarMatrix ι ι ℂ} (hA : IsSelfAdjoint A)
    {theta K : ℝ} (htheta : 0 ≤ theta) (_hK : 0 ≤ K) (hnorm : ‖A‖ ≤ K) :
    NormedSpace.exp (theta • A : CStarMatrix ι ι ℂ) ∈
      positiveBand (Real.exp (-theta*K)) (Real.exp (theta*K)) := by
  by_cases hi : Nonempty ι
  swap
  · constructor <;> apply le_of_eq <;> ext i j <;> exact (hi ⟨i⟩).elim
  let : Nonempty ι := hi
  have hspec : ∀ x ∈ spectrum ℝ A, |x| ≤ K := by
    intro x hx
    simpa only [Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hx).trans hnorm
  have hlo : ∀ x ∈ spectrum ℝ A, Real.exp (-theta*K) ≤ Real.exp (theta*x) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have hxlow := (abs_le.mp (hspec x hx)).1
    calc
      -theta*K = theta*(-K) := by ring
      _ ≤ theta*x := mul_le_mul_of_nonneg_left hxlow htheta
  have hhi : ∀ x ∈ spectrum ℝ A, Real.exp (theta*x) ≤ Real.exp (theta*K) := by
    intro x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hspec x hx)).2 htheta)
  have hleft := cfc_mono (R := ℝ) (A := CStarMatrix ι ι ℂ) (p := IsSelfAdjoint)
    (a := A) (f := fun _ : ℝ => Real.exp (-theta*K))
    (g := fun x : ℝ => Real.exp (theta*x)) hlo
    (hf := by fun_prop) (hg := by fun_prop)
  have hright := cfc_mono (R := ℝ) (A := CStarMatrix ι ι ℂ) (p := IsSelfAdjoint)
    (a := A) (f := fun x : ℝ => Real.exp (theta*x))
    (g := fun _ : ℝ => Real.exp (theta*K)) hhi
    (hf := by fun_prop) (hg := by fun_prop)
  rw [cfc_real_constant hA, cstarMatrix_cfc_real_exp_mul_eq_normedSpace_exp_real_smul hA theta] at hleft
  rw [cfc_real_constant hA, cstarMatrix_cfc_real_exp_mul_eq_normedSpace_exp_real_smul hA theta] at hright
  exact ⟨hleft, hright⟩

lemma exp_smul_le_polynomial {A : CStarMatrix ι ι ℂ} (hA : IsSelfAdjoint A)
    {theta K : ℝ} (htheta : 0 ≤ theta) (hK : 0 ≤ K)
    (hwin : theta*K < 3) (hnorm : ‖A‖ ≤ K) :
    NormedSpace.exp (theta • A : CStarMatrix ι ι ℂ) ≤
      (1 : CStarMatrix ι ι ℂ) + theta • A + bernsteinG theta K • (A*A) := by
  by_cases hi : Nonempty ι
  swap
  · apply le_of_eq
    ext i j
    exact (hi ⟨i⟩).elim
  let : Nonempty ι := hi
  rw [← cstarMatrix_cfc_real_exp_mul_eq_normedSpace_exp_real_smul hA theta]
  apply cstarMatrix_cfc_real_exp_mul_le_quadratic_of_spectrum hA
  intro x hx
  apply scalar_exp_le_bernstein_polynomial htheta hK hwin
  simpa only [Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hx).trans hnorm

/-- Matrix-order AE Bochner integration with the real-order module diamond
fixed explicitly, following the checked existing set-integral adapter. -/
lemma cstar_integral_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → CStarMatrix ι ι ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : f ≤ᵐ[μ] g) : (∫ ω, f ω ∂μ) ≤ ∫ ω, g ω ∂μ := by
  let hnorm : NormedAddCommGroup (CStarMatrix ι ι ℂ) := inferInstance
  let hnormspace : NormedSpace ℝ (CStarMatrix ι ι ℂ) := inferInstance
  let hpo : PartialOrder (CStarMatrix ι ι ℂ) := inferInstance
  let hclosed : ClosedIciTopology (CStarMatrix ι ι ℂ) := inferInstance
  let horderedAdd : @IsOrderedAddMonoid (CStarMatrix ι ι ℂ)
      (@AddCommGroup.toAddCommMonoid (CStarMatrix ι ι ℂ)
        (@NormedAddCommGroup.toAddCommGroup (CStarMatrix ι ι ℂ) hnorm))
      hpo.toPreorder := ⟨fun a b hab c => add_le_add_left hab c,
        fun a b hab c => add_le_add_right hab c⟩
  let horderedModule : IsOrderedModule ℝ (CStarMatrix ι ι ℂ) :=
    { smul_le_smul_of_nonneg_left := by
        intro a ha B C hBC
        change (a : ℂ) • B ≤ (a : ℂ) • C
        exact smul_le_smul_of_nonneg_left hBC (by exact_mod_cast ha)
      smul_le_smul_of_nonneg_right := by
        intro B hB a b hab
        change (a : ℂ) • B ≤ (b : ℂ) • B
        exact smul_le_smul_of_nonneg_right (by exact_mod_cast hab) hB }
  let := horderedAdd
  let := horderedModule
  exact MeasureTheory.integral_mono_ae hf hg hfg

lemma integrable_square_of_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → CStarMatrix ι ι ℂ}
    (hm : AEStronglyMeasurable X μ) {K : ℝ} (_hK : 0 ≤ K)
    (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ K) : Integrable (fun ω => X ω*X ω) μ := by
  apply (integrable_const (K^2)).mono' (hm.mul hm)
  filter_upwards [hb] with ω hω
  calc
    ‖X ω*X ω‖ ≤ ‖X ω‖*‖X ω‖ := norm_mul_le _ _
    _ ≤ K*K := mul_self_le_mul_self (norm_nonneg _) hω
    _ = K^2 := by ring

/-- Exp and exp-band integrability follow from bounded-law data. -/
lemma bounded_exp_data {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → CStarMatrix ι ι ℂ}
    (hm : AEStronglyMeasurable X μ) (hsa : ∀ᵐ ω ∂μ, IsSelfAdjoint (X ω))
    {theta K : ℝ} (htheta : 0 ≤ theta) (hK : 0 ≤ K)
    (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ K) :
    Integrable (fun ω => NormedSpace.exp (theta • X ω : CStarMatrix ι ι ℂ)) μ ∧
    (∀ᵐ ω ∂μ, NormedSpace.exp (theta • X ω : CStarMatrix ι ι ℂ) ∈
      positiveBand (Real.exp (-theta*K)) (Real.exp (theta*K))) := by
  have hmexp : AEStronglyMeasurable
      (fun ω => NormedSpace.exp (theta • X ω : CStarMatrix ι ι ℂ)) μ :=
    NormedSpace.exp_continuous.comp_aestronglyMeasurable (hm.const_smul theta)
  have hband : ∀ᵐ ω ∂μ, NormedSpace.exp (theta • X ω : CStarMatrix ι ι ℂ) ∈
      positiveBand (Real.exp (-theta*K)) (Real.exp (theta*K)) := by
    filter_upwards [hsa, hb] with ω hω hbω
    exact exp_smul_mem_positiveBand hω htheta hK hbω
  exact ⟨integrable_of_positiveBand μ (Real.exp_pos _) hmexp hband, hband⟩

/-- Genuine arbitrary-law one-sample Bernstein log-MGF variance bound.
All integrabilities and strict positivity are derived; K=0 and theta=0 remain
inside the domain, and no division by K or finite-outcome assumption occurs. -/
theorem log_integral_exp_le_bernstein_variance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → CStarMatrix ι ι ℂ} (hm : AEStronglyMeasurable X μ)
    (hsa : ∀ᵐ ω ∂μ, IsSelfAdjoint (X ω))
    (hmean : (∫ ω, X ω ∂μ) = 0)
    {theta K : ℝ} (htheta : 0 ≤ theta) (hwin : theta*K < 3)
    (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ K) :
    CFC.log (∫ ω, NormedSpace.exp (theta • X ω : CStarMatrix ι ι ℂ) ∂μ) ≤
      bernsteinG theta K • (∫ ω, X ω*X ω ∂μ) := by
  have hK : 0 ≤ K := by
    obtain ⟨ω, hω⟩ := hb.exists
    exact (norm_nonneg _).trans hω
  have hXi : Integrable X μ := (integrable_const K).mono' hm hb
  have hVi := integrable_square_of_bound μ hm hK hb
  obtain ⟨hEi, hband⟩ := bounded_exp_data μ hm hsa htheta hK hb
  let V : CStarMatrix ι ι ℂ := ∫ ω, X ω*X ω ∂μ
  let E : CStarMatrix ι ι ℂ := ∫ ω, NormedSpace.exp (theta • X ω : CStarMatrix ι ι ℂ) ∂μ
  have hV : 0 ≤ V := by
    have hi := cstar_integral_mono_ae (integrable_const (0 : CStarMatrix ι ι ℂ)) hVi
      (by filter_upwards [hsa] with ω hω; exact cstarMatrix_selfAdjoint_mul_self_nonneg hω)
    simpa only [integral_zero] using hi
  have hElo : (Real.exp (-theta*K) : ℂ) • (1 : CStarMatrix ι ι ℂ) ≤ E := by
    have hi := cstar_integral_mono_ae
      (integrable_const ((Real.exp (-theta*K) : ℂ) • (1 : CStarMatrix ι ι ℂ))) hEi
      (by filter_upwards [hband] with ω hω; exact hω.1)
    simpa using hi
  have hEpos : IsStrictlyPositive E := by
    have hbase := cstarMatrix_pos_real_smul_one_isStrictlyPositive (ι := ι) (Real.exp_pos (-theta*K))
    have hpos := hbase.add_nonneg (sub_nonneg.mpr hElo)
    convert hpos using 1; abel
  have hpoly_i : Integrable
      (fun ω => (1 : CStarMatrix ι ι ℂ) + theta • X ω + bernsteinG theta K • (X ω*X ω)) μ :=
    ((integrable_const (1 : CStarMatrix ι ι ℂ)).add (hXi.smul theta)).add (hVi.smul (bernsteinG theta K))
  have hpoly : E ≤ (1 : CStarMatrix ι ι ℂ) + bernsteinG theta K • V := by
    have hi := cstar_integral_mono_ae hEi hpoly_i (by
      filter_upwards [hsa, hb] with ω hω hbω
      exact exp_smul_le_polynomial hω htheta hK hwin hbω)
    have hlin : (∫ ω, (1 : CStarMatrix ι ι ℂ) + theta • X ω +
        bernsteinG theta K • (X ω*X ω) ∂μ) =
        (1 : CStarMatrix ι ι ℂ) + bernsteinG theta K • V := by
      rw [integral_add
        (f := fun ω => (1 : CStarMatrix ι ι ℂ) + theta • X ω)
        (g := fun ω => bernsteinG theta K • (X ω*X ω))
        ((integrable_const (1 : CStarMatrix ι ι ℂ)).add (hXi.smul theta))
        (hVi.smul (bernsteinG theta K))]
      rw [integral_add (f := fun _ : Ω => (1 : CStarMatrix ι ι ℂ))
        (g := fun ω => theta • X ω)
        (integrable_const (1 : CStarMatrix ι ι ℂ)) (hXi.smul theta)]
      rw [integral_smul theta X,
        integral_smul (bernsteinG theta K) (fun ω => X ω*X ω), hmean]
      simp [V]
    exact hi.trans_eq hlin
  have hB : 0 ≤ bernsteinG theta K • V := by
    change 0 ≤ (bernsteinG theta K : ℂ) • V
    exact smul_nonneg (by exact_mod_cast bernsteinG_nonneg hwin) hV
  have hlog := cstarMatrix_log_le_log E
    ((1 : CStarMatrix ι ι ℂ) + bernsteinG theta K • V) hpoly hEpos
  exact hlog.trans (cstarMatrix_log_one_add_le_self_of_nonneg hB)

end NumStability.MatrixBernsteinGeneralLaw.CGF

end

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder MatrixOrder
namespace NumStability.MatrixBernsteinGeneralLaw.SumMGF
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.CGF
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normed `ℚ`-algebra on complex `CStarMatrix` matrices, by restricting scalars from `ℂ`. -/
local instance cstarRatNormedAlgebra : NormedAlgebra ℚ (CStarMatrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (CStarMatrix ι ι ℂ)
/-- The Borel σ-algebra on complex square `CStarMatrix` matrices. -/
local instance cstarMeasurableSpace : MeasurableSpace (CStarMatrix ι ι ℂ) := borel _
local instance cstarBorelSpace : BorelSpace (CStarMatrix ι ι ℂ) := ⟨rfl⟩
local instance cstarFiniteDimComplex : FiniteDimensional ℂ (CStarMatrix ι ι ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix ι ι ℂ ≃L[ℂ] CStarMatrix ι ι ℂ).toLinearEquiv.finiteDimensional
local instance cstarFiniteDimReal : FiniteDimensional ℝ (CStarMatrix ι ι ℂ) :=
  FiniteDimensional.trans ℝ ℂ (CStarMatrix ι ι ℂ)

/-- Real trace of the actual matrix exponential. -/
def trExp (A : CStarMatrix ι ι ℂ) : ℝ := (cstarMatrixTrace (NormedSpace.exp A)).re

lemma continuous_trExp : Continuous (trExp : CStarMatrix ι ι ℂ → ℝ) :=
  continuous_liebTrace_realTrace.comp NormedSpace.exp_continuous

/-- Bounded arbitrary-law trace-exponentials are integrable, by compactness
and genuine continuity; no MGF domination is a premise. -/
lemma integrable_trExp_add_of_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (H : CStarMatrix ι ι ℂ) {Z : Ω → CStarMatrix ι ι ℂ}
    (hm : AEStronglyMeasurable Z μ) {L : ℝ} (hb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ L) :
    Integrable (fun ω => trExp (H+Z ω)) μ := by
  have hc : Continuous (fun A : CStarMatrix ι ι ℂ => trExp (H+A)) :=
    continuous_trExp.comp (continuous_const.add continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : CStarMatrix ι ι ℂ) L).exists_bound_of_continuousOn hc.continuousOn
  apply (integrable_const C).mono' (hc.comp_aestronglyMeasurable hm)
  filter_upwards [hb] with ω hω
  exact hC (Z ω) (by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hω)

/-- Actual product-marginal law and Fubini for an independent pair. The
functional need not factor; its joint integrability is explicit mathematics. -/
lemma integral_independent_pair_eq_iterated
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Ω → CStarMatrix ι ι ℂ} (hmA : Measurable A) (hmB : Measurable B)
    (hind : IndepFun A B μ) {F : CStarMatrix ι ι ℂ × CStarMatrix ι ι ℂ → ℝ}
    (hF : Continuous F)
    (hInt : Integrable (fun p : Ω×Ω => F (A p.1,B p.2)) (μ.prod μ)) :
    (∫ ω, F (A ω,B ω) ∂μ) = ∫ a, ∫ b, F (A a,B b) ∂μ ∂μ := by
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hmA.aemeasurable hmB.aemeasurable).1 hind
  have hprod := Measure.map_prod_map μ μ hmA hmB
  have hFA : AEStronglyMeasurable F (μ.map (fun ω => (A ω,B ω))) :=
    hF.aestronglyMeasurable
  have hFP : AEStronglyMeasurable F ((μ.prod μ).map (Prod.map A B)) :=
    hF.aestronglyMeasurable
  calc
    (∫ ω, F (A ω,B ω) ∂μ) = ∫ p, F p ∂μ.map (fun ω => (A ω,B ω)) :=
      (integral_map (hmA.prodMk hmB).aemeasurable hFA).symm
    _ = ∫ p, F p ∂(μ.map A).prod (μ.map B) := by rw [hjoint]
    _ = ∫ p, F p ∂(μ.prod μ).map (Prod.map A B) := by rw [hprod]
    _ = ∫ p : Ω×Ω, F (A p.1,B p.2) ∂μ.prod μ :=
      integral_map (hmA.prodMap hmB).aemeasurable hFP
    _ = ∫ a, ∫ b, F (A a,B b) ∂μ ∂μ := integral_prod _ hInt

/-- One genuine independent last-summand elimination, using arbitrary laws. -/
theorem independent_lieb_step
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H)
    {A B : Ω → CStarMatrix ι ι ℂ} (hmA : Measurable A) (hmB : Measurable B)
    (hsaA : ∀ᵐ ω ∂μ, IsSelfAdjoint (A ω)) (hsaB : ∀ᵐ ω ∂μ, IsSelfAdjoint (B ω))
    {LA LB : ℝ} (_hLA : 0 ≤ LA) (hLB : 0 ≤ LB)
    (hbA : ∀ᵐ ω ∂μ, ‖A ω‖ ≤ LA) (hbB : ∀ᵐ ω ∂μ, ‖B ω‖ ≤ LB)
    (hind : IndepFun A B μ) :
    (∫ ω, trExp (H+(A ω+B ω)) ∂μ) ≤
      ∫ ω, trExp (H+(A ω+CFC.log (∫ η, NormedSpace.exp (B η) ∂μ))) ∂μ := by
  let LogB := CFC.log (∫ η, NormedSpace.exp (B η) ∂μ)
  have hbAp : ∀ᵐ p : Ω×Ω ∂μ.prod μ, ‖A p.1‖ ≤ LA :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hbA
  have hbBp : ∀ᵐ p : Ω×Ω ∂μ.prod μ, ‖B p.2‖ ≤ LB :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hbB
  have hsumBound : ∀ᵐ p : Ω×Ω ∂μ.prod μ, ‖A p.1+B p.2‖ ≤ LA+LB := by
    filter_upwards [hbAp,hbBp] with p hpA hpB
    exact (norm_add_le _ _).trans (add_le_add hpA hpB)
  have hsumMeas : Measurable (fun p : Ω×Ω => A p.1+B p.2) :=
    (hmA.comp measurable_fst).add (hmB.comp measurable_snd)
  have hJointInt := integrable_trExp_add_of_bound (μ.prod μ) H hsumMeas.aestronglyMeasurable hsumBound
  have hF : Continuous (fun p : CStarMatrix ι ι ℂ × CStarMatrix ι ι ℂ => trExp (H+(p.1+p.2))) :=
    continuous_trExp.comp (continuous_const.add (continuous_fst.add continuous_snd))
  have hSplit := integral_independent_pair_eq_iterated μ hmA hmB hind hF hJointInt
  have hRInt : Integrable (fun ω => trExp (H+(A ω+LogB))) μ := by
    simpa only [add_assoc,add_left_comm,add_comm] using
      integrable_trExp_add_of_bound μ (H+LogB) hmA.aestronglyMeasurable hbA
  have hBm : AEStronglyMeasurable (fun ω => NormedSpace.exp (B ω)) μ :=
    NormedSpace.exp_continuous.comp_aestronglyMeasurable hmB.aestronglyMeasurable
  obtain ⟨_, hBband⟩ := bounded_exp_data μ hmB.aestronglyMeasurable hsaB
    (theta := 1) (K := LB) (by norm_num) hLB hbB
  have hPoint : (fun a => ∫ b, trExp (H+(A a+B b)) ∂μ) ≤ᵐ[μ]
      (fun a => trExp (H+(A a+LogB))) := by
    filter_upwards [hsaA] with a ha
    have hj := integral_trace_exp_add_le_of_exp_positiveBand μ
      (Real.exp_pos (-LB)) (hH.add ha) hsaB hBm (by simpa using hBband)
    simpa only [trExp, LogB, add_assoc] using hj
  rw [hSplit]
  exact integral_mono_ae hJointInt.integral_prod_left hRInt hPoint

/-- Finite-N independent, potentially different laws: actual trace-MGF
iteration with an arbitrary deterministic self-adjoint offset H. -/
@[nolint unusedArguments]
theorem trace_mgf_finset_le
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → CStarMatrix ι ι ℂ) (hm : ∀ i, Measurable (X i))
    (hsa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω))
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    (hind : iIndepFun X μ) (s : Finset κ)
    {H : CStarMatrix ι ι ℂ} (hH : IsSelfAdjoint H) :
    (∫ ω, trExp (H+∑ i∈s, X i ω) ∂μ) ≤
      trExp (H+∑ i∈s, CFC.log (∫ ω, NormedSpace.exp (X i ω) ∂μ)) := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty => simp [trExp]
  | @insert a s ha ih =>
    let A : Ω → CStarMatrix ι ι ℂ := fun ω => ∑ i∈s, X i ω
    have hmA : Measurable A := Finset.measurable_sum s (fun i _ => hm i)
    have hsaAll : ∀ᵐ ω ∂μ, ∀ i∈s, IsSelfAdjoint (X i ω) := by
      rw [Filter.eventually_all_finset]
      intro i _
      exact hsa i
    have hbAll : ∀ᵐ ω ∂μ, ∀ i∈s, ‖X i ω‖ ≤ L := by
      rw [Filter.eventually_all_finset]
      intro i _
      exact hb i
    have hsaA : ∀ᵐ ω ∂μ, IsSelfAdjoint (A ω) := by
      filter_upwards [hsaAll] with ω hω
      exact cstarMatrix_finset_sum_isSelfAdjoint s (fun i => X i ω) hω
    have hbA : ∀ᵐ ω ∂μ, ‖A ω‖ ≤ (s.card:ℝ)*L := by
      filter_upwards [hbAll] with ω hω
      calc
        ‖A ω‖ ≤ ∑ i∈s, ‖X i ω‖ := norm_sum_le _ _
        _ ≤ ∑ _i∈s, L := Finset.sum_le_sum hω
        _ = (s.card:ℝ)*L := by simp
    have hindA : IndepFun A (X a) μ := by
      simpa only [A, Finset.sum_fn] using
        hind.indepFun_finsetSum_of_notMem₀ (fun i => (hm i).aemeasurable) ha
    have hstep := independent_lieb_step μ hH hmA (hm a) hsaA (hsa a)
      (mul_nonneg (by positivity) hL) hL hbA (hb a) hindA
    have hlog := cstarMatrix_log_isSelfAdjoint (∫ ω, NormedSpace.exp (X a ω) ∂μ)
    calc
      (∫ ω, trExp (H+∑ i∈insert a s, X i ω) ∂μ) =
          ∫ ω, trExp (H+(A ω+X a ω)) ∂μ := by
        simp only [Finset.sum_insert ha, A, add_comm]
      _ ≤ ∫ ω, trExp ((H+CFC.log (∫ η, NormedSpace.exp (X a η) ∂μ))+∑ i∈s, X i ω) ∂μ := by
        simpa only [A, add_assoc, add_left_comm, add_comm] using hstep
      _ ≤ trExp ((H+CFC.log (∫ η, NormedSpace.exp (X a η) ∂μ))+
          ∑ i∈s, CFC.log (∫ ω, NormedSpace.exp (X i ω) ∂μ)) := ih (hH.add hlog)
      _ = trExp (H+∑ i∈insert a s, CFC.log (∫ ω, NormedSpace.exp (X i ω) ∂μ)) := by
        simp only [Finset.sum_insert ha, add_left_comm, add_comm]

/-- Exact norm-of-sum variance proxy after the genuine arbitrary-law
nonidentical trace-MGF iteration and one-sample log-CGF theorem. -/
theorem trace_mgf_le_card_exp_bernstein_variance
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → CStarMatrix ι ι ℂ) (hm : ∀ i, Measurable (X i))
    (hsa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω))
    (hmean : ∀ i, (∫ ω, X i ω ∂μ)=0)
    {theta K : ℝ} (htheta : 0 ≤ theta) (hK : 0 ≤ K) (hwin : theta*K < 3)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) (hind : iIndepFun X μ) :
    (∫ ω, trExp (theta • ∑ i, X i ω) ∂μ) ≤
      (Fintype.card ι:ℝ)*Real.exp (bernsteinG theta K * ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖) := by
  let Y : κ → Ω → CStarMatrix ι ι ℂ := fun i ω => theta • X i ω
  have hmY : ∀ i, Measurable (Y i) := fun i => (hm i).const_smul theta
  have hsaY : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (Y i ω) := by
    intro i
    filter_upwards [hsa i] with ω hω
    exact cstarMatrix_real_smul_isSelfAdjoint hω theta
  have hbY : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ theta*K := by
    intro i
    filter_upwards [hb i] with ω hω
    simp only [Y,norm_smul,Real.norm_eq_abs,abs_of_nonneg htheta]
    exact mul_le_mul_of_nonneg_left hω htheta
  have hindY : iIndepFun Y μ := by
    exact hind.comp (fun _ A => theta • A) (fun _ => (continuous_const_smul theta).measurable)
  have hmgf := trace_mgf_finset_le μ Y hmY hsaY (mul_nonneg htheta hK) hbY hindY
    Finset.univ (H := 0) (by exact isSelfAdjoint_iff.mpr (by simp))
  let V : CStarMatrix ι ι ℂ := ∑ i, ∫ ω, X i ω*X i ω ∂μ
  let J : CStarMatrix ι ι ℂ := ∑ i, CFC.log (∫ ω, NormedSpace.exp (theta • X i ω : CStarMatrix ι ι ℂ) ∂μ)
  have hV : 0 ≤ V := by
    apply Finset.sum_nonneg
    intro i _
    have hVi := integrable_square_of_bound μ (hm i).aestronglyMeasurable hK (hb i)
    have ho := cstar_integral_mono_ae (integrable_const (0 : CStarMatrix ι ι ℂ)) hVi
      (by filter_upwards [hsa i] with ω hω; exact cstarMatrix_selfAdjoint_mul_self_nonneg hω)
    simpa only [integral_zero] using ho
  have hJ : IsSelfAdjoint J := cstarMatrix_finset_sum_isSelfAdjoint Finset.univ _
    (fun i _ => cstarMatrix_log_isSelfAdjoint _)
  have hJV : J ≤ bernsteinG theta K • V := by
    calc
      J ≤ ∑ i, bernsteinG theta K • (∫ ω, X i ω*X i ω ∂μ) := by
        apply Finset.sum_le_sum
        intro i _
        exact log_integral_exp_le_bernstein_variance μ (hm i).aestronglyMeasurable (hsa i)
          (hmean i) htheta hwin (hb i)
      _ = bernsteinG theta K • V := by simp only [V, Finset.smul_sum]
  have hVnorm : V ≤ (‖V‖:ℂ) • (1 : CStarMatrix ι ι ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using!
      (IsSelfAdjoint.of_nonneg hV).le_algebraMap_norm_self
  have hscalar : J ≤ ((bernsteinG theta K * ‖V‖ : ℝ):ℂ) • (1 : CStarMatrix ι ι ℂ) := by
    have hs := real_smul_mono hVnorm (bernsteinG_nonneg hwin)
    apply hJV.trans
    change (bernsteinG theta K : ℂ) • V ≤
      (bernsteinG theta K : ℂ) • ((‖V‖ : ℂ) • (1 : CStarMatrix ι ι ℂ)) at hs
    rw [smul_smul, ← Complex.ofReal_mul] at hs
    exact hs
  have htrace := cstarMatrixTrace_normedSpace_exp_re_le_card_mul_exp_of_le_real_smul_one hJ hscalar
  have hmgf' : (∫ ω, trExp (theta • ∑ i, X i ω) ∂μ) ≤ trExp J := by
    simpa only [Y,J,zero_add,Finset.smul_sum] using hmgf
  exact hmgf'.trans htrace

end NumStability.MatrixBernsteinGeneralLaw.SumMGF

end
