import ComputationalMathematics.Analysis.MatrixBernstein.BernsteinMGF
import ComputationalMathematics.Analysis.MatrixInequalities.GoldenThompson

/-!
# Two-sided matrix Bernstein tails for arbitrary laws

Spectral diagonalization bounds the exponential of a self-adjoint matrix norm
by the sum of its positive and negative exponential traces. Markov's inequality
and the actual trace-MGF bound give `Tail.norm_tail_chernoff`; the exact optimizer
then gives `Tail.norm_tail_bernstein_of_denominator_pos` with constants 2n, 1/2
and 1/3. Here n is the nonempty matrix-index cardinality.

Zero variance is handled by proving a.e. vanishing of every summand, independently
of centering or independence. Positive-threshold events then have measure zero,
and the non-strict threshold-zero event has probability one. The rational tail
formula is stated on its positive-denominator domain; no 0/0 convention is used.
All declarations extend `NumStability.MatrixBernsteinGeneralLaw.Tail`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder MatrixOrder

namespace NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.CGF
open NumStability.MatrixBernsteinGeneralLaw.SumMGF
open NumStability.MatrixInequalities.GoldenThompson
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The rational normed algebra structure on complex C⋆-matrices, by restriction of scalars
from `ℂ`. -/
local instance cstarRatNormedAlgebra : NormedAlgebra ℚ (CStarMatrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _
/-- The Borel σ-algebra on complex C⋆-matrices. -/
local instance cstarMeasurableSpace : MeasurableSpace (CStarMatrix ι ι ℂ) := borel _
local instance cstarBorelSpace : BorelSpace (CStarMatrix ι ι ℂ) := ⟨rfl⟩
local instance cstarFiniteDimComplex : FiniteDimensional ℂ (CStarMatrix ι ι ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix ι ι ℂ ≃L[ℂ] CStarMatrix ι ι ℂ).toLinearEquiv.finiteDimensional
local instance cstarFiniteDimReal : FiniteDimensional ℝ (CStarMatrix ι ι ℂ) :=
  FiniteDimensional.trans ℝ ℂ _

lemma trExp_eq_sum_exp_eigenvalues {A : CStarMatrix ι ι ℂ}
    (hM : Matrix.IsHermitian (CStarMatrix.ofMatrix.symm A)) (theta : ℝ) :
    trExp (theta • A) = ∑ i, Real.exp (theta * hM.eigenvalues i) := by
  let u := matrixUnitaryToCStar (star hM.eigenvectorUnitary)
  have hd : (u : CStarMatrix ι ι ℂ) * A * star (u : CStarMatrix ι ι ℂ) =
      CStarMatrix.ofMatrix (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))) := by
    change (star (hM.eigenvectorUnitary : Matrix ι ι ℂ)) * CStarMatrix.ofMatrix.symm A *
      star (star (hM.eigenvectorUnitary : Matrix ι ι ℂ)) = _
    simpa [Unitary.conjStarAlgAut_star_apply] using! hM.conjStarAlgAut_star_eigenvectorUnitary
  have hds : (u : CStarMatrix ι ι ℂ) * (theta • A) * star (u : CStarMatrix ι ι ℂ) =
      CStarMatrix.ofMatrix (Matrix.diagonal (fun i => ((theta*hM.eigenvalues i : ℝ) : ℂ))) := by
    rw [mul_smul_comm, smul_mul_assoc, hd]
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · simp [hij]
  have ht := trace_unitary_conj u (NormedSpace.exp (theta • A))
  rw [← exp_unitary_conj, hds, exp_diagonal] at ht
  unfold trExp
  rw [← ht]
  simp only [cstarMatrixTrace, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply_eq,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Complex.ofReal_re]

lemma exp_le_trExp_of_mem_spectrum {A : CStarMatrix ι ι ℂ}
    (hA : IsSelfAdjoint A) (theta : ℝ) {x : ℝ} (hx : x ∈ spectrum ℝ A) :
    Real.exp (theta*x) ≤ trExp (theta • A) := by
  have hM : Matrix.IsHermitian (CStarMatrix.ofMatrix.symm A) :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr hA
  have hxM : x ∈ spectrum ℝ (CStarMatrix.ofMatrix.symm A) := hx
  rw [hM.spectrum_real_eq_range_eigenvalues] at hxM
  obtain ⟨i, rfl⟩ := hxM
  rw [trExp_eq_sum_exp_eigenvalues hM]
  exact Finset.single_le_sum (f := fun j => Real.exp (theta*hM.eigenvalues j))
    (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)

lemma trExp_nonneg {A : CStarMatrix ι ι ℂ} (hA : IsSelfAdjoint A) :
    0 ≤ trExp A := by
  exact cstarMatrixTrace_re_nonneg_of_nonneg
    (cstarMatrix_normedSpace_exp_isStrictlyPositive_of_isSelfAdjoint A hA).nonneg

/-- A norm excursion has an exponential trace witness in one of the two signs. -/
lemma exp_norm_le_two_traces [Nonempty ι] {A : CStarMatrix ι ι ℂ}
    (hA : IsSelfAdjoint A) (theta : ℝ) :
    Real.exp (theta*‖A‖) ≤ trExp (theta • A)+trExp ((-theta) • A) := by
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum A hA with hp | hn
  · exact (exp_le_trExp_of_mem_spectrum hA theta hp).trans
      (le_add_of_nonneg_right (trExp_nonneg (cstarMatrix_real_smul_isSelfAdjoint hA (-theta))))
  · have hn' : -‖A‖ ∈ spectrum ℝ A := hn
    have h := exp_le_trExp_of_mem_spectrum hA (-theta) hn'
    have hh : Real.exp (theta*‖A‖) ≤ trExp ((-theta) • A) := by simpa using h
    exact hh.trans (le_add_of_nonneg_left
      (trExp_nonneg (cstarMatrix_real_smul_isSelfAdjoint hA theta)))

/-- Ordinary Markov applied to the sum of the two nonnegative trace statistics. -/
theorem norm_tail_le_two_trace_integrals [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → CStarMatrix ι ι ℂ} (hsa : ∀ᵐ ω ∂μ, IsSelfAdjoint (Z ω))
    {theta t : ℝ} (htheta : 0 ≤ theta)
    (hp : Integrable (fun ω => trExp (theta • Z ω)) μ)
    (hn : Integrable (fun ω => trExp ((-theta) • Z ω)) μ) :
    μ.real {ω | t ≤ ‖Z ω‖} ≤ Real.exp (-theta*t) *
      ((∫ ω, trExp (theta • Z ω) ∂μ)+(∫ ω, trExp ((-theta) • Z ω) ∂μ)) := by
  let F : Ω → ℝ := fun ω => trExp (theta • Z ω)+trExp ((-theta) • Z ω)
  have hF : Integrable F μ := hp.add hn
  have hFn : 0 ≤ᵐ[μ] F := by
    filter_upwards [hsa] with ω hω
    exact add_nonneg (trExp_nonneg (cstarMatrix_real_smul_isSelfAdjoint hω theta))
      (trExp_nonneg (cstarMatrix_real_smul_isSelfAdjoint hω (-theta)))
  have hsub : {ω | t ≤ ‖Z ω‖} ≤ᵐ[μ] {ω | Real.exp (theta*t) ≤ F ω} := by
    filter_upwards [hsa] with ω hω
    intro ht
    exact ((Real.exp_le_exp).2 (mul_le_mul_of_nonneg_left ht htheta)).trans
      (exp_norm_le_two_traces hω theta)
  have hmono : μ.real {ω | t ≤ ‖Z ω‖} ≤ μ.real {ω | Real.exp (theta*t) ≤ F ω} := by
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hFn hF (Real.exp (theta*t))
  have hdiv : μ.real {ω | Real.exp (theta*t) ≤ F ω} ≤
      (∫ ω, F ω ∂μ) / Real.exp (theta*t) := (le_div_iff₀' (Real.exp_pos _)).2 hmarkov
  calc
    μ.real {ω | t ≤ ‖Z ω‖} ≤ (∫ ω, F ω ∂μ) / Real.exp (theta*t) := hmono.trans hdiv
    _ = _ := by
      rw [integral_add hp hn, div_eq_mul_inv, ← Real.exp_neg]
      simp only [neg_mul]
      ring

/-- Two-sided arbitrary-law matrix Chernoff bound, derived from the actual MGF. -/
theorem norm_tail_chernoff [Nonempty ι]
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → CStarMatrix ι ι ℂ) (hm : ∀ i, Measurable (X i))
    (hsa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω))
    (hmean : ∀ i, (∫ ω, X i ω ∂μ)=0)
    {theta K t : ℝ} (htheta : 0 ≤ theta) (hK : 0 ≤ K) (hwin : theta*K < 3)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) (hind : iIndepFun X μ) :
    μ.real {ω | t ≤ ‖∑ i, X i ω‖} ≤
      2*(Fintype.card ι:ℝ)*Real.exp
        (bernsteinG theta K * ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖-theta*t) := by
  let S : Ω → CStarMatrix ι ι ℂ := fun ω => ∑ i, X i ω
  have hmS : Measurable S := Finset.measurable_sum _ (fun i _ => hm i)
  have hsaS : ∀ᵐ ω ∂μ, IsSelfAdjoint (S ω) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i, IsSelfAdjoint (X i ω) := Filter.eventually_all.2 hsa
    filter_upwards [hall] with ω hω
    exact cstarMatrix_finset_sum_isSelfAdjoint _ _ (fun i _ => hω i)
  have hbS : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ (Fintype.card κ:ℝ)*K := by
    have hall : ∀ᵐ ω ∂μ, ∀ i, ‖X i ω‖ ≤ K := Filter.eventually_all.2 hb
    filter_upwards [hall] with ω hω
    exact (norm_sum_le _ _).trans (by simpa using! Finset.sum_le_sum (fun i _ => hω i))
  have hint (a : ℝ) : Integrable (fun ω => trExp (a • S ω)) μ := by
    have hh : ∀ᵐ ω ∂μ, ‖a • S ω‖ ≤ |a| * ((Fintype.card κ:ℝ)*K) := by
      filter_upwards [hbS] with ω hω
      simpa only [norm_smul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hω (abs_nonneg a)
    simpa only [zero_add] using integrable_trExp_add_of_bound μ 0
      (hmS.fun_const_smul a).aestronglyMeasurable hh
  have ht := norm_tail_le_two_trace_integrals μ hsaS htheta (hint theta) (hint (-theta)) (t:=t)
  have hp := trace_mgf_le_card_exp_bernstein_variance μ X hm hsa hmean htheta hK hwin hb hind
  let Y : κ → Ω → CStarMatrix ι ι ℂ := fun i ω => -X i ω
  have hYsa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (Y i ω) := by
    intro i; filter_upwards [hsa i] with ω hω; exact hω.neg
  have hYm : ∀ i, (∫ ω, Y i ω ∂μ)=0 := by intro i; simp [Y, integral_neg, hmean]
  have hYb : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ K := by simpa [Y] using hb
  have hYi : iIndepFun Y μ := hind.comp (fun _ A => -A) (fun _ => continuous_neg.measurable)
  have hn := trace_mgf_le_card_exp_bernstein_variance μ Y (fun i => (hm i).neg)
    hYsa hYm htheta hK hwin hYb hYi
  have hn' : (∫ ω, trExp ((-theta) • S ω) ∂μ) ≤
      (Fintype.card ι:ℝ)*Real.exp (bernsteinG theta K * ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖) := by
    simpa only [Y,S,Finset.sum_neg_distrib,smul_neg,neg_smul,neg_mul_neg] using hn
  have hp' : (∫ ω, trExp (theta • S ω) ∂μ) ≤
      (Fintype.card ι:ℝ)*Real.exp (bernsteinG theta K * ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖) := hp
  calc
    μ.real {ω | t ≤ ‖∑ i, X i ω‖} ≤ Real.exp (-theta*t)*
      ((∫ ω, trExp (theta • S ω) ∂μ)+(∫ ω, trExp ((-theta) • S ω) ∂μ)) := ht
    _ ≤ Real.exp (-theta*t)*(2*((Fintype.card ι:ℝ)*Real.exp
      (bernsteinG theta K * ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖))) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_sub, neg_mul, Real.exp_neg]; ring

/-- Exact optimizer; K=0 and t=0 are included when v>0. -/
lemma bernstein_optimizer {v K t : ℝ} (hv : 0<v) (hK : 0≤K) (ht : 0≤t) :
    0 ≤ t/(v+K*t/3) ∧ (t/(v+K*t/3))*K<3 ∧
    bernsteinG (t/(v+K*t/3)) K*v-(t/(v+K*t/3))*t =
      -((t^2/2)/(v+K*t/3)) := by
  have hD : 0 < v+K*t/3 := by positivity
  have hwin : (t/(v+K*t/3))*K < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    nlinarith
  refine ⟨div_nonneg ht hD.le,hwin,?_⟩
  have hd : 1-(t/(v+K*t/3))*K/3 = v/(v+K*t/3) := by field_simp; ring
  unfold bernsteinG
  rw [hd]
  field_simp
  ring

theorem norm_tail_bernstein_of_variance_pos [Nonempty ι]
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → CStarMatrix ι ι ℂ) (hm : ∀ i, Measurable (X i))
    (hsa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω))
    (hmean : ∀ i, (∫ ω, X i ω ∂μ)=0) {K t : ℝ} (hK : 0≤K) (ht : 0≤t)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖≤K) (hind : iIndepFun X μ)
    (hv : 0 < ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖) :
    μ.real {ω | t ≤ ‖∑ i, X i ω‖} ≤ 2*(Fintype.card ι:ℝ)*
      Real.exp (-((t^2/2)/(‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖+K*t/3))) := by
  obtain ⟨hl, hw, he⟩ := bernstein_optimizer hv hK ht
  simpa only [he] using norm_tail_chernoff μ X hm hsa hmean hl hK hw hb hind (t:=t)

/-- Continuous real trace functional, for arbitrary Bochner expectation. -/
def traceReCLM : CStarMatrix ι ι ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (cstarMatrixTrace A).re
      map_add' := fun A B => by
        change (cstarMatrixTrace (A+B)).re = (cstarMatrixTrace A).re+(cstarMatrixTrace B).re
        rw [cstarMatrixTrace_add,Complex.add_re]
      map_smul' := fun r A => by
        change (cstarMatrixTrace ((r:ℂ) • A)).re = r*(cstarMatrixTrace A).re
        rw [cstarMatrixTrace_smul]
        simp }

lemma trace_square_re_eq_zero_iff {A : CStarMatrix ι ι ℂ} (hA : IsSelfAdjoint A) :
    (cstarMatrixTrace (A*A)).re=0 ↔ A=0 := by
  constructor
  · intro h
    have hp : 0 ≤ Matrix.trace ((CStarMatrix.ofMatrix.symm A)ᴴ * CStarMatrix.ofMatrix.symm A) :=
      (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
    have hre : (Matrix.trace ((CStarMatrix.ofMatrix.symm A)ᴴ * CStarMatrix.ofMatrix.symm A)).re=0 := by
      change (cstarMatrixTrace (star A*A)).re=0
      simpa only [hA.star_eq] using h
    have hz : Matrix.trace ((CStarMatrix.ofMatrix.symm A)ᴴ * CStarMatrix.ofMatrix.symm A)=0 := by
      apply Complex.ext
      · exact hre
      · exact (Complex.nonneg_iff.mp hp).2.symm
    have hm := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz
    exact hm
  · intro h; simp [h,cstarMatrixTrace]

/-- Vanishing norm-of-sum variance forces every summand to vanish a.e.
No independence or centering is needed for this endpoint fact. -/
@[nolint unusedArguments]
theorem ae_zero_of_variance_zero
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → CStarMatrix ι ι ℂ) (hm : ∀ i, Measurable (X i))
    (hsa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω))
    {K : ℝ} (hK : 0≤K) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖≤K)
    (hv : ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖=0) :
    ∀ i, X i =ᵐ[μ] 0 := by
  have hi : ∀ i, Integrable (fun ω => X i ω*X i ω) μ :=
    fun i => integrable_square_of_bound μ (hm i).aestronglyMeasurable hK (hb i)
  have ht : ∀ i, Integrable (fun ω => traceReCLM (X i ω*X i ω)) μ :=
    fun i => traceReCLM.integrable_comp (hi i)
  have hn : ∀ i, 0 ≤ᵐ[μ] (fun ω => traceReCLM (X i ω*X i ω)) := by
    intro i
    filter_upwards [hsa i] with ω hω
    exact cstarMatrixTrace_re_nonneg_of_nonneg (cstarMatrix_selfAdjoint_mul_self_nonneg hω)
  have hV : (∑ i, ∫ ω, X i ω*X i ω ∂μ)=0 := norm_eq_zero.mp hv
  have hz : (∑ i, ∫ ω, traceReCLM (X i ω*X i ω) ∂μ)=0 := by
    calc
      _ = ∑ i, traceReCLM (∫ ω, X i ω*X i ω ∂μ) :=
        Finset.sum_congr rfl (fun i _ => traceReCLM.integral_comp_comm (hi i))
      _ = traceReCLM (∑ i, ∫ ω, X i ω*X i ω ∂μ) := (map_sum _ _ _).symm
      _ = 0 := by rw [hV]; exact map_zero _
  have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => integral_nonneg_of_ae (hn i))).1 hz
  intro i
  have hae := (integral_eq_zero_iff_of_nonneg_ae (hn i) (ht i)).1 (heach i (Finset.mem_univ i))
  filter_upwards [hae,hsa i] with ω hω hsω
  exact (trace_square_re_eq_zero_iff hsω).1 hω

theorem sum_ae_zero_of_variance_zero
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → CStarMatrix ι ι ℂ) (hm : ∀ i, Measurable (X i))
    (hsa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω))
    {K : ℝ} (hK : 0≤K) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖≤K)
    (hv : ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖=0) :
    (fun ω => ∑ i, X i ω) =ᵐ[μ] 0 := by
  have hall := Filter.eventually_all.2 (ae_zero_of_variance_zero μ X hm hsa hK hb hv)
  filter_upwards [hall] with ω hω
  simp only [Pi.zero_apply] at hω ⊢
  simp [hω]

theorem norm_tail_eq_zero_of_variance_zero
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → CStarMatrix ι ι ℂ) (hm : ∀ i, Measurable (X i))
    (hsa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω))
    {K t : ℝ} (hK : 0≤K) (ht : 0<t) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖≤K)
    (hv : ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖=0) :
    μ {ω | t≤‖∑ i, X i ω‖}=0 := by
  have hz := sum_ae_zero_of_variance_zero μ X hm hsa hK hb hv
  have he : {ω | t≤‖∑ i, X i ω‖} =ᵐ[μ] (∅ : Set Ω) := by
    filter_upwards [hz] with ω hω
    simp only [Pi.zero_apply] at hω
    change (t≤‖∑ i, X i ω‖) ↔ False
    rw [hω,norm_zero]
    exact iff_false_intro (not_le_of_gt ht)
  simpa using measure_congr he

omit [DecidableEq ι] in
lemma norm_tail_zero_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → CStarMatrix ι ι ℂ) :
    μ {ω | 0≤‖Z ω‖}=1 := by simp

/-- The literal Bernstein formula on its nonzero-denominator regime, with
variance zero handled by actual a.e. vanishing, not by assigning 0/0. -/
theorem norm_tail_bernstein_of_denominator_pos [Nonempty ι]
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → CStarMatrix ι ι ℂ) (hm : ∀ i, Measurable (X i))
    (hsa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (X i ω))
    (hmean : ∀ i, (∫ ω, X i ω ∂μ)=0) {K t : ℝ} (hK : 0≤K) (ht : 0≤t)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖≤K) (hind : iIndepFun X μ)
    (hD : 0 < ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖+K*t/3) :
    μ.real {ω | t ≤ ‖∑ i, X i ω‖} ≤ 2*(Fintype.card ι:ℝ)*
      Real.exp (-((t^2/2)/(‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖+K*t/3))) := by
  by_cases hv : 0 < ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖
  · exact norm_tail_bernstein_of_variance_pos μ X hm hsa hmean hK ht hb hind hv
  · have hv0 : ‖∑ i, ∫ ω, X i ω*X i ω ∂μ‖=0 := le_antisymm (le_of_not_gt hv) (norm_nonneg _)
    have htpos : 0<t := by
      by_contra h; have : t=0 := le_antisymm (le_of_not_gt h) ht
      simp [hv0,this] at hD
    have he := norm_tail_eq_zero_of_variance_zero μ X hm hsa hK htpos hb hv0
    rw [Measure.real_def,he,ENNReal.toReal_zero]
    positivity

end NumStability.MatrixBernsteinGeneralLaw.Tail

end
