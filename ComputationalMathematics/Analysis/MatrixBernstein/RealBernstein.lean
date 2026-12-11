import ComputationalMathematics.Analysis.MatrixBernstein.BernsteinTail
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import ComputationalMathematics.Analysis.OperatorNorms.RealComplexification
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.BaiDemmelGu.DistanceToInstability

/-!
# Real symmetric matrix Bernstein inequality

The complexification bridge preserves the genuine real Euclidean operator norm,
real Bochner expectations, matrix squares and the complete variance matrix.
`Tail.RealSpecialization.real_symmetric_norm_tail_bernstein_original_bound`
therefore gives the exact two-sided bound for arbitrary independent, potentially
different, bounded centered real symmetric matrix laws. Necessary integrability
is derived from the operator bounds. Nonnegativity of the bound constant
is derived on the positive-denominator domain, rather than assumed by this API.

The real APIs also give exact zero-variance, zero-bound, empty-family and
threshold-zero event probabilities, separately from the rational tail formula.
No convention is imposed on an undefined 0/0.

The `Matrix.Norms.Elementwise` scope supplies a norm for real Bochner integration;
all concentration bounds explicitly use the Euclidean operator norm.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder MatrixOrder

namespace NumStability.MatrixBernsteinGeneralLaw.Tail

/-- Exact operator-norm bridge for genuine real Euclidean matrices. -/
lemma norm_complexification_eq_real_operatorNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖finiteComplexCStarMatrix A‖ = realMatrixOperatorNorm A := by
  rw [finiteComplexCStarMatrix, cstarMatrix_norm_eq_complexMatrixOp2,
    realMatrixOperatorNorm_eq_complexMatrixOp2_realRectToCMatrix]
  rfl

end NumStability.MatrixBernsteinGeneralLaw.Tail

namespace NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization
open NumStability.MatrixBernsteinGeneralLaw.CGF
open NumStability.MatrixBernsteinGeneralLaw.Tail
open scoped Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The Borel σ-algebra on real square matrices. -/
local instance realMatrixMeasurableSpace : MeasurableSpace (Matrix ι ι ℝ) := borel _
local instance realMatrixBorelSpace : BorelSpace (Matrix ι ι ℝ) := ⟨rfl⟩
/-- The rational normed algebra structure on complex C⋆-matrices, by restriction of scalars from
`ℂ`. -/
local instance cstarRatNormedAlgebra : NormedAlgebra ℚ (CStarMatrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ _
/-- The Borel σ-algebra on complex C⋆-matrices. -/
local instance cstarMeasurableSpace : MeasurableSpace (CStarMatrix ι ι ℂ) := borel _
local instance cstarBorelSpace : BorelSpace (CStarMatrix ι ι ℂ) := ⟨rfl⟩
local instance cstarFiniteDimComplex : FiniteDimensional ℂ (CStarMatrix ι ι ℂ) :=
  (CStarMatrix.ofMatrixL : Matrix ι ι ℂ ≃L[ℂ] CStarMatrix ι ι ℂ).toLinearEquiv.finiteDimensional
local instance cstarFiniteDimReal : FiniteDimensional ℝ (CStarMatrix ι ι ℂ) :=
  FiniteDimensional.trans ℝ ℂ _

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma complexification_matrix_zero :
    finiteComplexCStarMatrix (0 : Matrix ι ι ℝ) = 0 := by
  ext i j
  rfl

/-- Projection to the real entries. Its norm is not used as an operator norm. -/
def realPartCLM : CStarMatrix ι ι ℂ →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A i j => (A i j).re
      map_add' := by intro A B; ext i j; exact Complex.add_re _ _
      map_smul' := by intro r A; ext i j; simp }

omit [DecidableEq ι] in
@[simp] lemma realPart_complexification (M : Matrix ι ι ℝ) :
    realPartCLM (finiteComplexCStarMatrix M)=M := by ext i j; rfl

omit [DecidableEq ι] in
lemma complexification_square (M : Matrix ι ι ℝ) :
    finiteComplexCStarMatrix (M*M)=finiteComplexCStarMatrix M*finiteComplexCStarMatrix M := by
  exact finiteComplexCStarMatrix_mul M M

/-- Original operator boundedness supplies actual Bochner integrability of both
real matrices and their squares; no finite-law hypothesis is present. -/
lemma bounded_real_integrable {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → Matrix (Fin n) (Fin n) ℝ} (hm : Measurable X)
    {K : ℝ} (hK : 0≤K) (hb : ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X ω)≤K) :
    Integrable X μ ∧ Integrable (fun ω => X ω*X ω) μ := by
  have hmC : Measurable (fun ω => finiteComplexCStarMatrix (X ω)) :=
    realMatrixComplexificationCLM.continuous.measurable.comp hm
  have hbC : ∀ᵐ ω ∂μ, ‖finiteComplexCStarMatrix (X ω)‖≤K := by
    simpa only [norm_complexification_eq_real_operatorNorm] using hb
  have hC : Integrable (fun ω => finiteComplexCStarMatrix (X ω)) μ :=
    (integrable_const K).mono' hmC.aestronglyMeasurable hbC
  have hCsq := integrable_square_of_bound μ hmC.aestronglyMeasurable hK hbC
  constructor
  · simpa only [realPart_complexification] using realPartCLM.integrable_comp hC
  · have hp := realPartCLM.integrable_comp hCsq
    simpa only [← complexification_square,realPart_complexification] using hp

/-- Both the exact variance matrix and the exact Euclidean operator norm
survive complexification. -/
@[nolint unusedArguments]
lemma variance_complexification {n : ℕ}
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ) (hm : ∀ i, Measurable (X i))
    {K : ℝ} (hK : 0≤K) (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω)≤K) :
    (∑ i, ∫ ω, finiteComplexCStarMatrix (X i ω)*finiteComplexCStarMatrix (X i ω) ∂μ) =
      finiteComplexCStarMatrix (∑ i, ∫ ω, X i ω*X i ω ∂μ) := by
  calc
    _ = ∑ i, finiteComplexCStarMatrix (∫ ω, X i ω*X i ω ∂μ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [← complexification_square]
      exact integral_complexification (bounded_real_integrable μ (hm i) hK (hb i)).2
    _ = _ := (map_sum realMatrixComplexificationCLM _ _).symm

/-- Real-symmetric matrix laws, exact Euclidean operator norms and
exact variance; the literal formula is asserted only when its denominator is positive. -/
theorem real_symmetric_norm_tail_bernstein {n : ℕ} (hn : 0<n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b=X i ω b a)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ)=0) {K t : ℝ} (hK : 0≤K) (ht : 0≤t)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω)≤K) (hind : iIndepFun X μ)
    (hD : 0 < realMatrixOperatorNorm (∑ i, ∫ ω, X i ω*X i ω ∂μ)+K*t/3) :
    μ.real {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)} ≤ 2*(n:ℝ)*
      Real.exp (-((t^2/2)/(realMatrixOperatorNorm (∑ i, ∫ ω, X i ω*X i ω ∂μ)+K*t/3))) := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let Y : κ → Ω → CStarMatrix (Fin n) (Fin n) ℂ :=
    fun i ω => finiteComplexCStarMatrix (X i ω)
  have hmY : ∀ i, Measurable (Y i) :=
    fun i => realMatrixComplexificationCLM.continuous.measurable.comp (hm i)
  have hsaY : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (Y i ω) := by
    intro i
    filter_upwards [hsym i] with ω hω
    exact finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric _ hω
  have hbY : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖≤K := by
    simpa only [Y,norm_complexification_eq_real_operatorNorm] using hb
  have hmeanY : ∀ i, (∫ ω, Y i ω ∂μ)=0 := by
    intro i
    change (∫ ω, finiteComplexCStarMatrix (X i ω) ∂μ)=0
    rw [integral_complexification (bounded_real_integrable μ (hm i) hK (hb i)).1,hmean i]
    exact complexification_matrix_zero
  have hiY : iIndepFun Y μ := hind.comp (fun _ => finiteComplexCStarMatrix)
    (fun _ => realMatrixComplexificationCLM.continuous.measurable)
  have hV : (∑ i, ∫ ω, Y i ω*Y i ω ∂μ)=
      finiteComplexCStarMatrix (∑ i, ∫ ω, X i ω*X i ω ∂μ) :=
    variance_complexification μ X hm hK hb
  have hS (ω : Ω) : (∑ i, Y i ω)=finiteComplexCStarMatrix (∑ i, X i ω) :=
    (map_sum realMatrixComplexificationCLM _ _).symm
  have hDc : 0 < ‖∑ i, ∫ ω, Y i ω*Y i ω ∂μ‖+K*t/3 := by
    simpa only [hV,norm_complexification_eq_real_operatorNorm] using hD
  have htC := norm_tail_bernstein_of_denominator_pos μ Y hmY hsaY hmeanY hK ht hbY hiY hDc
  simpa only [hS,hV,norm_complexification_eq_real_operatorNorm,Fintype.card_fin] using htC

/-- The real variance-zero endpoint has the same actual a.e.-vanishing meaning. -/
theorem real_ae_zero_of_variance_zero {n : ℕ}
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b=X i ω b a)
    {K : ℝ} (hK : 0≤K) (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω)≤K)
    (hv : realMatrixOperatorNorm (∑ i, ∫ ω, X i ω*X i ω ∂μ)=0) :
    ∀ i, X i =ᵐ[μ] 0 := by
  let Y : κ → Ω → CStarMatrix (Fin n) (Fin n) ℂ := fun i ω => finiteComplexCStarMatrix (X i ω)
  have hmY : ∀ i, Measurable (Y i) :=
    fun i => realMatrixComplexificationCLM.continuous.measurable.comp (hm i)
  have hsaY : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (Y i ω) := by
    intro i; filter_upwards [hsym i] with ω hω
    exact finiteComplexCStarMatrix_isSelfAdjoint_of_symmetric _ hω
  have hbY : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖≤K := by
    simpa only [Y,norm_complexification_eq_real_operatorNorm] using hb
  have hV := variance_complexification μ X hm hK hb
  have hvY : ‖∑ i, ∫ ω, Y i ω*Y i ω ∂μ‖=0 := by
    simpa only [Y,hV,norm_complexification_eq_real_operatorNorm] using hv
  have hz := ae_zero_of_variance_zero μ Y hmY hsaY hK hbY hvY
  intro i
  filter_upwards [hz i] with ω hω
  have he := congrArg (realPartCLM (ι := Fin n)) hω
  simpa only [Y,realPart_complexification,Pi.zero_apply,map_zero] using he

/-- Empty independent families are not removed: their norm tail is exact. -/
lemma real_empty_family_tail {n : ℕ}
    {κ Ω : Type*} [Fintype κ] [IsEmpty κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    μ {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)} = if t≤0 then 1 else 0 := by
  have hz : realMatrixOperatorNorm (0 : Matrix (Fin n) (Fin n) ℝ)=0 := by
    rw [← norm_complexification_eq_real_operatorNorm]
    simp
  by_cases ht : t≤0
  · have he : {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)}=Set.univ := by
      ext ω; simp [hz,ht]
    rw [he,measure_univ,ite_eq_left ht]
  · have he : {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)}=∅ := by
      ext ω; simp [hz,ht]
    rw [he,measure_empty,ite_eq_right ht]

/-- The deterministic norm bound already makes K nonnegative on the
literal positive-denominator domain, including the empty-family branch. -/
theorem real_symmetric_norm_tail_bernstein_original_bound {n : ℕ} (hn : 0<n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b=X i ω b a)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ)=0) {K t : ℝ} (ht : 0≤t)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω)≤K) (hind : iIndepFun X μ)
    (hD : 0 < realMatrixOperatorNorm (∑ i, ∫ ω, X i ω*X i ω ∂μ)+K*t/3) :
    μ.real {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)} ≤ 2*(n:ℝ)*
      Real.exp (-((t^2/2)/(realMatrixOperatorNorm (∑ i, ∫ ω, X i ω*X i ω ∂μ)+K*t/3))) := by
  have hK : 0≤K := by
    by_cases hi : Nonempty κ
    · let := hi
      obtain ⟨ω,hω⟩ := (hb (Classical.arbitrary κ)).exists
      exact (norm_nonneg (realMatrixContinuousLinearMap _)).trans hω
    · let : IsEmpty κ := not_nonempty_iff.mp hi
      have hz : realMatrixOperatorNorm (0 : Matrix (Fin n) (Fin n) ℝ)=0 := by
        rw [← norm_complexification_eq_real_operatorNorm]; simp
      have hDt : 0<K*t/3 := by simpa only [Finset.sum_empty,Finset.univ_eq_empty,hz,zero_add] using hD
      by_contra hneg
      have hKt : K*t≤0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hneg)) ht
      linarith
  exact real_symmetric_norm_tail_bernstein hn μ X hm hsym hmean hK ht hb hind hD

lemma real_norm_tail_eq_zero_of_each_ae_zero {n : ℕ}
    {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (hz : ∀ i, X i =ᵐ[μ] 0) {t : ℝ} (ht : 0<t) :
    μ {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)}=0 := by
  have hall := Filter.eventually_all.2 hz
  have he : {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)} =ᵐ[μ] (∅ : Set Ω) := by
    filter_upwards [hall] with ω hω
    have hs : (∑ i, X i ω)=0 := by simp only [Pi.zero_apply] at hω; simp [hω]
    change (t≤realMatrixOperatorNorm (∑ i, X i ω)) ↔ False
    rw [hs,← norm_complexification_eq_real_operatorNorm,complexification_matrix_zero,norm_zero]
    exact iff_false_intro (not_le_of_gt ht)
  simpa using measure_congr he

theorem real_norm_tail_eq_zero_of_variance_zero {n : ℕ}
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b=X i ω b a)
    {K t : ℝ} (hK : 0≤K) (ht : 0<t) (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω)≤K)
    (hv : realMatrixOperatorNorm (∑ i, ∫ ω, X i ω*X i ω ∂μ)=0) :
    μ {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)}=0 :=
  real_norm_tail_eq_zero_of_each_ae_zero μ X (real_ae_zero_of_variance_zero μ X hm hsym hK hb hv) ht

/-- K=0 requires no optimizer: the bound itself forces a.e. zero summands. -/
lemma real_norm_tail_eq_zero_of_bound_zero {n : ℕ}
    {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω)≤0)
    {t : ℝ} (ht : 0<t) : μ {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)}=0 := by
  apply real_norm_tail_eq_zero_of_each_ae_zero μ X _ ht
  intro i
  filter_upwards [hb i] with ω hω
  have hc : finiteComplexCStarMatrix (X i ω)=0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa only [norm_complexification_eq_real_operatorNorm] using hω)
      (norm_nonneg _)
  have hr := congrArg (realPartCLM (ι := Fin n)) hc
  simpa only [realPart_complexification,map_zero,Pi.zero_apply] using hr

lemma real_norm_tail_zero_eq_one {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Matrix (Fin n) (Fin n) ℝ) :
    μ {ω | 0≤realMatrixOperatorNorm (Z ω)}=1 := by
  have he : {ω | 0≤realMatrixOperatorNorm (Z ω)}=Set.univ := by
    ext ω; exact iff_true_intro (norm_nonneg _)
  rw [he,measure_univ]

end NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization


end

/-!
## Complete guarded rate

The full finite-family corollary preserves the numerical bound at every nonzero
denominator and states the exact event laws at zero. A negative denominator
already gives a rate at least one, covering arbitrary real bounds and empty
families through the same statement.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix.Norms.Elementwise

namespace NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization

/-- The real normed space structure on real `n × n` matrices given by `Matrix.normedSpace`. -/
local instance guardedRealMatrixNormedSpace {n : ℕ} :
    NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance guardedRealMatrixMeasurableSpace {n : ℕ} :
    MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) := borel _
local instance guardedRealMatrixBorelSpace {n : ℕ} :
    BorelSpace (Matrix (Fin n) (Fin n) ℝ) := ⟨rfl⟩

/-- For a negative denominator the numerical Bernstein expression is already
at least one. This elementary fact does not use a tail bound as a premise. -/
lemma one_le_bernstein_rate_of_denominator_neg {n : ℕ} (hn : 0<n)
    (t : ℝ) {D : ℝ} (hD : D<0) :
    1 ≤ (2:ℝ)*(n:ℝ)*Real.exp (-(t^2/2)/D) := by
  have hnR : (1:ℝ)≤(n:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
  have he : 0≤-(t^2/2)/D := div_nonneg_of_nonpos
    (neg_nonpos.mpr (div_nonneg (sq_nonneg t) (by norm_num))) hD.le
  have hexp : 1≤Real.exp (-(t^2/2)/D) := Real.one_le_exp he
  have hfac : 1≤(2:ℝ)*(n:ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : 0≤(2:ℝ)*(n:ℝ))
  exact hfac.trans (by simpa only [mul_one] using hmul)

/-- Full guarded completion for arbitrary finite independent real symmetric
matrix laws. Empty families and arbitrary real K remain included. The rational
rate is asserted at every nonzero denominator; its zero case is an exact event
law, not a value assigned to division by zero. -/
theorem real_symmetric_norm_tail_bernstein_guarded {n : ℕ} (hn : 0<n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ) (K : ℝ)
    (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b=X i ω b a)
    (hind : iIndepFun X μ)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ)=0)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω)≤K)
    (t : ℝ) (ht : 0≤t) :
    let v := realMatrixOperatorNorm (∑ i, ∫ ω, (X i ω)^2 ∂μ)
    let D := v+K*t/3
    let p := μ.real {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)}
    (D=0 → ((t=0 → p=1) ∧ (0<t → p=0))) ∧
      (D≠0 → p≤(2:ℝ)*(n:ℝ)*Real.exp (-(t^2/2)/D)) := by
  let v := realMatrixOperatorNorm (∑ i, ∫ ω, (X i ω)^2 ∂μ)
  let D := v+K*t/3
  let p := μ.real {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)}
  change (D=0 → ((t=0 → p=1) ∧ (0<t → p=0))) ∧
    (D≠0 → p≤(2:ℝ)*(n:ℝ)*Real.exp (-(t^2/2)/D))
  constructor
  · intro hD
    constructor
    · intro ht0
      dsimp only [p]
      rw [ht0,Measure.real_def,real_norm_tail_zero_eq_one μ,ENNReal.toReal_one]
    · intro htpos
      by_cases hi : Nonempty κ
      · let := hi
        obtain ⟨ω,hω⟩ := (hb (Classical.arbitrary κ)).exists
        have hK : 0≤K := (norm_nonneg (realMatrixContinuousLinearMap _)).trans hω
        have hvnonneg : 0≤v := norm_nonneg (realMatrixContinuousLinearMap _)
        have hKt : 0≤K*t/3 := by positivity
        have hv0 : v=0 := by dsimp only [D] at hD; linarith
        have hv0' : realMatrixOperatorNorm (∑ i, ∫ ω, X i ω*X i ω ∂μ)=0 := by
          simpa only [v,pow_two] using hv0
        have he := real_norm_tail_eq_zero_of_variance_zero μ X hm hsym hK htpos hb hv0'
        change μ.real {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)}=0
        rw [Measure.real_def,he,ENNReal.toReal_zero]
      · let : IsEmpty κ := not_nonempty_iff.mp hi
        have he := real_empty_family_tail μ X t
        rw [ite_eq_right (not_le_of_gt htpos)] at he
        change μ.real {ω | t≤realMatrixOperatorNorm (∑ i, X i ω)}=0
        rw [Measure.real_def,he,ENNReal.toReal_zero]
  · intro hD
    rcases lt_or_gt_of_ne hD with hneg | hpos
    · exact (measureReal_le_one (μ:=μ)).trans (one_le_bernstein_rate_of_denominator_neg hn t hneg)
    · have hpos' : 0<realMatrixOperatorNorm (∑ i, ∫ ω, X i ω*X i ω ∂μ)+K*t/3 := by
        simpa only [D,v,pow_two] using hpos
      have hp := real_symmetric_norm_tail_bernstein_original_bound hn μ X hm hsym hmean ht hb hind hpos'
      simpa only [p,D,v,pow_two,neg_div] using hp

end NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization

end
