import ComputationalMathematics.MeasureTheory.Function.L2ComplexOperator
import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeat
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Real invariance of the actual complex L2 functional calculus

The included real L2 space is exactly the zero imaginary-part
subspace and is closed in the original complex L2 norm. Real-scalar polynomial
operations preserve it. The actual compact-spectrum Stone-Weierstrass induction,
together with closedness of this operator property, proves preservation by the
genuine real CFC homomorphism of a self-adjoint generator. Actual complexification
discharges the generator preservation premise. The resulting heat therefore
restricts to a real bounded operator on the existing real L2 space. This is real
invariance, not pointwise positivity preservation, and no Markov law is assumed.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate

namespace NumStability.MeasureTheory.Function.L2CFCRealInvariance

open NumStability.Analysis.InnerProductSpace.DirichletCFCHeat

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The literal closed real subspace of the original complex L2 space. -/
def includedReal : Submodule ℝ (Lp ℂ 2 μ) := (L2ComplexCoordinates.imaginaryPart μ).ker

/-- A zero imaginary coordinate gives the actual included real representative. -/
theorem ofReal_realPart_of_imaginaryPart_eq_zero (f : Lp ℂ 2 μ)
    (hf : L2ComplexCoordinates.imaginaryPart μ f = 0) :
    L2ComplexCoordinates.ofReal μ (L2ComplexCoordinates.realPart μ f) = f := by
  have h := L2ComplexCoordinates.reconstruction μ f
  rw [hf, map_zero, smul_zero, add_zero] at h
  exact h

/-- The subspace is exactly the range of the genuine real inclusion. -/
theorem includedReal_eq_range :
    (includedReal μ : Set (Lp ℂ 2 μ)) = Set.range (L2ComplexCoordinates.ofReal μ) := by
  ext f
  constructor
  · intro hf
    exact ⟨L2ComplexCoordinates.realPart μ f,
      ofReal_realPart_of_imaginaryPart_eq_zero μ f hf⟩
  · rintro ⟨f, rfl⟩
    exact L2ComplexCoordinates.imaginaryPart_ofReal μ f

/-- Continuity of the actual imaginary-part map proves closedness. -/
theorem includedReal_isClosed : IsClosed (includedReal μ : Set (Lp ℂ 2 μ)) :=
  isClosed_eq (L2ComplexCoordinates.imaginaryPart μ).continuous continuous_const

/-- An actual complex operator preserves the included real data. -/
def PreservesReal (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ f : Lp ℝ 2 μ, L2ComplexCoordinates.imaginaryPart μ
    (T (L2ComplexCoordinates.ofReal μ f)) = 0

private theorem real_smul_eq_complex_smul (r : ℝ) (f : Lp ℂ 2 μ) :
    r • f = (r : ℂ) • f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul r f, Lp.coeFn_smul (r : ℂ) f] with a hr hc
  rw [hr, hc]
  rfl

private theorem operator_map_real_smul (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (r : ℝ) (f : Lp ℂ 2 μ) : T (r • f) = r • T f := by
  rw [real_smul_eq_complex_smul, map_smul, ← real_smul_eq_complex_smul]

private theorem preservesReal_zero : PreservesReal μ (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  intro f
  rw [zero_apply, map_zero]

private theorem preservesReal_algebraMap (r : ℝ) :
    PreservesReal μ (algebraMap ℝ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) r) := by
  intro f
  have he : (algebraMap ℝ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) r)
      (L2ComplexCoordinates.ofReal μ f) =
      (r : ℂ) • L2ComplexCoordinates.ofReal μ f := by
    change r • L2ComplexCoordinates.ofReal μ f =
      (r : ℂ) • L2ComplexCoordinates.ofReal μ f
    exact real_smul_eq_complex_smul μ r (L2ComplexCoordinates.ofReal μ f)
  rw [he, ← real_smul_eq_complex_smul, map_smul,
    L2ComplexCoordinates.imaginaryPart_ofReal, smul_zero]

private theorem preservesReal_add (S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hS : PreservesReal μ S) (hT : PreservesReal μ T) : PreservesReal μ (S + T) := by
  intro f
  rw [add_apply, map_add, hS f, hT f, add_zero]

private theorem preservesReal_mul (S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hS : PreservesReal μ S) (hT : PreservesReal μ T) : PreservesReal μ (S * T) := by
  intro f
  change L2ComplexCoordinates.imaginaryPart μ (S (T (L2ComplexCoordinates.ofReal μ f))) = 0
  rw [← ofReal_realPart_of_imaginaryPart_eq_zero μ
    (T (L2ComplexCoordinates.ofReal μ f)) (hT f)]
  exact hS _

/-- Preservation is closed in the actual complex operator norm. -/
theorem isClosed_preservesReal :
    IsClosed {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | PreservesReal μ T} := by
  have he : {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | PreservesReal μ T} =
      ⋂ f : Lp ℝ 2 μ, {T | L2ComplexCoordinates.imaginaryPart μ
        (T (L2ComplexCoordinates.ofReal μ f)) = 0} := by
    ext T
    simp only [PreservesReal, mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  apply isClosed_iInter
  intro f
  exact isClosed_eq ((L2ComplexCoordinates.imaginaryPart μ).continuous.comp
    (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) (L2ComplexCoordinates.ofReal μ f)).continuous)
    continuous_const

set_option backward.isDefEq.respectTransparency false in
/-- Real compact-spectrum polynomial approximation proves true CFC-hom preservation. -/
theorem cfcHom_preservesReal (R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hR : IsSelfAdjoint R) (hReal : PreservesReal μ R)
    (F : C(spectrum ℝ R, ℝ)) : PreservesReal μ (cfcHom hR F) := by
  let : Module ℝ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := Algebra.toModule
  induction F using ContinuousMap.induction_on_of_compact with
  | const r =>
    change PreservesReal μ (cfcHom hR
      (algebraMap ℝ C(spectrum ℝ R, ℝ) r))
    rw [AlgHomClass.commutes]
    exact preservesReal_algebraMap μ r
  | id => rwa [cfcHom_id hR]
  | star_id =>
    rw [map_star, cfcHom_id hR, hR.star_eq]
    exact hReal
  | add f g hf hg =>
    have he : (cfcHom hR) (f + g) = (cfcHom hR) f + (cfcHom hR) g :=
      (cfcHom hR).toRingHom.map_add f g
    rw [he]
    exact preservesReal_add μ _ _ hf hg
  | mul f g hf hg =>
    rw [map_mul]
    exact preservesReal_mul μ _ _ hf hg
  | frequently f hf =>
    change cfcHom hR f ∈ {T | PreservesReal μ T}
    rw [← (isClosed_preservesReal μ).closure_eq]
    exact mem_closure_of_frequently_of_tendsto hf ((cfcHom_continuous hR).tendsto f)

set_option backward.isDefEq.respectTransparency false in
/-- Every real-function CFC value preserves the same real subspace. -/
theorem cfc_preservesReal (R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hR : IsSelfAdjoint R) (hReal : PreservesReal μ R) (f : ℝ → ℝ) :
    PreservesReal μ (cfc f R) := by
  by_cases hf : ContinuousOn f (spectrum ℝ R)
  · rw [cfc_apply f R hR hf]
    exact cfcHom_preservesReal μ R hR hReal ⟨_, hf.domRestrict⟩
  · rw [cfc_apply_of_not_continuousOn R hf]
    exact preservesReal_zero μ

/-- The real resolvent's actual complexification discharges generator preservation. -/
theorem complexification_preservesReal (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    PreservesReal μ (L2ComplexOperator.complexification μ T) := by
  intro f
  rw [L2ComplexOperator.complexification_ofReal,
    L2ComplexCoordinates.imaginaryPart_ofReal]

/-- The literal heat value preserves included reals, with actual generator premises. -/
theorem heat_preservesReal (R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hR : R.IsPositive) (hReal : PreservesReal μ R) (t : ℝ) :
    PreservesReal μ (heat R t) :=
  cfc_preservesReal μ R hR.isSelfAdjoint hReal _

/-- The actual real coordinate restriction is a bounded real-linear operator. -/
def realRestriction (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ where
  toFun := fun f => L2ComplexCoordinates.realPart μ (T (L2ComplexCoordinates.ofReal μ f))
  map_add' := by
    intro f g
    rw [map_add, map_add, map_add]
  map_smul' := by
    intro r f
    rw [map_smul, operator_map_real_smul, map_smul, RingHom.id_apply]
  cont := (L2ComplexCoordinates.realPart μ).continuous.comp
    (T.continuous.comp (L2ComplexCoordinates.ofReal μ).continuous)

/-- On a preserving operator the restriction agrees exactly after actual real inclusion. -/
theorem ofReal_realRestriction (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : PreservesReal μ T) (f : Lp ℝ 2 μ) :
    L2ComplexCoordinates.ofReal μ (realRestriction μ T f) =
      T (L2ComplexCoordinates.ofReal μ f) :=
  ofReal_realPart_of_imaginaryPart_eq_zero μ _ (hT f)

private theorem norm_realPart_le (f : Lp ℂ 2 μ) :
    ‖L2ComplexCoordinates.realPart μ f‖ ≤ ‖f‖ := by
  have h := L2ComplexOperator.norm_sq_eq_coordinates μ f
  nlinarith [sq_nonneg ‖L2ComplexCoordinates.imaginaryPart μ f‖,
    norm_nonneg (L2ComplexCoordinates.realPart μ f), norm_nonneg f]

/-- Restriction does not increase the actual operator norm. -/
theorem norm_realRestriction_le (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ‖realRestriction μ T‖ ≤ ‖T‖ := by
  apply (realRestriction μ T).opNorm_le_bound (norm_nonneg _)
  intro f
  change ‖L2ComplexCoordinates.realPart μ (T (L2ComplexCoordinates.ofReal μ f))‖ ≤ ‖T‖ * ‖f‖
  calc
    _ ≤ ‖T (L2ComplexCoordinates.ofReal μ f)‖ := norm_realPart_le μ _
    _ ≤ ‖T‖ * ‖L2ComplexCoordinates.ofReal μ f‖ := T.le_opNorm _
    _ = _ := by rw [L2ComplexOperator.norm_ofReal]

/-- Actual heat restricted to the original real L2 space, without a real CFC instance. -/
def realHeat (R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (t : ℝ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := realRestriction μ (heat R t)

/-- The actual restriction solves the genuine inclusion-intertwining identity. -/
theorem ofReal_realHeat (R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hR : R.IsPositive) (hReal : PreservesReal μ R) (t : ℝ) (f : Lp ℝ 2 μ) :
    L2ComplexCoordinates.ofReal μ (realHeat μ R t f) =
      heat R t (L2ComplexCoordinates.ofReal μ f) :=
  ofReal_realRestriction μ _ (heat_preservesReal μ R hR hReal t) f

/-- For actual complexification, real invariance is proved rather than caller-supplied. -/
theorem ofReal_realHeat_complexification (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : T.IsPositive) (t : ℝ) (f : Lp ℝ 2 μ) :
    L2ComplexCoordinates.ofReal μ
      (realHeat μ (L2ComplexOperator.complexification μ T) t f) =
    heat (L2ComplexOperator.complexification μ T) t (L2ComplexCoordinates.ofReal μ f) :=
  ofReal_realHeat μ _ (L2ComplexOperator.complexification_isPositive μ T hT)
    (complexification_preservesReal μ T) t f


end NumStability.MeasureTheory.Function.L2CFCRealInvariance
