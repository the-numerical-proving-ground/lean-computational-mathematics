import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeat
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Fixed vectors of the actual resolvent heat calculus

A genuine nonzero fixed vector puts one in the actual real
spectrum. Real polynomial approximation on that compact spectrum proves the
actual CFC evaluation identity at the vector, including the zero-vector case.
The explicit heat multiplier equals one at spectral parameter one, so the
actual heat fixes every actual resolvent fixed vector. Hermitian symmetry then
preserves the scalar pairing with that vector. No constant-fixing, mean,
positivity-preserving or Markov profile is supplied.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ComplexConjugate

namespace NumStability.Analysis.InnerProductSpace.DirichletCFCFixedVector

open DirichletCFCHeat DirichletHeatMultiplier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nonzero fixed vector makes the actual scalar-one resolvent noninvertible. -/
theorem one_mem_spectrum_of_fixed (R : H →L[ℂ] H) (v : H) (hv : v ≠ 0)
    (hRv : R v = v) : (1 : ℝ) ∈ spectrum ℝ R := by
  by_contra hn
  have hu : IsUnit ((1 : H →L[ℂ] H) - R) := by
    simpa only [map_one] using (spectrum.notMem_iff.mp hn)
  have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  have hz : ((1 : H →L[ℂ] H) - R) v = ((1 : H →L[ℂ] H) - R) 0 := by
    rw [map_zero, sub_apply, one_apply_eq_self,
      hRv, sub_self]
  exact hv (hi hz)

/-- The genuine CFC homomorphism acts on a fixed vector by actual point evaluation. -/
theorem cfcHom_apply_fixed_vector (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (v : H) (hRv : R v = v) (hOne : (1 : ℝ) ∈ spectrum ℝ R)
    (F : C(spectrum ℝ R, ℝ)) :
    cfcHom hR F v = (F ⟨1, hOne⟩ : ℂ) • v := by
  let : Module ℝ (H →L[ℂ] H) := Algebra.toModule
  let q : spectrum ℝ R := ⟨1, hOne⟩
  change cfcHom hR F v = (F q : ℂ) • v
  induction F using ContinuousMap.induction_on_of_compact with
  | const r =>
    change (cfcHom hR (algebraMap ℝ C(spectrum ℝ R, ℝ) r)) v = (r : ℂ) • v
    rw [AlgHomClass.commutes]
    change (r : ℂ) • v = (r : ℂ) • v
    rfl
  | id =>
    rw [cfcHom_id hR, hRv]
    change v = (1 : ℂ) • v
    exact (one_smul ℂ v).symm
  | star_id =>
    rw [map_star, cfcHom_id hR, hR.star_eq, hRv]
    simp only [ContinuousMap.star_apply, ContinuousMap.restrict_apply,
      ContinuousMap.id_apply, q, star_one, Complex.ofReal_one, one_smul]
  | add f g hf hg =>
    have he : cfcHom hR (f + g) = cfcHom hR f + cfcHom hR g :=
      (cfcHom hR).toRingHom.map_add f g
    rw [he, add_apply, hf, hg]
    change (f q : ℂ) • v + (g q : ℂ) • v = ((f q + g q : ℝ) : ℂ) • v
    rw [Complex.ofReal_add, add_smul]
  | mul f g hf hg =>
    have he : cfcHom hR (f * g) = cfcHom hR f * cfcHom hR g :=
      (cfcHom hR).toRingHom.map_mul f g
    rw [he, mul_apply_eq_comp, hg, map_smul, hf, smul_smul]
    change ((g q : ℂ) * (f q : ℂ)) • v = ((f q * g q : ℝ) : ℂ) • v
    rw [Complex.ofReal_mul, mul_comm (g q : ℂ) (f q : ℂ)]
  | frequently f hf =>
    have hleft : Continuous (fun F : C(spectrum ℝ R, ℝ) => cfcHom hR F v) :=
      (ContinuousLinearMap.apply ℂ H v).continuous.comp (cfcHom_continuous hR)
    have hright : Continuous (fun F : C(spectrum ℝ R, ℝ) => (F q : ℂ) • v) :=
      (Complex.continuous_ofReal.comp (ContinuousMap.evalCLM ℝ q).continuous).smul
        continuous_const
    have hc := isClosed_eq hleft hright
    have hm : f ∈ closure {F : C(spectrum ℝ R, ℝ) | cfcHom hR F v = (F q : ℂ) • v} :=
      mem_closure_iff_frequently.mpr hf
    rw [hc.closure_eq] at hm
    exact hm

/-- True self-adjointness and actual continuity give CFC evaluation, without an eigenvector oracle. -/
theorem cfc_apply_fixed_vector (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (v : H) (hRv : R v = v) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ R)) : cfc f R v = (f 1 : ℂ) • v := by
  by_cases hv : v = 0
  · rw [hv, map_zero, smul_zero]
  · have hOne := one_mem_spectrum_of_fixed R v hv hRv
    rw [cfc_apply f R hR hf]
    exact cfcHom_apply_fixed_vector R hR v hRv hOne ⟨_, hf.domRestrict⟩

/-- The actual nonnegative-time heat fixes every actual resolvent fixed vector. -/
theorem heat_fixed_vector (R : H →L[ℂ] H) (hR : R.IsPositive)
    (v : H) (hRv : R v = v) {t : ℝ} (ht : 0 ≤ t) : heat R t v = v := by
  have h := cfc_apply_fixed_vector R hR.isSelfAdjoint v hRv (multiplier t)
    (multiplier_continuous t).continuousOn
  simpa only [multiplier_one ht, Complex.ofReal_one, one_smul] using! h

/-- Hermitian heat preserves the actual scalar pairing with a proved fixed vector. -/
theorem inner_heat_eq_inner_of_fixed (R : H →L[ℂ] H) (hR : R.IsPositive)
    (v : H) (hRv : R v = v) {t : ℝ} (ht : 0 ≤ t) (u : H) :
    inner ℂ v (heat R t u) = inner ℂ v u := by
  have hs : (heat R t).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (heat_isSelfAdjoint R t)
  calc
    inner ℂ v (heat R t u) = inner ℂ (heat R t v) u := (hs v u).symm
    _ = inner ℂ v u := by rw [heat_fixed_vector R hR v hRv ht]


end NumStability.Analysis.InnerProductSpace.DirichletCFCFixedVector
