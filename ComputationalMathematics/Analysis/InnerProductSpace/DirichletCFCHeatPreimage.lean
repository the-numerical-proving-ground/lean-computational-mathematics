import ComputationalMathematics.Analysis.InnerProductSpace.DirichletHeatInversePowers
import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCHeat

/-!
# Actual positive-time heat factors through the actual resolvent

The genuine continuous inverse-power
multiplier at k=1 defines an actual CFC preimage operator. Its proved literal
scalar cancellation, including spectral zero, gives heat(R,t)=R*Q_t for every
positive time. Thus every positive-time heat value belongs to the actual
resolvent range, with a constructed preimage. No range, regularity, inverse
or smoothing profile is assumed. Only the ordinary positive operator input
needed by real-function CFC on the existing complex Hilbert algebra is used.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace NumStability.Analysis.InnerProductSpace.DirichletCFCHeatPreimage

open DirichletHeatMultiplier DirichletHeatInversePowers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual CFC preimage, formed from the already constructed inverse-power multiplier. -/
def preimageOperator (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  cfc (inversePowerMultiplier 1 t) R

/-- Actual global scalar continuity identifies the genuine CFC branch. -/
theorem preimageOperator_eq_cfcHom (R : H →L[ℂ] H) (hR : R.IsPositive)
    {t : ℝ} (ht : 0 < t) :
    preimageOperator R t = cfcHom (R := ℝ) hR.isSelfAdjoint
      ⟨fun r : spectrum ℝ R => inversePowerMultiplier 1 t r,
        (contDiff_inversePowerMultiplier 1 ht).continuous.continuousOn.domRestrict⟩ :=
  cfc_apply (inversePowerMultiplier 1 t) R hR.isSelfAdjoint
    (contDiff_inversePowerMultiplier 1 ht).continuous.continuousOn

/-- Genuine scalar cancellation proves the actual operator range factorization. -/
theorem heat_eq_resolvent_mul_preimageOperator (R : H →L[ℂ] H)
    (hR : R.IsPositive) {t : ℝ} (ht : 0 < t) :
    DirichletCFCHeat.heat R t = R * preimageOperator R t := by
  have hf : (fun r : ℝ => r * inversePowerMultiplier 1 t r) = multiplier t := by
    funext r
    simpa only [pow_one] using pow_mul_inversePowerMultiplier 1 ht r
  calc
    DirichletCFCHeat.heat R t = cfc (multiplier t) R := rfl
    _ = cfc (fun r : ℝ => r * inversePowerMultiplier 1 t r) R :=
      congrArg (fun f : ℝ → ℝ => cfc f R) hf.symm
    _ = cfc (fun r : ℝ => r) R * cfc (inversePowerMultiplier 1 t) R :=
      cfc_mul (fun r : ℝ => r) (inversePowerMultiplier 1 t) R
        continuous_id.continuousOn (contDiff_inversePowerMultiplier 1 ht).continuous.continuousOn
    _ = R * preimageOperator R t := by
      rw [cfc_id' ℝ R hR.isSelfAdjoint]
      rfl

/-- Every genuine positive-time heat value has an explicitly constructed resolvent preimage. -/
theorem heat_apply_mem_range (R : H →L[ℂ] H) (hR : R.IsPositive)
    {t : ℝ} (ht : 0 < t) (v : H) : DirichletCFCHeat.heat R t v ∈ Set.range R := by
  refine ⟨preimageOperator R t v, ?_⟩
  exact congrArg (fun A : H →L[ℂ] H => A v)
    (heat_eq_resolvent_mul_preimageOperator R hR ht).symm

end NumStability.Analysis.InnerProductSpace.DirichletCFCHeatPreimage
