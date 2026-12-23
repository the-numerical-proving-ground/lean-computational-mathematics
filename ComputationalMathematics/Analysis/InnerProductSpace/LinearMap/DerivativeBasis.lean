/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Operator derivatives from complete finite basis data

A derivative of a finite-dimensional continuous operator family is determined by its derivatives on a complete basis. The basis construction and the actual linear-map-to-continuous-linear-map equivalence identify the whole operator space with its finite family of basis images. Thus coordinate derivatives establish an operator-norm derivative without restricting the operator to a few test vectors.
-/

set_option autoImplicit false
noncomputable section
namespace NumStability
variable {𝕜 ι V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype ι] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- Derivatives on every vector of a complete finite basis give the full operator derivative. -/
theorem hasDerivAt_clm_of_basis (b : Module.Basis ι 𝕜 V)
    {F : 𝕜 → V →L[𝕜] V} {D : V →L[𝕜] V} {t : 𝕜}
    (h : ∀ i, HasDerivAt (fun z => F z (b i)) (D (b i)) t) :
    HasDerivAt F D t := by
  classical
  let e : (ι → V) ≃L[𝕜] (V →L[𝕜] V) :=
    ((b.constr 𝕜).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have he (T : V →L[𝕜] V) : e (fun i => T (b i)) = T := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change ((b.constr 𝕜) (fun i => T (b i))) (b i) = T (b i)
    exact b.constr_basis 𝕜 (fun i => T (b i)) i
  have hp : HasFDerivAt (fun z i => F z (b i))
      (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.toSpanSingleton 𝕜 (D (b i)))) t :=
    hasFDerivAt_pi.mpr (fun i => (h i).hasFDerivAt)
  have hd := ((e.toContinuousLinearMap.hasFDerivAt).comp t hp).hasDerivAt
  change HasDerivAt (fun z => e (fun i => F z (b i)))
    (e ((ContinuousLinearMap.pi (fun i => ContinuousLinearMap.toSpanSingleton 𝕜 (D (b i)))) 1)) t at hd
  have hpi : (ContinuousLinearMap.pi
      (fun i => ContinuousLinearMap.toSpanSingleton 𝕜 (D (b i)))) 1 = (fun i => D (b i)) := by
    ext i
    simp
  rw [hpi] at hd
  simpa only [he] using hd

end NumStability
