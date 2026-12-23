/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductCore
import ComputationalMathematics.Analysis.TensorProduct.AdditiveMap
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.DerivativeBasis
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating the tensor power at the identity

The actual product Hilbert norm makes the canonical tensor product a continuous multilinear map. Its derivative along simultaneous factor perturbations is the sum of the single-slot actions. A complete finite tensor basis then identifies that derivative with a derivative of the whole continuous operator in its operator norm.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PiTensorProduct
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
private local instance : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : ι => H)) := productNormedAddCommGroup
private local instance : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : ι => H)) := productSeminormedAddCommGroup
private local instance : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : ι => H)) := productInnerProductSpace
private local instance : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : ι => H)) := productNormedSpace
private local instance : FiniteDimensional ℂ (PiTensorProduct ℂ (fun _ : ι => H)) :=
  NumStability.FiniteCoreOperators.tensorFiniteDimensional

omit [DecidableEq ι] in
set_option backward.isDefEq.respectTransparency false in
/-- The prescribed Hilbert norm of a pure tensor is the exact product of the factor norms. -/
theorem norm_tprod_productHilbert (x : ι → H) : ‖tprod ℂ x‖ = ∏ i, ‖x i‖ := by
  have hc : ((‖tprod ℂ x‖ : ℝ) : ℂ) ^ 2 = (((∏ i,‖x i‖) : ℝ) : ℂ) ^ 2 := by
    simpa only [inner_self_eq_norm_sq_to_K,Complex.ofReal_prod,Finset.prod_pow] using! inner_tprod x x
  have hs : ‖tprod ℂ x‖ ^ 2 = (∏ i,‖x i‖) ^ 2 := by exact_mod_cast hc
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).mp hs

set_option backward.isDefEq.respectTransparency false in
/-- The canonical tensor product as a continuous multilinear map in its product Hilbert structure. -/
def productTprod : ContinuousMultilinearMap ℂ (fun _ : ι => H)
    (PiTensorProduct ℂ (fun _ : ι => H)) :=
  (tprod ℂ).mkContinuous 1 (fun x => by simpa only [one_mul] using (norm_tprod_productHilbert x).le)

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneously perturbing every pure factor has the actual additive tensor derivative. -/
theorem hasDerivAt_tensorPower_apply_tprod (A : H →ₗ[ℂ] H) (x : ι → H) :
    HasDerivAt (fun t : ℂ => map (fun _ : ι => LinearMap.id + t • A) (tprod ℂ x))
      (additiveMap A (tprod ℂ x)) 0 := by
  let g : ℂ → ι → H := fun t i => x i + t • A (x i)
  have hg : HasFDerivAt g
      (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.toSpanSingleton ℂ (A (x i)))) 0 := by
    apply hasFDerivAt_pi.mpr
    intro i
    simpa only [id_eq,one_smul] using
      (((hasDerivAt_id (0 : ℂ)).smul_const (A (x i))).const_add (x i)).hasFDerivAt
  have hd := ((productTprod (ι := ι) (H := H)).hasFDerivAt (g 0)).comp 0 hg
  have h := hd.hasDerivAt
  simpa only [productTprod,MultilinearMap.coe_mkContinuous,Function.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.linearDeriv_apply,
    ContinuousLinearMap.pi_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul,
    g,zero_smul,add_zero,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    map_tprod,additiveMap_tprod] using! h

set_option backward.isDefEq.respectTransparency false in
/-- The whole operator-valued tensor power has the additive map as its complex derivative at zero. -/
theorem hasDerivAt_tensorPower_identity (A : H →ₗ[ℂ] H) :
    HasDerivAt
      (fun t : ℂ => (map (fun _ : ι => LinearMap.id + t • A)).toContinuousLinearMap)
      (additiveMap (ι := ι) A).toContinuousLinearMap 0 := by
  let q := stdOrthonormalBasis ℂ H
  let b := Basis.piTensorProduct (fun _ : ι => q.toBasis)
  apply NumStability.hasDerivAt_clm_of_basis b
  intro p
  change HasDerivAt (fun t : ℂ => map (fun _ : ι => LinearMap.id + t • A) (b p))
    (additiveMap A (b p)) 0
  dsimp only [b]
  rw [Basis.piTensorProduct_apply]
  exact hasDerivAt_tensorPower_apply_tprod A (fun i => q.toBasis (p i))

end PiTensorProduct
