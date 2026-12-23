/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.Presentation
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The product inner product on the free-module tensor presentation

The canonical equivalence pulls the actual tensor inner product back to the
fixed four-relation quotient. Definiteness follows from the injectivity of
that proved equivalence, independently of any supplied tensor basis. The
full finite-sum formula and uniqueness of sesquilinear extension identify the
pairing on all quotient elements. Named structures avoid imposing a competing
global norm instance on the existing quotient module.
-/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace NumStability.TensorPresentation

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- Every formal representative projects to its finite sum of elementary classes. -/
theorem project_eq_sum (E : Free 𝕜 H K) :
    project 𝕜 H K E = E.sum (fun p c => c • project 𝕜 H K (symbol 𝕜 H K p.1 p.2)) := by
  classical
  calc
    project 𝕜 H K E = project 𝕜 H K (E.sum Finsupp.single) := by rw [Finsupp.sum_single]
    _ = _ := by
      simp only [Finsupp.sum, map_sum, symbol, ← map_smul, Finsupp.smul_single_one]

/-- The product pairing on the actual quotient, bundled with its two scalar variances. -/
def productInner :
    Space 𝕜 H K →ₛₗ[starRingEnd 𝕜] Space 𝕜 H K →ₗ[𝕜] 𝕜 :=
  ((innerₛₗ 𝕜).compl₂ (canonicalEquiv 𝕜 H K).toLinearMap).comp
    (canonicalEquiv 𝕜 H K).toLinearMap

/-- Positive definiteness is transported through the proved canonical equivalence. -/
@[instance_reducible] def productInnerCore : InnerProductSpace.Core 𝕜 (Space 𝕜 H K) where
  inner := fun s t => productInner (𝕜 := 𝕜) (H := H) (K := K) s t
  conj_inner_symm := by
    intro s t
    exact inner_conj_symm (𝕜 := 𝕜) (canonicalEquiv 𝕜 H K s) (canonicalEquiv 𝕜 H K t)
  re_inner_nonneg := fun s =>
    (show 0 ≤ RCLike.re (inner 𝕜 (canonicalEquiv 𝕜 H K s) (canonicalEquiv 𝕜 H K s)) from
      inner_self_nonneg)
  add_left := by
    intro s t q
    change inner 𝕜 (canonicalEquiv 𝕜 H K (s + t)) (canonicalEquiv 𝕜 H K q) = _
    rw [map_add]
    exact _root_.inner_add_left _ _ _
  smul_left := by
    intro s t r
    change inner 𝕜 (canonicalEquiv 𝕜 H K (r • s)) (canonicalEquiv 𝕜 H K t) = _
    rw [map_smul]
    exact _root_.inner_smul_left _ _ _
  definite := by
    intro s hs
    change inner 𝕜 (canonicalEquiv 𝕜 H K s) (canonicalEquiv 𝕜 H K s) = 0 at hs
    apply (canonicalEquiv 𝕜 H K).injective
    simpa using (inner_self_eq_zero.mp hs : canonicalEquiv 𝕜 H K s = 0)

/-- The quotient norm determined by the transported definite inner product. -/
@[instance_reducible] def productNormedAddCommGroup : NormedAddCommGroup (Space 𝕜 H K) :=
  letI := productInnerCore (𝕜 := 𝕜) (H := H) (K := K)
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := 𝕜)

/-- The inner-product structure uses the existing quotient addition and scalar action. -/
@[instance_reducible] def productInnerProductSpace :
    letI := productNormedAddCommGroup (𝕜 := 𝕜) (H := H) (K := K)
    InnerProductSpace 𝕜 (Space 𝕜 H K) :=
  InnerProductSpace.ofCore (productInnerCore (𝕜 := 𝕜) (H := H) (K := K)).toCore

/-- The elementary product formula on quotient classes. -/
theorem productInner_symbol (x z : H) (y w : K) :
    productInner (project 𝕜 H K (symbol 𝕜 H K x y))
      (project 𝕜 H K (symbol 𝕜 H K z w)) = inner 𝕜 x z * inner 𝕜 y w := by
  change inner 𝕜 (canonicalEquiv 𝕜 H K _) (canonicalEquiv 𝕜 H K _) = _
  simp only [canonicalEquiv_symbol, TensorProduct.inner_tmul]

/-- Every sesquilinear form is determined on arbitrary finite representatives. -/
theorem sesquilinear_project
    (B : Space 𝕜 H K →ₛₗ[starRingEnd 𝕜] Space 𝕜 H K →ₗ[𝕜] 𝕜)
    (E D : Free 𝕜 H K) :
    B (project 𝕜 H K E) (project 𝕜 H K D) =
      E.sum (fun p c => D.sum (fun q d =>
        star c * d * B (project 𝕜 H K (symbol 𝕜 H K p.1 p.2))
          (project 𝕜 H K (symbol 𝕜 H K q.1 q.2)))) := by
  classical
  rw [project_eq_sum E, project_eq_sum D]
  simp only [Finsupp.sum, map_sum, map_smulₛₗ, LinearMap.sum_apply,
    LinearMap.smul_apply, starRingEnd_apply, smul_eq_mul]
  simp only [Finset.mul_sum, RingHom.id_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  ac_rfl

/-- The full double finite-sum formula, with conjugation precisely in the first coefficient. -/
theorem productInner_project (E D : Free 𝕜 H K) :
    productInner (project 𝕜 H K E) (project 𝕜 H K D) =
      E.sum (fun p c => D.sum (fun q d =>
        star c * d * inner 𝕜 p.1 q.1 * inner 𝕜 p.2 q.2)) := by
  rw [sesquilinear_project]
  simp only [productInner_symbol, mul_assoc]

/-- The elementary product rule uniquely determines the sesquilinear extension on the quotient. -/
theorem productInner_unique
    (B : Space 𝕜 H K →ₛₗ[starRingEnd 𝕜] Space 𝕜 H K →ₗ[𝕜] 𝕜)
    (hB : ∀ (x z : H) (y w : K),
      B (project 𝕜 H K (symbol 𝕜 H K x y)) (project 𝕜 H K (symbol 𝕜 H K z w)) =
        inner 𝕜 x z * inner 𝕜 y w) : B = productInner := by
  apply LinearMap.ext
  intro s
  apply LinearMap.ext
  intro t
  obtain ⟨E, rfl⟩ := (relationSpan 𝕜 H K).mkQ_surjective s
  obtain ⟨D, rfl⟩ := (relationSpan 𝕜 H K).mkQ_surjective t
  change B (project 𝕜 H K E) (project 𝕜 H K D) =
    productInner (project 𝕜 H K E) (project 𝕜 H K D)
  rw [sesquilinear_project, productInner_project]
  simp only [hB, mul_assoc]

section NamedStructures

/-- Additive group with the norm induced by the tensor product pairing. -/
local instance : NormedAddCommGroup (Space 𝕜 H K) := productNormedAddCommGroup
/-- Inner product on tensors obtained by multiplying the factor inner products. -/
local instance : InnerProductSpace 𝕜 (Space 𝕜 H K) := productInnerProductSpace

/-- The same canonical quotient equivalence is an isometry for the constructed pairing. -/
def canonicalIsometryEquiv : Space 𝕜 H K ≃ₗᵢ[𝕜] H ⊗[𝕜] K :=
  { canonicalEquiv 𝕜 H K with
    norm_map' := by intro s; simp only [@norm_eq_sqrt_re_inner 𝕜]; rfl }

/-- Transfer the complete tensor orthonormal basis to the actual quotient. -/
def productOrthonormalBasis {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι 𝕜 H) (f : OrthonormalBasis κ 𝕜 K) :
    OrthonormalBasis (ι × κ) 𝕜 (Space 𝕜 H K) :=
  (e.tensorProduct f).map canonicalIsometryEquiv.symm

@[simp]
theorem productOrthonormalBasis_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι 𝕜 H) (f : OrthonormalBasis κ 𝕜 K) (i : ι) (j : κ) :
    productOrthonormalBasis e f (i, j) =
      project 𝕜 H K (symbol 𝕜 H K (e i) (f j)) := by
  change (canonicalEquiv 𝕜 H K).symm (e.tensorProduct f (i, j)) = _
  rw [OrthonormalBasis.tensorProduct_apply]
  exact canonicalEquiv_symm_tmul 𝕜 H K (e i) (f j)

end NamedStructures

/-- Finite-dimensionality is inherited through the actual canonical quotient equivalence. -/
theorem finiteDimensional_space [FiniteDimensional 𝕜 H] [FiniteDimensional 𝕜 K] :
    FiniteDimensional 𝕜 (Space 𝕜 H K) :=
  FiniteDimensional.of_injective (canonicalEquiv 𝕜 H K).toLinearMap
    (canonicalEquiv 𝕜 H K).injective

/-- Complex or real dimension of the explicit quotient, through its canonical equivalence. -/
theorem finrank_space :
    Module.finrank 𝕜 (Space 𝕜 H K) = Module.finrank 𝕜 H * Module.finrank 𝕜 K := by
  rw [(canonicalEquiv 𝕜 H K).finrank_eq, Module.finrank_tensorProduct]

end NumStability.TensorPresentation
