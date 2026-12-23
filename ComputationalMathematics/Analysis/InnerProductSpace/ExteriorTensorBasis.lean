/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorSpan
import ComputationalMathematics.Analysis.InnerProductSpace.TensorGramDeterminants
import ComputationalMathematics.Analysis.Combinatorics.StrictMonotoneTuples

/-!
# An orthonormal basis of the actual exterior tensor span

Strictly increasing tuples of vectors from an orthonormal basis give an
orthonormal basis of the span of all normalized alternating tensors. The
existing cross-Gram determinant computes their inner products, and alternating
spanning supplies the whole subspace. The explicit finite-subset equivalence
then gives its binomial dimension for every arity and factor dimension.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PiTensorProduct
variable {k : ℕ} {α H : Type*} [Fintype α] [LinearOrder α]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
private local instance : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedAddCommGroup
private local instance : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productSeminormedAddCommGroup
private local instance : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productInnerProductSpace
private local instance : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedSpace

omit [Fintype α] in
/-- Strictly increasing wedges of an orthonormal family are orthonormal in the full quotient. -/
theorem orthonormal_normalizedAlternatingTensor_strictMono (v : α → H) (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun f : {f : Fin k → α // StrictMono f} =>
      normalizedAlternatingTensor (Fin k) H (fun i => v (f.1 i))) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro f g
  have hinner := inner_normalized_alternatization_tprod_eq_det
    (fun i => v (f.1 i)) (fun i => v (g.1 i))
  change inner ℂ (normalizedAlternatingTensor (Fin k) H (fun i => v (f.1 i)))
    (normalizedAlternatingTensor (Fin k) H (fun i => v (g.1 i))) = _ at hinner
  rw [hinner]
  by_cases hfg : f = g
  · subst g
    rw [ite_eq_left rfl]
    have hm : (fun i j => inner ℂ (v (f.1 i)) (v (f.1 j))) =
        (1 : Matrix (Fin k) (Fin k) ℂ) := by
      ext i j
      rw [orthonormal_iff_ite.mp hv]
      simp only [f.2.injective.eq_iff, Matrix.one_apply]
    rw [hm, Matrix.det_one]
  · rw [ite_eq_right hfg, Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    have hne : ∃ i, f.1 (σ i) ≠ g.1 i := by
      by_contra! h
      have he : f.1 ∘ σ = g.1 := funext h
      have hr : Set.range f.1 = Set.range g.1 := by
        rw [← he, Set.range_comp, σ.range_eq_univ, Set.image_univ]
      exact hfg (Subtype.ext ((f.2.range_inj_of_wellFoundedLT g.2).mp hr))
    obtain ⟨i,hi⟩ := hne
    have hz : (∏ j, inner ℂ (v (f.1 (σ j))) (v (g.1 j))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [orthonormal_iff_ite.mp hv, ite_eq_right hi]
    rw [hz, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed increasing wedge family is an actual orthonormal basis of the full span. -/
def exteriorTensorOrthonormalBasis (b : OrthonormalBasis α ℂ H) (k : ℕ) :
    OrthonormalBasis {f : Fin k → α // StrictMono f} ℂ
      (Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H))) := by
  let S := Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H))
  let w := fun f : {f : Fin k → α // StrictMono f} =>
    normalizedAlternatingTensor (Fin k) H (fun i => b (f.1 i))
  have hm (f : {f : Fin k → α // StrictMono f}) : w f ∈ S :=
    Submodule.subset_span (Set.mem_range_self (fun i => b (f.1 i)))
  have hon := (orthonormal_normalizedAlternatingTensor_strictMono b b.orthonormal).codRestrict S hm
  have hsp : Submodule.span ℂ (Set.range (fun f => (⟨w f,hm f⟩ : S))) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff S hm).2
      (span_normalizedAlternatingTensor_eq_span_strictMono_basis b.toBasis).symm
  exact OrthonormalBasis.mk hon hsp.ge

set_option backward.isDefEq.respectTransparency false in
/-- The actual basis vector is precisely the prescribed normalized wedge, without extra factors. -/
@[simp] theorem exteriorTensorOrthonormalBasis_apply (b : OrthonormalBasis α ℂ H) (k : ℕ)
    (f : {f : Fin k → α // StrictMono f}) :
    (exteriorTensorOrthonormalBasis b k f : PiTensorProduct ℂ (fun _ : Fin k => H)) =
      normalizedAlternatingTensor (Fin k) H (fun i => b (f.1 i)) := by
  simp [exteriorTensorOrthonormalBasis, OrthonormalBasis.coe_mk]

set_option backward.isDefEq.respectTransparency false in
/-- Complex dimension of the actual full exterior span, at every arity including zero. -/
theorem finrank_span_normalizedAlternatingTensor (b : OrthonormalBasis α ℂ H) (k : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H))) =
      (Fintype.card α).choose k := by
  rw [Module.finrank_eq_card_basis (exteriorTensorOrthonormalBasis b k).toBasis]
  exact Tuple.card_strictMono_tuples α k

set_option backward.isDefEq.respectTransparency false in
/-- Above the factor dimension the actual full exterior span is the zero subspace. -/
theorem span_normalizedAlternatingTensor_eq_bot_of_card_lt
    (b : OrthonormalBasis α ℂ H) (k : ℕ) (hk : Fintype.card α < k) :
    Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H)) = ⊥ := by
  let S := Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H))
  let : Module.Finite ℂ S := Module.Finite.of_basis (exteriorTensorOrthonormalBasis b k).toBasis
  apply Submodule.finrank_eq_zero.mp
  rw [finrank_span_normalizedAlternatingTensor b k, Nat.choose_eq_zero_of_lt hk]
end PiTensorProduct
