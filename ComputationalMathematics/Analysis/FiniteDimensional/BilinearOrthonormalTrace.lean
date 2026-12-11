import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Traces and orthonormal frames of a symmetric positive definite bilinear form

On a finite-dimensional real vector space, a symmetric positive definite bilinear form `B`
has a `B`-orthonormal family of `dim V` vectors, and any such family computes the trace of
an endomorphism `L` as `Σᵢ B(L eᵢ, eᵢ)`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace NumStability.Analysis.FiniteDimensional

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A `B`-orthonormal family of `dim V` vectors computes traces. -/
theorem trace_eq_sum_of_orthonormal (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (e : Fin (Module.finrank ℝ V) → V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (L : V →ₗ[ℝ] V) : LinearMap.trace ℝ V L = ∑ i, B (L (e i)) (e i) := by
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg (fun w => B w (e j)) hc
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero,
      LinearMap.zero_apply] at h
    exact h
  let b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V :=
    Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge
  have hb : ∀ i, b i = e i := fun i => by simp [b]
  have hrepr : ∀ w i, b.repr w i = B w (e i) := by
    intro w i
    conv_rhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, he, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr, hb]

/-- A symmetric positive definite bilinear form has an orthonormal basis. -/
theorem exists_orthonormal (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ e : Fin (Module.finrank ℝ V) → V, ∀ i j, B (e i) (e j) = if i = j then 1 else 0 := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    (LinearMap.isSymm_def.mpr fun x y => by simpa using hsym x y)
  have hvpos : ∀ i, 0 < B (v i) (v i) := fun i => hpos _ (v.ne_zero i)
  refine ⟨fun i => (Real.sqrt (B (v i) (v i)))⁻¹ • v i, fun i j => ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hvpos i).le,
      inv_mul_cancel₀ (hvpos i).ne']
  · rw [ite_eq_right hij, hv hij, mul_zero, mul_zero]

end NumStability.Analysis.FiniteDimensional
