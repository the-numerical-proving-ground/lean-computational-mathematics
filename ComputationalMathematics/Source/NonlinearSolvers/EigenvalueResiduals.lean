/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Algorithms.DotProduct
import ComputationalMathematics.Source.NonlinearSolvers.Newton
import Mathlib.LinearAlgebra.Eigenspace.Zero

namespace NumStability

open scoped BigOperators

/-! # Eigenproblem specialization closure

This module supplies the concrete bridges: the
displayed bordered Jacobian and its exact Taylor identity, a source-domain
simple-eigenpair certificate implying bordered-Jacobian nonsingularity, and a
literal rounded residual evaluator satisfying the printed `ψ` budget in the
infinity norm. It also records a formal counterexample to the source's
unqualified coefficient `2 ‖A‖`, which is zero for `A=0` even though the
Jacobian varies with `λ`.
-/

section EigenRoundedResidual

variable {n : ℕ}

noncomputable def EigenResidualDotLeft
    (A : Fin n → Fin n → ℝ) (lambda : ℝ) (i : Fin n) : Fin (n + 1) → ℝ :=
  Fin.lastCases (-lambda) (fun j => A i j)

noncomputable def EigenResidualDotRight
    (x : Fin n → ℝ) (i : Fin n) : Fin (n + 1) → ℝ :=
  Fin.lastCases (x i) x

noncomputable def eigenRoundedResidual
    (fp : FPModel) (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i => fl_dotProduct fp (n + 1)
      (EigenResidualDotLeft A lambda i)
      (EigenResidualDotRight x i),
    fp.fl_sub (x s) 1)

theorem EigenResidualDot_exact
    (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (lambda : ℝ) (i : Fin n) :
    (∑ k : Fin (n + 1),
      EigenResidualDotLeft A lambda i k *
        EigenResidualDotRight x i k) =
      (∑ j : Fin n, A i j * x j) - lambda * x i := by
  rw [Fin.sum_univ_castSucc]
  simp [EigenResidualDotLeft, EigenResidualDotRight]
  ring

theorem EigenResidualDot_abs_sum
    (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (lambda : ℝ) (i : Fin n) :
    (∑ k : Fin (n + 1),
      |EigenResidualDotLeft A lambda i k| *
        |EigenResidualDotRight x i k|) =
      (∑ j : Fin n, |A i j| * |x j|) + |lambda| * |x i| := by
  rw [Fin.sum_univ_castSucc]
  simp [EigenResidualDotLeft, EigenResidualDotRight]

theorem EigenResidualDot_abs_sum_le
    (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (lambda : ℝ) (i : Fin n) :
    (∑ k : Fin (n + 1),
      |EigenResidualDotLeft A lambda i k| *
        |EigenResidualDotRight x i k|) ≤
      (infNorm A + |lambda|) * infNormVec x := by
  rw [EigenResidualDot_abs_sum]
  have hx : 0 ≤ infNormVec x := infNormVec_nonneg x
  have hrow : ∑ j : Fin n, |A i j| ≤ infNorm A := row_sum_le_infNorm A i
  have hsum : (∑ j : Fin n, |A i j| * |x j|) ≤
      (∑ j : Fin n, |A i j|) * infNormVec x := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (abs_le_infNormVec x j) (abs_nonneg _)
  have hsum' : (∑ j : Fin n, |A i j| * |x j|) ≤
      infNorm A * infNormVec x :=
    hsum.trans (mul_le_mul_of_nonneg_right hrow hx)
  have hlast : |lambda| * |x i| ≤ |lambda| * infNormVec x :=
    mul_le_mul_of_nonneg_left (abs_le_infNormVec x i) (abs_nonneg _)
  calc
    (∑ j : Fin n, |A i j| * |x j|) + |lambda| * |x i| ≤
        infNorm A * infNormVec x + |lambda| * infNormVec x :=
      add_le_add hsum' hlast
    _ = (infNorm A + |lambda|) * infNormVec x := by ring

theorem EigenRoundedResidual_first_error
    (fp : FPModel) (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ)
    (hgamma : gammaValid fp (n + 1)) (i : Fin n) :
    |(eigenRoundedResidual fp A s x lambda).1 i -
        (EigenResidual A s x lambda).1 i| ≤
      gamma fp (n + 1) *
        (infNorm A + |lambda|) * infNormVec x := by
  have hdot := dotProduct_error_bound fp (n + 1)
    (EigenResidualDotLeft A lambda i)
    (EigenResidualDotRight x i) hgamma
  rw [EigenResidualDot_exact] at hdot
  have hsum := EigenResidualDot_abs_sum_le A x lambda i
  have hgamma0 : 0 ≤ gamma fp (n + 1) := gamma_nonneg fp hgamma
  calc
    |(eigenRoundedResidual fp A s x lambda).1 i -
        (EigenResidual A s x lambda).1 i| =
      |fl_dotProduct fp (n + 1)
          (EigenResidualDotLeft A lambda i)
          (EigenResidualDotRight x i) -
        ((∑ j : Fin n, A i j * x j) - lambda * x i)| := by
          rfl
    _ ≤ gamma fp (n + 1) *
        (∑ k : Fin (n + 1),
          |EigenResidualDotLeft A lambda i k| *
            |EigenResidualDotRight x i k|) := hdot
    _ ≤ gamma fp (n + 1) *
        ((infNorm A + |lambda|) * infNormVec x) :=
      mul_le_mul_of_nonneg_left hsum hgamma0
    _ = gamma fp (n + 1) *
        (infNorm A + |lambda|) * infNormVec x := by ring

theorem EigenRoundedResidual_last_error
    (fp : FPModel) (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ) :
    |(eigenRoundedResidual fp A s x lambda).2 -
        (EigenResidual A s x lambda).2| ≤
      fp.u * |(EigenResidual A s x lambda).2| := by
  obtain ⟨delta, hdelta, hfl⟩ := fp.model_sub (x s) 1
  rw [show (eigenRoundedResidual fp A s x lambda).2 =
      fp.fl_sub (x s) 1 by rfl,
    show (EigenResidual A s x lambda).2 = x s - 1 by rfl,
    hfl]
  calc
    |(x s - 1) * (1 + delta) - (x s - 1)| =
        |x s - 1| * |delta| := by rw [show (x s - 1) * (1 + delta) -
          (x s - 1) = (x s - 1) * delta by ring, abs_mul]
    _ ≤ |x s - 1| * fp.u :=
      mul_le_mul_of_nonneg_left hdelta (abs_nonneg _)
    _ = fp.u * |x s - 1| := by ring

noncomputable def EigenResidualInfNorm
    (r : (Fin n → ℝ) × ℝ) : ℝ :=
  max (infNormVec r.1) |r.2|

theorem EigenResidualInfNorm_nonneg
    (r : (Fin n → ℝ) × ℝ) :
    0 ≤ EigenResidualInfNorm r := by
  exact le_max_of_le_left (infNormVec_nonneg r.1)

theorem EigenRoundedResidual_error_bound
    (fp : FPModel) (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ)
    (hgamma : gammaValid fp (n + 1)) :
    EigenResidualInfNorm
        ((eigenRoundedResidual fp A s x lambda).1 -
            (EigenResidual A s x lambda).1,
          (eigenRoundedResidual fp A s x lambda).2 -
            (EigenResidual A s x lambda).2) ≤
      fp.u * EigenResidualInfNorm
          (EigenResidual A s x lambda) +
        gamma fp (n + 1) *
          (infNorm A + |lambda|) * infNormVec x := by
  let psi := gamma fp (n + 1) * (infNorm A + |lambda|) * infNormVec x
  let Fnorm := EigenResidualInfNorm (EigenResidual A s x lambda)
  have hpsi : 0 ≤ psi := by
    dsimp [psi]
    exact mul_nonneg
      (mul_nonneg (gamma_nonneg fp hgamma)
        (add_nonneg (infNorm_nonneg A) (abs_nonneg lambda)))
      (infNormVec_nonneg x)
  have hF : 0 ≤ Fnorm := by
    exact EigenResidualInfNorm_nonneg _
  have hu : 0 ≤ fp.u := fp.u_nonneg
  have hfirstPoint : ∀ i : Fin n,
      |((eigenRoundedResidual fp A s x lambda).1 -
          (EigenResidual A s x lambda).1) i| ≤ psi := by
    intro i
    simpa [Pi.sub_apply, psi] using
      EigenRoundedResidual_first_error fp A s x lambda hgamma i
  have hfirst : infNormVec
      ((eigenRoundedResidual fp A s x lambda).1 -
        (EigenResidual A s x lambda).1) ≤ psi :=
    infNormVec_le_of_abs_le _ hfirstPoint hpsi
  have hlastRaw := EigenRoundedResidual_last_error fp A s x lambda
  have hlastF : |(EigenResidual A s x lambda).2| ≤ Fnorm := by
    exact le_max_right _ _
  have hlast :
      |(eigenRoundedResidual fp A s x lambda).2 -
        (EigenResidual A s x lambda).2| ≤ fp.u * Fnorm :=
    hlastRaw.trans (mul_le_mul_of_nonneg_left hlastF hu)
  unfold EigenResidualInfNorm
  apply max_le
  · exact hfirst.trans (le_add_of_nonneg_left (mul_nonneg hu hF))
  · exact hlast.trans (le_add_of_nonneg_right hpsi)

end EigenRoundedResidual

section EigenJacobian

variable {n : ℕ}

/-- The bordered Jacobian displayed immediately. -/
noncomputable def eigenJacobian
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun r c =>
    Fin.lastCases
      (Fin.lastCases 0 (fun j => if j = s then 1 else 0) c)
      (fun i => Fin.lastCases (-x i)
        (fun j => A i j - if i = j then lambda else 0) c)
      r

@[simp]
theorem EigenJacobian_castSucc_castSucc
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ) (i j : Fin n) :
    eigenJacobian A s x lambda i.castSucc j.castSucc =
      A i j - if i = j then lambda else 0 := by
  simp [eigenJacobian]

@[simp]
theorem EigenJacobian_castSucc_last
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ) (i : Fin n) :
    eigenJacobian A s x lambda i.castSucc (Fin.last n) = -x i := by
  simp [eigenJacobian]

@[simp]
theorem EigenJacobian_last_castSucc
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ) (j : Fin n) :
    eigenJacobian A s x lambda (Fin.last n) j.castSucc =
      if j = s then 1 else 0 := by
  simp [eigenJacobian]

@[simp]
theorem EigenJacobian_last_last
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ) :
    eigenJacobian A s x lambda (Fin.last n) (Fin.last n) = 0 := by
  simp [eigenJacobian]

/-- Source-shaped action of the bordered Jacobian on `(dx,dλ)`. -/
noncomputable def EigenJacobianAction
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ)
    (dv : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i => (∑ j : Fin n, A i j * dv.1 j) -
      lambda * dv.1 i - dv.2 * x i,
    dv.1 s)

theorem EigenJacobian_mulVec_eq_action
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x dx : Fin n → ℝ) (lambda dlambda : ℝ) :
    Matrix.mulVec (eigenJacobian A s x lambda)
        (Fin.lastCases dlambda dx) =
      Fin.lastCases
        (EigenJacobianAction A s x lambda (dx, dlambda)).2
        (EigenJacobianAction A s x lambda (dx, dlambda)).1 := by
  funext r
  refine Fin.lastCases ?_ (fun i => ?_) r
  · change (∑ j : Fin (n + 1),
        eigenJacobian A s x lambda (Fin.last n) j *
          Fin.lastCases dlambda dx j) = _
    rw [Fin.sum_univ_castSucc]
    simp [EigenJacobianAction]
  · change (∑ j : Fin (n + 1),
        eigenJacobian A s x lambda i.castSucc j *
          Fin.lastCases dlambda dx j) = _
    rw [Fin.sum_univ_castSucc]
    simp [EigenJacobianAction]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    simp
    ring

/-- Exact Taylor identity: the only remainder is the bilinear term
`-dλ dx`.  This proves that the displayed bordered matrix is the derivative
of the relation, without postulating a derivative formula. -/
theorem EigenResidual_taylor_exact_first
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x dx : Fin n → ℝ) (lambda dlambda : ℝ) (i : Fin n) :
    (EigenResidual A s (fun j => x j + dx j)
        (lambda + dlambda)).1 i =
      (EigenResidual A s x lambda).1 i +
        (EigenJacobianAction A s x lambda (dx, dlambda)).1 i -
          dlambda * dx i := by
  simp only [EigenResidual, EigenJacobianAction]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  ring

theorem EigenResidual_taylor_exact_last
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x dx : Fin n → ℝ) (lambda dlambda : ℝ) :
    (EigenResidual A s (fun j => x j + dx j)
        (lambda + dlambda)).2 =
      (EigenResidual A s x lambda).2 +
        (EigenJacobianAction A s x lambda (dx, dlambda)).2 := by
  simp [EigenResidual, EigenJacobianAction]
  ring

/-- An explicit algebraic certificate for a simple normalized real eigenpair.
The left eigenvector excludes generalized eigenvectors, while
`eigenspace_oneDimensional` records that the eigenspace is spanned by `x`.
These are standard source-domain facts, not a bordered-Jacobian conclusion. -/
structure SimpleEigenpairCertificate
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ) where
  left : Fin n → ℝ
  normalized : x s = 1
  rightEigen : ∀ i, ∑ j : Fin n, A i j * x j = lambda * x i
  leftEigen : ∀ j, ∑ i : Fin n, left i * A i j = lambda * left j
  leftRight_nonzero : (∑ i : Fin n, left i * x i) ≠ 0
  eigenspace_oneDimensional :
    ∀ z : Fin n → ℝ,
      (∀ i, ∑ j : Fin n, A i j * z j = lambda * z i) →
        ∃ c : ℝ, z = c • x

theorem SimpleEigenpairCertificate.left_annihilates
    {A : Fin n → Fin n → ℝ} {s : Fin n}
    {x : Fin n → ℝ} {lambda : ℝ}
    (h : SimpleEigenpairCertificate A s x lambda)
    (z : Fin n → ℝ) :
    (∑ i : Fin n, h.left i *
      ((∑ j : Fin n, A i j * z j) - lambda * z i)) = 0 := by
  calc
    (∑ i : Fin n, h.left i *
      ((∑ j : Fin n, A i j * z j) - lambda * z i)) =
        ∑ i : Fin n,
          ((∑ j : Fin n, (h.left i * A i j) * z j) -
            lambda * (h.left i * z i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [mul_sub]
              rw [Finset.mul_sum]
              ring
    _ = (∑ i : Fin n, ∑ j : Fin n,
          (h.left i * A i j) * z j) -
        ∑ i : Fin n, lambda * (h.left i * z i) := by
          rw [Finset.sum_sub_distrib]
    _ = (∑ j : Fin n, (∑ i : Fin n, h.left i * A i j) * z j) -
          lambda * (∑ i : Fin n, h.left i * z i) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.sum_mul]
    _ = (∑ j : Fin n, (lambda * h.left j) * z j) -
          lambda * (∑ i : Fin n, h.left i * z i) := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            rw [h.leftEigen j]
    _ = 0 := by rw [Finset.mul_sum]; ring

/-- A simple eigenvalue makes the bordered Jacobian nonsingular at the
normalized solution, as asserted after the relation. -/
theorem EigenJacobian_kernel_eq_zero_of_simple
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ)
    (h : SimpleEigenpairCertificate A s x lambda)
    (dv : (Fin n → ℝ) × ℝ)
    (hkernel : EigenJacobianAction A s x lambda dv = (0, 0)) :
    dv = (0, 0) := by
  have hfirstFun := congrArg Prod.fst hkernel
  have hlast := congrArg Prod.snd hkernel
  have hfirst : ∀ i : Fin n,
      (∑ j : Fin n, A i j * dv.1 j) - lambda * dv.1 i = dv.2 * x i := by
    intro i
    have hi := congrFun hfirstFun i
    simp only [EigenJacobianAction, Pi.zero_apply] at hi
    linarith
  have hweighted : dv.2 * (∑ i : Fin n, h.left i * x i) = 0 := by
    have hann := h.left_annihilates dv.1
    have hsubst :
        (∑ i : Fin n, h.left i *
          ((∑ j : Fin n, A i j * dv.1 j) - lambda * dv.1 i)) =
          dv.2 * (∑ i : Fin n, h.left i * x i) := by
      calc
        (∑ i : Fin n, h.left i *
          ((∑ j : Fin n, A i j * dv.1 j) - lambda * dv.1 i)) =
            ∑ i : Fin n, h.left i * (dv.2 * x i) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [hfirst i]
        _ = dv.2 * (∑ i : Fin n, h.left i * x i) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
    linarith
  have hdlambda : dv.2 = 0 :=
    (mul_eq_zero.mp hweighted).resolve_right h.leftRight_nonzero
  have hdxeigen : ∀ i : Fin n,
      ∑ j : Fin n, A i j * dv.1 j = lambda * dv.1 i := by
    intro i
    have := hfirst i
    rw [hdlambda, zero_mul] at this
    exact sub_eq_zero.mp this
  obtain ⟨c, hc⟩ := h.eigenspace_oneDimensional dv.1 hdxeigen
  have hdxs : dv.1 s = 0 := by
    simpa [EigenJacobianAction] using hlast
  have hc0 : c = 0 := by
    have := congrFun hc s
    simp only [Pi.smul_apply, smul_eq_mul, h.normalized, mul_one] at this
    linarith
  apply Prod.ext
  · rw [hc, hc0]
    simp
  · simp [hdlambda]

/-- prose: an algebraically simple
eigenvalue makes the bordered Jacobian nonsingular at a normalized eigenpair.

Unlike `EigenJacobian_kernel_eq_zero_of_simple`, this theorem starts
from the standard source meaning of "simple": the root multiplicity of
`lambda` in `A.charpoly` is one.  The proof uses Mathlib's equality between
that root multiplicity and the dimension of the maximal generalized
eigenspace.  Thus no left eigenvector or nonorthogonality certificate is
assumed. -/
theorem EigenJacobian_kernel_eq_zero_of_algebraically_simple
    (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ)
    (hnormalized : x s = 1)
    (hrightEigen : ∀ i, ∑ j : Fin n, A i j * x j = lambda * x i)
    (hsimple : A.charpoly.rootMultiplicity lambda = 1)
    (dv : (Fin n → ℝ) × ℝ)
    (hkernel : EigenJacobianAction A s x lambda dv = (0, 0)) :
    dv = (0, 0) := by
  let phi : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' A
  let T : Module.End ℝ (Fin n → ℝ) :=
    phi - lambda • (1 : Module.End ℝ (Fin n → ℝ))
  have hx_ne : x ≠ 0 := by
    intro hx
    have hs := congrFun hx s
    simp [hnormalized] at hs
  have hphi_x : phi x = lambda • x := by
    funext i
    simpa [phi, Matrix.toLin'_apply, Matrix.mulVec, Pi.smul_apply,
      smul_eq_mul] using! hrightEigen i
  have hx_eigenspace : x ∈ phi.eigenspace lambda :=
    Module.End.mem_eigenspace_iff.mpr hphi_x
  have hx_max : x ∈ phi.maxGenEigenspace lambda :=
    Module.End.eigenspace_le_maxGenEigenspace hx_eigenspace
  have hmax_finrank :
      Module.finrank ℝ (phi.maxGenEigenspace lambda) = 1 := by
    calc
      Module.finrank ℝ (phi.maxGenEigenspace lambda) =
          phi.charpoly.rootMultiplicity lambda :=
        LinearMap.finrank_maxGenEigenspace_eq phi lambda
      _ = A.charpoly.rootMultiplicity lambda := by
        rw [Matrix.charpoly_toLin']
      _ = 1 := hsimple
  have hspan_eq : ℝ ∙ x = phi.maxGenEigenspace lambda := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem x _).mpr hx_max
    · rw [finrank_span_singleton hx_ne, hmax_finrank]
  have hfirstFun := congrArg Prod.fst hkernel
  have hlast := congrArg Prod.snd hkernel
  have hfirst : ∀ i : Fin n,
      (∑ j : Fin n, A i j * dv.1 j) - lambda * dv.1 i =
        dv.2 * x i := by
    intro i
    have hi := congrFun hfirstFun i
    simp only [EigenJacobianAction, Pi.zero_apply] at hi
    linarith
  have hT_x : T x = 0 := by
    rw [show T x = phi x - lambda • x by rfl, hphi_x, sub_self]
  have hT_dx : T dv.1 = dv.2 • x := by
    funext i
    simpa [T, phi, Matrix.toLin'_apply, Matrix.mulVec, Pi.smul_apply,
      smul_eq_mul] using! hfirst i
  have hdx_max : dv.1 ∈ phi.maxGenEigenspace lambda := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    change (T ^ 2) dv.1 = 0
    rw [pow_two, Module.End.mul_apply, hT_dx, map_smul, hT_x, smul_zero]
  have hdx_span : dv.1 ∈ ℝ ∙ x := by
    rw [hspan_eq]
    exact hdx_max
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdx_span
  have hdlambda_smul : dv.2 • x = 0 := by
    calc
      dv.2 • x = T dv.1 := hT_dx.symm
      _ = T (c • x) := by rw [hc]
      _ = c • T x := map_smul T c x
      _ = 0 := by rw [hT_x, smul_zero]
  have hdlambda : dv.2 = 0 := by
    have hs := congrFun hdlambda_smul s
    simpa [Pi.smul_apply, smul_eq_mul, hnormalized] using hs
  have hdxs : dv.1 s = 0 := by
    simpa [EigenJacobianAction] using hlast
  have hc_zero : c = 0 := by
    have hs := congrFun hc s
    rw [Pi.smul_apply, smul_eq_mul, hnormalized, mul_one, hdxs] at hs
    exact hs
  apply Prod.ext
  · rw [← hc, hc_zero]
    simp
  · simp [hdlambda]

/-- Determinant form of the source's nonsingularity claim.  Algebraic
simplicity is supplied directly as characteristic-polynomial root
multiplicity one; the conclusion is about the displayed bordered matrix
itself, not merely its product-space presentation. -/
theorem EigenJacobian_det_ne_zero_of_algebraically_simple
    (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n)
    (x : Fin n → ℝ) (lambda : ℝ)
    (hnormalized : x s = 1)
    (hrightEigen : ∀ i, ∑ j : Fin n, A i j * x j = lambda * x i)
    (hsimple : A.charpoly.rootMultiplicity lambda = 1) :
    Matrix.det (eigenJacobian A s x lambda) ≠ 0 := by
  let J := eigenJacobian A s x lambda
  have hJinj : Function.Injective J.mulVec := by
    intro u v huv
    have hzero : J.mulVec (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    let dx : Fin n → ℝ := fun i => (u - v) i.castSucc
    let dlambda : ℝ := (u - v) (Fin.last n)
    have hrepr : Fin.lastCases dlambda dx = u - v := by
      funext r
      refine Fin.lastCases ?_ (fun i => ?_) r
      · simp [dlambda]
      · simp [dx]
    have hout :
        (Fin.lastCases
            (EigenJacobianAction A s x lambda (dx, dlambda)).2
            (EigenJacobianAction A s x lambda (dx, dlambda)).1 :
          Fin (n + 1) → ℝ) = 0 := by
      rw [← EigenJacobian_mulVec_eq_action A s x dx lambda dlambda,
        hrepr]
      exact hzero
    have haction :
        EigenJacobianAction A s x lambda (dx, dlambda) = (0, 0) := by
      apply Prod.ext
      · funext i
        have hi := congrFun hout i.castSucc
        simpa using hi
      · have hlast := congrFun hout (Fin.last n)
        simpa using hlast
    have hpair : (dx, dlambda) = (0, 0) :=
      EigenJacobian_kernel_eq_zero_of_algebraically_simple
        A s x lambda hnormalized hrightEigen hsimple (dx, dlambda) haction
    have hdx : dx = 0 := congrArg Prod.fst hpair
    have hdlambda : dlambda = 0 := congrArg Prod.snd hpair
    apply sub_eq_zero.mp
    rw [← hrepr]
    funext r
    refine Fin.lastCases ?_ (fun i => ?_) r
    · simp [hdlambda]
    · simp [hdx]
  have hJunit : IsUnit J := Matrix.mulVec_injective_iff_isUnit.mp hJinj
  have hdetUnit : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJunit
  exact isUnit_iff_ne_zero.mp hdetUnit

/-- Literal infinity-norm reading of the printed claim that the bordered
Jacobian has Lipschitz constant `2 ‖A‖`. -/
def EigenJacobianSourceLipschitz
    (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ (s : Fin n) (x y : Fin n → ℝ) (lambda mu : ℝ),
    infNorm (fun i j =>
      eigenJacobian A s x lambda i j -
        eigenJacobian A s y mu i j) ≤
      (2 * infNorm A) *
        max (infNormVec (x - y)) |lambda - mu|

/-- Correct universal infinity-norm Lipschitz bound for the bordered
Jacobian.  The coefficient is `2`, independent of `A`: changing the state
changes only the `-λI` block and the `-x` column. -/
theorem EigenJacobian_lipschitz_two_inf
    (A : Fin n → Fin n → ℝ) (s : Fin n)
    (x y : Fin n → ℝ) (lambda mu : ℝ) :
    infNorm (fun i j =>
      eigenJacobian A s x lambda i j -
        eigenJacobian A s y mu i j) ≤
      2 * max (infNormVec (x - y)) |lambda - mu| := by
  let E : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
    eigenJacobian A s x lambda i j -
      eigenJacobian A s y mu i j
  let M := max (infNormVec (x - y)) |lambda - mu|
  apply infNorm_le_of_row_sum_le
  · intro r
    refine Fin.lastCases ?_ (fun i => ?_) r
    · rw [Fin.sum_univ_castSucc]
      simp
    · rw [Fin.sum_univ_castSucc]
      have hsquare :
          (∑ j : Fin n, |E i.castSucc j.castSucc|) = |lambda - mu| := by
        rw [Finset.sum_eq_single i]
        · simp [E, abs_sub_comm]
        · intro j hj hji
          have hij : i ≠ j := Ne.symm hji
          simp [E, hij]
        · simp
      rw [hsquare]
      simp only [EigenJacobian_castSucc_last, sub_neg_eq_add]
      have hxcomponent : |x i - y i| ≤ infNormVec (x - y) := by
        simpa [Pi.sub_apply] using abs_le_infNormVec (x - y) i
      have hxM : |x i - y i| ≤ M :=
        hxcomponent.trans (le_max_left _ _)
      have hlambdaM : |lambda - mu| ≤ M := le_max_right _ _
      rw [show -x i + y i = -(x i - y i) by ring, abs_neg]
      linarith
  · have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_right _ _)
    positivity

/-- The source coefficient `2 ‖A‖` is false without a scaling assumption on
`A`: for the zero `1×1` matrix it is zero, although changing `λ` changes the
Jacobian.  This formal counterexample prevents the false coefficient from
being hidden behind an assumption. -/
theorem EigenJacobian_source_lipschitz_counterexample :
    ¬ EigenJacobianSourceLipschitz
      (fun _ : Fin 1 => fun _ : Fin 1 => (0 : ℝ)) := by
  let A : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
  let s : Fin 1 := 0
  let x : Fin 1 → ℝ := fun _ => 0
  let Jdiff : Fin 2 → Fin 2 → ℝ := fun i j =>
    eigenJacobian A s x 0 i j -
      eigenJacobian A s x 1 i j
  have hA : infNorm A = 0 := by
    apply le_antisymm
    · apply infNorm_le_of_row_sum_le
      · intro i
        simp [A]
      · norm_num
    · exact infNorm_nonneg A
  have h00 :
      Jdiff (Fin.castSucc (0 : Fin 1)) (Fin.castSucc (0 : Fin 1)) = 1 := by
    simp only [Jdiff]
    rw [EigenJacobian_castSucc_castSucc,
      EigenJacobian_castSucc_castSucc]
    norm_num [A]
  have h01 :
      Jdiff (Fin.castSucc (0 : Fin 1)) (Fin.last 1) = 0 := by
    simp only [Jdiff]
    rw [EigenJacobian_castSucc_last,
      EigenJacobian_castSucc_last]
    norm_num [x]
  have hrowEq : (∑ j : Fin 2, |Jdiff 0 j|) = 1 := by
    rw [Fin.sum_univ_two]
    change
      |Jdiff (Fin.castSucc (0 : Fin 1)) (Fin.castSucc (0 : Fin 1))| +
        |Jdiff (Fin.castSucc (0 : Fin 1)) (Fin.last 1)| = 1
    rw [h00, h01]
    norm_num
  intro hsource
  have hupper := hsource s x x 0 1
  change infNorm Jdiff ≤ _ at hupper
  rw [hA] at hupper
  simp at hupper
  have hrow := row_sum_le_infNorm Jdiff (0 : Fin 2)
  rw [hrowEq] at hrow
  linarith

end EigenJacobian

end NumStability
