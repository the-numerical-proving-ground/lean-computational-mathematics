/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.MixedTensorFunctionals
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Mixed Tensor Functional Identification specification -/

set_option autoImplicit false
open scoped BigOperators
universe u

namespace NumStability.OperatorTheory.Specifications

open MultilinearForms

/-- Representation of mixed-linear functionals by tensors with the corresponding scalar structure. -/
def mixedLiteralFunctionalIdentification : Prop :=
  ∀ (k : ℕ), 0 < k →
    ∀ (H : Fin k → Type u) [∀ i, NormedAddCommGroup (H i)]
      [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
      (conjugate : Fin k → Bool),
    let R := fun i => ScalarTwist (!conjugate i) (H i)
    let Q := PiTensorPresentation.Space ℂ R
    let Φ := mixedTensorQuotientFunctional (H := H) conjugate
    (∃ e : Q ≃ₗ[ℂ] MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist (conjugate i) (H i)) ℂ,
      ∀ q : Q, e q = Φ q) ∧
    (∀ (E : PiTensorPresentation.Free ℂ R) (v : ∀ i, H i),
      Φ (PiTensorPresentation.project ℂ R E) v =
        E.sum (fun x c => c * ∏ i,
          if conjugate i then inner ℂ (v i) (show H i from x i)
          else inner ℂ (show H i from x i) (v i))) ∧
    (∀ (E : PiTensorPresentation.Free ℂ R) (v : ∀ i, H i),
      star (Φ (PiTensorPresentation.project ℂ R E) v) =
        E.sum (fun x c => star c * ∏ i,
          if conjugate i then inner ℂ (show H i from x i) (v i)
          else inner ℂ (v i) (show H i from x i))) ∧
    (∀ q : Q, IsMixedSemilinear conjugate (fun v : ∀ i, H i => Φ q v)) ∧
    (∀ (f : (∀ i, H i) → ℂ), IsMixedSemilinear conjugate f →
      (∃! q : Q, ∀ v : ∀ i, H i, Φ q v = f v) ∧
      IsMixedSemilinear (fun i => !conjugate i) (fun v => star (f v)))

end NumStability.OperatorTheory.Specifications
