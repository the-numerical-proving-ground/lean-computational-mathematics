/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.QRDependentConstructionSyntax

/-! # QRDependent Construction specification -/

set_option autoImplicit false
open scoped BigOperators

universe u

namespace NumStability.OperatorTheory.Specifications

open scoped DependentQRSyntax

/-- Orthogonalization, zero coefficient rows and completion when the input vectors are dependent. -/
def qrDependentConstruction : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H],
    let n := Module.finrank ℂ H
    ∀ (X : Fin n → H), ¬ LinearIndependent ℂ X →
      let dependent : Fin n → Prop :=
        fun k => qrDependentAt% X k
      let residual : (Fin n → H) → Fin n → H :=
        fun Y k => qrResidual% X Y k
      qrDependentWitnesses% H n using
        (fun Q₀ conclusion =>
          qrOrthogonalization% n X Q₀ using dependent (residual Q₀)
            (fun x => qrNormalized% x) (fun Y k => qrPrefixSpan% Y k) and conclusion)
        (fun Q₀ R => qrZeroRows% n Q₀ R)
        (fun Y R => qrRepresents% n X Y R)
        (fun first second => qrKeepsNonzero% n first second)

end NumStability.OperatorTheory.Specifications
