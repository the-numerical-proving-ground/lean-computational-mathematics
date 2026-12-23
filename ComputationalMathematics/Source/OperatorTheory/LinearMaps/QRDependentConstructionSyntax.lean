/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # QRDependent Construction Syntax -/

open scoped BigOperators

namespace NumStability.OperatorTheory.Specifications.DependentQRSyntax

/-- Notation for dependence on the preceding input vectors. -/
scoped macro "qrDependentAt% " X:term:max k:term:max : term =>
  `($X $k ∈ Submodule.span ℂ ($X '' Set.Iio $k))

/-- Notation for the span up to and including the specified index. -/
scoped macro "qrPrefixSpan% " X:term:max k:term:max : term =>
  `(Submodule.span ℂ ($X '' Set.Iic $k))

/-- Notation for the residual after subtracting the earlier orthogonal components. -/
scoped macro "qrResidual% " X:term:max Y:term:max k:term:max : term =>
  `($X $k - ∑ i ∈ Finset.Iio $k, inner ℂ ($Y i) ($X $k) • $Y i)

/-- Notation for normalizing a residual, allowing a zero residual. -/
scoped macro "qrNormalized% " x:term : term => `((‖$x‖ : ℂ)⁻¹ • $x)

/-- Notation for retaining each nonzero orthogonalization residual. -/
scoped macro "qrKeepsNonzero% " n:ident first:term:max second:term:max : term =>
  `(∀ i : Fin $n, $first i ≠ 0 → $second i = $first i)

/-- Notation for the vanishing rows required by dependent inputs. -/
scoped macro "qrZeroRows% " n:ident Q:term:max R:term:max : term =>
  `(∀ i : Fin $n, $Q i = 0 → ∀ j : Fin $n, $R i j = 0)

/-- Notation for reconstruction of the original vectors from the triangular coefficients. -/
scoped macro "qrRepresents% " n:ident X:term:max Y:term:max R:term:max : term =>
  `(∀ j : Fin $n, $X j = ∑ i : Fin $n, ($R i j) • $Y i)

/-- Notation for the orthogonalization identities with specified residual and normalization maps. -/
scoped macro "qrOrthogonalization% " n:ident X:term:max Q:term:max " using "
    dependent:term:max residual:term:max normalize:term:max prefixSpan:term:max
    " and " conclusion:term : term =>
  `((∃ k : Fin $n, $Q k = 0) ∧
    (∀ k : Fin $n, ($Q k = 0 ↔ beta% ($dependent k)) ∧
      (¬ (beta% ($dependent k)) → (beta% ($residual k)) ≠ 0 ∧
        $Q k = beta% ($normalize (beta% ($residual k))))) ∧
    Orthonormal ℂ (fun i : {i : Fin $n // $Q i ≠ 0} => $Q i.val) ∧
    (∀ k : Fin $n, (beta% ($prefixSpan $Q k)) = (beta% ($prefixSpan $X k))) ∧
    $conclusion)

/-- Notation for witnesses of a triangular factorization with dependent input vectors. -/
scoped macro "qrDependentWitnesses% " H:ident n:ident " using "
    orthogonalize:term:max zeroRows:term:max represents:term:max keeps:term:max : term =>
  `(∃ (Q₀ : Fin $n → $H) (R : Matrix (Fin $n) (Fin $n) ℂ),
    beta% ($orthogonalize Q₀ (
      (∀ i j : Fin $n, j < i → R i j = 0) ∧
      (beta% ($zeroRows Q₀ R)) ∧
      (beta% ($represents Q₀ R)) ∧
      (∃ Q : Fin $n → $H, Orthonormal ℂ Q ∧ (beta% ($keeps Q₀ Q)) ∧
        Submodule.span ℂ (Set.range Q) = ⊤ ∧ beta% ($represents Q R)) ∧
      (∀ Q : Fin $n → $H, Orthonormal ℂ Q → (beta% ($keeps Q₀ Q)) →
        beta% ($represents Q R)))))

end NumStability.OperatorTheory.Specifications.DependentQRSyntax
