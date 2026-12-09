import ComputationalMathematics.Algorithms.LU.TridiagonalCond

/-!
# TridiagonalLU Basic

Canonical destination for material split out of
`NumStability.Algorithms.LU.TridiagonalCondCh15` by wave W10 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

namespace NumStability

namespace NormEstimation

open scoped BigOperators

/--

    With compatible absolute factors, multiplying the absolute factor inverses recovers the entrywise absolute inverse.

    This is a one-norm condition estimate (but
    mislabeled "") as
    `NumStability.tridiag_exact_inv_abs`, reused verbatim.

    Encoding.  The componentwise identity `|U⁻¹||L⁻¹| = |A⁻¹|` is stated
    entrywise: at index `(i,j)` the product-matrix entry
    `(|U⁻¹||L⁻¹|)_{ij} = ∑ₖ |U⁻¹_{ik}| · |L⁻¹_{kj}|` equals `|A⁻¹_{ij}|`.
    `hA_inv_eq` records `A⁻¹ = U⁻¹ L⁻¹` (which follows from `A = LU`), and
    `hSignCoherent` records the sign-coherence consequence of the printed
    hypothesis `|L||U| = |A|` (established in the statement proof via the relation):
    every summand `U⁻¹_{ik} · L⁻¹_{kj}` is nonnegative, so no cancellation
    occurs and the absolute value passes through the sum. -/
theorem TridiagonalLUConditionBound (n : ℕ)
    (U_inv L_inv A_inv : Fin n → Fin n → ℝ)
    (hA_inv_eq : ∀ i j, A_inv i j = ∑ k : Fin n, U_inv i k * L_inv k j)
    (hSignCoherent : ∀ i j k : Fin n, 0 ≤ U_inv i k * L_inv k j) :
    ∀ i j, ∑ k : Fin n, |U_inv i k| * |L_inv k j| = |A_inv i j| :=
  NumStability.tridiag_exact_inv_abs n U_inv L_inv A_inv hA_inv_eq hSignCoherent

end NormEstimation
end NumStability
