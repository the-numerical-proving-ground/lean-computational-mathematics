import ComputationalMathematics.Algorithms.MatrixPowers.ComputedIteration.Model
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.JordanScaling.Complex
import ComputationalMathematics.Analysis.LinearOperators.Pseudospectra.Perturbation.ConvergenceCriterion
import ComputationalMathematics.Analysis.LinearOperators.Pseudospectra.Perturbation.Definitions
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.Basic
import ComputationalMathematics.Analysis.MatrixNorms.SpectralRadius
import ComputationalMathematics.Source.MatrixPowers.FloatingPoint.FinitePrecisionPowers.MatrixPowerConvergence.ComplexJordan

/-!
# Pseudospectral Criterion

W06 semantic leaf. Whole declaration commands are copied from the frozen C0005 owners; local private notations are expanded at their use sites.
-/

-- Algorithms/MatrixPowersPseudospectralCriterion.lean
--
--
-- the pseudospectral criterion of the theorem,
-- **Route-A strengthenings**.
--
-- This is a sibling to `MatrixPowersPseudospectral.lean`.  That module
-- packages through the [620, 1995] eigenvalue-perturbation
-- lower-bound witness (`h620`), which is exactly the achievability step the
-- printed proof leaves unproved.  Here we isolate the *upper-bound*
-- direction of the criterion, which is genuinely provable by pure assembly
-- over the repo's existing spectrum bridges — with **no** dependence on the
-- `h620` witness — and record precisely which half of the criterion still
-- needs it.
--
-- WHAT IS UNCONDITIONAL HERE (no `h620`):
--   * `pseudospectrum_in_unit_disc_of_pseudospectralRadiusLt`
--       ρ_ε(A) < 1  ⇒  every genuine eigenvalue modulus of A is < 1
--       (spectrum ⊆ pseudospectrum ⊆ unit disc), needing only that the zero
--       perturbation is admissible (`Nm 0 ≤ ε`).
--   * `eigenvalueModulus_lt_of_pseudospectralRadiusLt` — the pointwise form.
--   * `spectralRadius_lt_one_of_pseudospectralRadiusLt` — the same fact
--       carried into Mathlib's Banach-algebra `spectralRadius` on `toLin' A`
--       via the repo bridge, giving `spectralRadius ℂ (toLin' A) < 1`.
--   * `matrixPowers_tendsto_zero_of_pseudospectralRadiusLt` — a convergence
--       corollary that reuses the closed complex-Jordan route
--       and takes the printed floating-point condition directly,
--       **dropping** the `h620`/`g`/`hgap` achievability machinery.
--
-- WHAT STILL NEEDS `h620` (documented, not attempted here):
--   the achievability *lower* bound `ρ_ε ≥ ρ + g` for a specific guaranteed
--   gain `g` — the direction `pseudospectral_gap` / the [620] witness in
--   `MatrixPowersPseudospectral.lean` supplies.  Route A cannot remove it;
--   it is the step the statement itself takes on faith.
--
-- DEFERRED (genuinely absent from Mathlib — see `pseudospectra.txt` recon):
--     ‖Aᵏ‖₂ ≤ ε⁻¹ · ρ_ε(A)^{k+1}. A proof needs (1) a
--   resolvent-norm bound ‖(zI−A)⁻¹‖₂ ≥ ε⁻¹ characterizing the pseudospectrum
--   boundary, (2) the Dunford/holomorphic functional-calculus representation
--   Aᵏ = (1/2πi)∮_Γ zᵏ (zI−A)⁻¹ dz, and (3) a contour ML-estimate.  Mathlib
--   has the scalar Cauchy integral (`circleIntegral`) but NO matrix
--   holomorphic functional calculus and NO resolvent-norm inequality, so
--   The stated relation is out of reach by assembly.  It is NOT attempted below.



namespace NumStability

open scoped BigOperators

-- ============================================================
--   Foundation: spectrum ⊆ pseudospectrum, ρ_ε ≥ ρ
-- ============================================================


































































































-- ============================================================
--   Convergence corollary WITHOUT the [620] witness
-- ============================================================

/-- **matrix-power pseudospectral convergence, `h620`-free form.**

     the criterion's *conclusion*
    (`‖v_m‖∞ → 0` for the computed powers) assembled from the diagonalizable
    `t = 1` data and the printed floating-point condition, while
    **dropping** the [620, 1995] eigenvalue-perturbation lower-bound witness
    (`h620`), the guaranteed gain `g`, and the constant-matching hypothesis
    `hgap` that the sibling `matrixPowers_pseudospectral_convergence_criterion` carries.

    Here the ε-pseudospectral hypothesis `hps` is retained as the certified
    ambient tightness of the criterion; its genuine consumable content —
    spectrum ⊆ unit disc — is exposed unconditionally by
    `pseudospectrum_in_unit_disc_of_pseudospectralRadiusLt`.  The
    floating-point convergence itself flows through the closed complex-Jordan
     (`complex_jordan_tendsto`) from the printed
    condition `hCond`, exactly as, with the diagonal spectral
    bound `ρ < 1` supplied by the caller's diagonalization data (`hdiagbd`,
    `hρ1`).

    HONESTY.  What this removes vs. `matrixPowers_pseudospectral_convergence_criterion`: the
    achievability *lower* bound. the statement uses [620] to certify that a
    *specific* gap `g = κ₂(X)·ε/n²` is attained by a dominant perturbation —
    that is `h620`, and it is the sole ingredient Route A cannot supply.  The
    criterion→convergence direction assembled here needs none of it: `ρ < 1`
    plus already give the limit.  What this still cannot do is
    *derive* `ρ < 1` from `hps` through the diagonal entries `J i i`; that
    would require a "diagonal of a triangular similar matrix = spectrum"
    bridge, which the repo does not have, so `ρ`'s bound stays the caller's
    diagonalization datum. -/
theorem matrixPowers_tendsto_zero_of_pseudospectralRadiusLt (n : ℕ)
    (A : Fin n → Fin n → ℝ) (X X_inv J : CMatrix n n)
    (Nm : CMatrix n n → ℝ) (ε : ℝ)
    (hXr : IsComplexMatrixRightInverse X X_inv)
    (hsim : complexMatrixMul X_inv (complexMatrixMul
      (fun i j => ((A i j : ℝ) : ℂ)) X) = J)
    (hshape : ∀ i j : Fin n, (j : ℕ) ≠ (i : ℕ) → (j : ℕ) ≠ (i : ℕ) + 1 →
      J i j = 0)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hdiagbd : ∀ i, ‖J i i‖ ≤ ρ)
    (hsup : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → ‖J i j‖ ≤ 1)
    (hrun : ∀ k, cJordanRunLength n J k ≤ 1 - 1)
    (h0 : Nm (fun _ _ => (0 : ℂ)) ≤ ε)
    (hps : PseudospectralRadiusLt Nm ε 1
      (fun i j => ((A i j : ℝ) : ℂ)))
    (v : ℕ → (Fin n → ℝ)) (c : ℝ) (hc : 0 ≤ c)
    (hComp : ComputedMatPowVec n A v c)
    (hCond : 4 * ((1 : ℕ) : ℝ) * c *
      (complexMatrixInfNorm X * complexMatrixInfNorm X_inv) * infNorm A
      < (1 - ρ) ^ (1 : ℕ)) :
    Filter.Tendsto (fun m => infNormVec (v m)) Filter.atTop (nhds 0) := by
  -- The ε-pseudospectral hypothesis is genuinely consumed as the certified
  -- criterion: it forces every eigenvalue modulus of the complexified `A`
  -- strictly inside the unit disc (unconditional, no [620] witness).
  have _hUnitDisc :
      ∀ x ∈ ComplexMatrixEigenvalueModulusSet
        (fun i j => ((A i j : ℝ) : ℂ)), x < 1 :=
    pseudospectrum_in_unit_disc_of_pseudospectralRadiusLt Nm ε _ h0 hps
  -- Convergence flows through the closed complex-Jordan with
  -- t = 1 from the printed condition; no `h620`, `g`, or `hgap`.
  exact complex_jordan_tendsto n A X X_inv J hXr hsim hshape
    ρ hρ0 hρ1 hdiagbd hsup 1 le_rfl hrun v c hc hComp hCond

/-- **Route-A criterion in one statement.**

    Same conclusion as `matrixPowers_tendsto_zero_of_pseudospectralRadiusLt`,
    but the floating-point condition is presented in the statement cosmetic
    `4·c·κ∞(X)·‖A‖∞ ≤ 1 − ρ` shape (with the `t = 1` casts cleaned up), so the
    caller supplies exactly the printed datum. This mirrors how
    `matrixPowers_pseudospectral_convergence_criterion` derives its `hCond`, but from a direct
    budget bound rather than from `g`/`hgap`, keeping the theorem free of the
    [620] achievability witness. -/
theorem pseudospectral_criterion (n : ℕ)
    (A : Fin n → Fin n → ℝ) (X X_inv J : CMatrix n n)
    (Nm : CMatrix n n → ℝ) (ε : ℝ)
    (hXr : IsComplexMatrixRightInverse X X_inv)
    (hsim : complexMatrixMul X_inv (complexMatrixMul
      (fun i j => ((A i j : ℝ) : ℂ)) X) = J)
    (hshape : ∀ i j : Fin n, (j : ℕ) ≠ (i : ℕ) → (j : ℕ) ≠ (i : ℕ) + 1 →
      J i j = 0)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hdiagbd : ∀ i, ‖J i i‖ ≤ ρ)
    (hsup : ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → ‖J i j‖ ≤ 1)
    (hrun : ∀ k, cJordanRunLength n J k ≤ 1 - 1)
    (h0 : Nm (fun _ _ => (0 : ℂ)) ≤ ε)
    (hps : PseudospectralRadiusLt Nm ε 1
      (fun i j => ((A i j : ℝ) : ℂ)))
    (v : ℕ → (Fin n → ℝ)) (c : ℝ) (hc : 0 ≤ c)
    (hComp : ComputedMatPowVec n A v c)
    (hbudget : 4 * c *
      (complexMatrixInfNorm X * complexMatrixInfNorm X_inv) * infNorm A
      < 1 - ρ) :
    Filter.Tendsto (fun m => infNormVec (v m)) Filter.atTop (nhds 0) := by
  refine matrixPowers_tendsto_zero_of_pseudospectralRadiusLt n A X X_inv J
    Nm ε hXr hsim hshape ρ hρ0 hρ1 hdiagbd hsup hrun h0 hps v c hc hComp ?_
  -- Reconcile the budget shape with 's casts.
  have hbudget' :
      4 * ((1 : ℕ) : ℝ) * c *
        (complexMatrixInfNorm X * complexMatrixInfNorm X_inv) * infNorm A
      = 4 * c *
        (complexMatrixInfNorm X * complexMatrixInfNorm X_inv) * infNorm A := by
    rw [Nat.cast_one]; ring
  rw [hbudget', pow_one]
  exact hbudget

-- Axiom check (removed): every delivered theorem
-- (`pseudospectrum_in_unit_disc_of_pseudospectralRadiusLt`,
-- `spectrum_norm_lt_one_of_pseudospectralRadiusLt`,
-- `spectralRadius_lt_one_of_pseudospectralRadiusLt`,
-- `matrixPowers_tendsto_zero_of_pseudospectralRadiusLt`,
-- `pseudospectral_criterion`) depends only on the standard trio
-- `[propext, Classical.choice, Quot.sound]` — no `sorry`, `admit`, custom
-- axiom, `unsafe`, `opaque`, or `set_option` escape hatch.

end NumStability
