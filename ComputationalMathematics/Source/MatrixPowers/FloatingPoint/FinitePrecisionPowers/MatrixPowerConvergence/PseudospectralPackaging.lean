import ComputationalMathematics.Algorithms.MatrixPowers.ComputedIteration.Model
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.JordanScaling.Complex
import ComputationalMathematics.Analysis.LinearOperators.Pseudospectra.Perturbation.Definitions
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.Basic
import ComputationalMathematics.Analysis.MatrixNorms.SpectralRadius
import ComputationalMathematics.Source.MatrixPowers.FloatingPoint.FinitePrecisionPowers.MatrixPowerConvergence.ComplexJordan

/-!
# Pseudospectral Packaging

W06 semantic leaf. Whole declaration commands are copied from the frozen C0005 owners; local private notations are expanded at their use sites.
-/

-- Algorithms/MatrixPowersPseudospectral.lean
--
--   and the pseudospectral
-- packaging: the ε-pseudospectrum in perturbation form, the bounded form
-- of the pseudospectral radius, and the assembly that reduces
-- to the (closed) complex-Jordan with t = 1.




namespace NumStability

open scoped BigOperators

-- ============================================================
--   : pseudospectrum and pseudospectral radius
-- ============================================================




















































-- ============================================================
--   the spectral-gap bridge and the packaging
-- ============================================================

/-- **The [620]-consumption bridge in 's proof** ( 2nd
    ed., ): if the ε-pseudospectral radius of `A` is
    below 1, and some admissible ε-perturbation has an eigenvalue of modulus
    at least `ρ + g` (the dominant-perturbation witness that [620, 1995]
    provides with `g = κ₂(X)·ε/n²` up to the O(ε²) proviso), then
    `ρ + g < 1` — the spectral gap `1 − ρ` exceeds `g`. -/
theorem pseudospectral_gap {n : ℕ} (Nm : CMatrix n n → ℝ) (ε : ℝ)
    (A : CMatrix n n) (ρ g : ℝ)
    (hps : PseudospectralRadiusLt Nm ε 1 A)
    (h620 : ∃ ΔA : CMatrix n n, Nm ΔA ≤ ε ∧
      ∃ s ∈ ComplexMatrixEigenvalueModulusSet
        (fun i j => A i j + ΔA i j), ρ + g ≤ s) :
    ρ + g < 1 := by
  obtain ⟨ΔA, hΔ, s, hs, hle⟩ := h620
  exact lt_of_le_of_lt hle (hps s ⟨ΔA, hΔ, hs⟩)

/-- Convergence under a pseudospectral radius bound. The theorem uses
    complex diagonal coordinates for the real matrix. It assumes that a
    dominant eigenvalue gains at least `g` under a suitable perturbation
    and that `g` controls the per-step budget in those coordinates. The
    computed powers then converge to zero in the infinity norm.

















-/
theorem matrixPowers_pseudospectral_convergence_criterion (n : ℕ)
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
    (g : ℝ)
    (hps : PseudospectralRadiusLt Nm ε 1
      (fun i j => ((A i j : ℝ) : ℂ)))
    (h620 : ∃ ΔA : CMatrix n n, Nm ΔA ≤ ε ∧
      ∃ s ∈ ComplexMatrixEigenvalueModulusSet
        (fun i j => ((A i j : ℝ) : ℂ) + ΔA i j), ρ + g ≤ s)
    (v : ℕ → (Fin n → ℝ)) (c : ℝ) (hc : 0 ≤ c)
    (hComp : ComputedMatPowVec n A v c)
    (hgap : 4 * c *
      (complexMatrixInfNorm X * complexMatrixInfNorm X_inv) * infNorm A
      ≤ g) :
    Filter.Tendsto (fun m => infNormVec (v m)) Filter.atTop (nhds 0) := by
  -- ρ + g < 1 from the pseudospectral hypothesis and the [620] witness
  have hgaplt : ρ + g < 1 :=
    pseudospectral_gap Nm ε _ ρ g hps h620
  -- the t = 1 Higham–Knight condition
  have hCond : 4 * ((1:ℕ) : ℝ) * c *
      (complexMatrixInfNorm X * complexMatrixInfNorm X_inv) * infNorm A
      < (1 - ρ) ^ (1:ℕ) := by
    rw [Nat.cast_one, pow_one]
    have h1 : 4 * (1:ℝ) * c *
        (complexMatrixInfNorm X * complexMatrixInfNorm X_inv) * infNorm A
        = 4 * c *
        (complexMatrixInfNorm X * complexMatrixInfNorm X_inv) * infNorm A := by
      ring
    rw [h1]
    linarith
  exact complex_jordan_tendsto n A X X_inv J hXr hsim hshape
    ρ hρ0 hρ1 hdiagbd hsup 1 le_rfl hrun v c hc hComp hCond

end NumStability
