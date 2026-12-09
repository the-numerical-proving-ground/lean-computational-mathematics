import ComputationalMathematics.Analysis.MatrixNorms.Basic
import ComputationalMathematics.Analysis.MatrixNorms.SpectralRadius

/-!
# Analysis.LinearOperators.Pseudospectra.Perturbation.Definitions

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

/-- ** carrier — the ε-pseudospectrum in perturbation form**


    `A + ΔA` with `Nm ΔA ≤ ε`.  The perturbation-size functional `Nm` is a
    parameter: the statement uses the 2-norm; any matrix norm instantiates it.
    (the statement Λ_ε is the set of the eigenvalues themselves; for the radius
    The stated relation only their moduli matter, and this carrier matches the repo's
    `ComplexMatrixEigenvalueModulusSet` spectral-radius vocabulary.) -/
def PseudospectrumModulusSet {n : ℕ} (Nm : CMatrix n n → ℝ) (ε : ℝ)
    (A : CMatrix n n) : Set ℝ :=
  {r | ∃ ΔA : CMatrix n n, Nm ΔA ≤ ε ∧
    r ∈ ComplexMatrixEigenvalueModulusSet (fun i j => A i j + ΔA i j)}

/-- **, bounded form**: "the ε-pseudospectral radius of `A` is
    below `r`" — every eigenvalue modulus of every admissible perturbation
    is `< r`.  This is `ρ_ε(A) < r` without committing to a supremum. -/
def PseudospectralRadiusLt {n : ℕ} (Nm : CMatrix n n → ℝ) (ε r : ℝ)
    (A : CMatrix n n) : Prop :=
  ∀ x ∈ PseudospectrumModulusSet Nm ε A, x < r

/-- The unperturbed spectrum sits inside the ε-pseudospectrum whenever the
    zero perturbation is admissible (`Nm 0 ≤ ε`). -/
theorem eigenvalueModulusSet_subset_pseudospectrum {n : ℕ}
    (Nm : CMatrix n n → ℝ) (ε : ℝ) (A : CMatrix n n)
    (h0 : Nm (fun _ _ => (0:ℂ)) ≤ ε) :
    ComplexMatrixEigenvalueModulusSet A ⊆
      PseudospectrumModulusSet Nm ε A := by
  intro r hr
  refine ⟨fun _ _ => 0, h0, ?_⟩
  have hA : (fun i j => A i j + (0:ℂ)) = A := by
    funext i j
    exact add_zero _
  rw [hA]
  exact hr

/-- The pseudospectrum grows with `ε`. -/
theorem pseudospectrumModulusSet_mono {n : ℕ} (Nm : CMatrix n n → ℝ)
    {ε ε' : ℝ} (h : ε ≤ ε') (A : CMatrix n n) :
    PseudospectrumModulusSet Nm ε A ⊆ PseudospectrumModulusSet Nm ε' A := by
  rintro r ⟨ΔA, hΔ, hr⟩
  exact ⟨ΔA, hΔ.trans h, hr⟩

/-- `ρ_ε(A) < r` is antitone in the pseudospectrum: it transfers down to
    smaller `ε` and up to larger `r`. -/
theorem pseudospectralRadiusLt_mono {n : ℕ} (Nm : CMatrix n n → ℝ)
    {ε ε' r r' : ℝ} (hε : ε' ≤ ε) (hr : r ≤ r') (A : CMatrix n n)
    (h : PseudospectralRadiusLt Nm ε r A) :
    PseudospectralRadiusLt Nm ε' r' A :=
  fun x hx => lt_of_lt_of_le
    (h x (pseudospectrumModulusSet_mono Nm hε A hx)) hr

-- ============================================================
--   the spectral-gap bridge and the packaging
-- ============================================================


















































































end NumStability
