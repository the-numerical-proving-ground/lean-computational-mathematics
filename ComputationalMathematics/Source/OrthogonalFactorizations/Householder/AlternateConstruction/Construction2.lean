import ComputationalMathematics.Algorithms.LinearSystems.QR.HouseholderConstruction2

/-!
# Construction 2

Numbered source-facing export for the alternative-sign Householder construction.
-/

namespace NumStability

/-- **Labeled wrapper —, Construction 2**
 (, ).

    Companion to `construction1_backward_error` in
    the related development. Together the two labeled wrappers now cover BOTH sign
    conventions of the: Construction 1 (, usual sign)
    and Construction 2 (, alternative sign, this theorem). The printed
    The result is thereby fully formalized for both constructions.

    Scope: the constants proved here are the honest Construction-2 indices
    `γ_{3n+4}` (first entry) and `γ_{8n+12}` (β), each an instance of the
    generic `γ̃` class (he does not pin the integer constant `c`).  The β clause
    requires the nonzero-tail nondegeneracy hypothesis (see file header, scope
    note 1); the tail and first-entry clauses hold from `x ≠ 0` alone. -/
theorem construction2_backward_error (fp : FPModel) {n : ℕ}
    (hn0 : 0 < n) (x : Fin n → ℝ) (hx : x ≠ 0)
    (htail : householderTailSq hn0 x ≠ 0)
    (hval : gammaValid fp (8 * n + 12)) :
    HouseholderConstruction2Error fp hn0 x
      (fl_householderVectorAlt fp hn0 x)
      (fl_householderBetaAlt fp hn0 x) :=
  fl_householderConstruction2Error fp hn0 x hx htail hval

end NumStability
