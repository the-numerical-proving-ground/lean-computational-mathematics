import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianConcentration.Signature
import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianProjectorCanonicalLaw.Contract
import ComputationalMathematics.HDP.Scalar.SubGaussian.SquareExponential

/-!
# Concentration on the Grassmannian: proof

For a centered variable, the square-exponential bound at scale `b ≥ 0` is equivalent to the
`ψ₂` bound `‖Z‖_{ψ₂} ≤ b`, and a random subspace has the invariant law exactly when it is
invariant in distribution. The statement is therefore equivalent, with the same constant, to
`GrassmannianProjectorCanonicalLaw.Statement`, which is proved.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract.GrassmannianConcentration

open NumStability.HDP.Geometry.Grassmannian.Coordinates
open NumStability.HDP.Scalar.SubGaussian
open NumStability.LebesgueExpectation

private theorem admissibleInf_nonneg {n k : ℕ} {f : Grassmannian n k → ℝ}
    (hf : (Admissible f).Nonempty) : 0 ≤ sInf (Admissible f) :=
  le_csInf hf fun _ h => h.1

theorem statement_equivalence :
    Statement.{u} ↔ GrassmannianProjectorCanonicalLaw.Statement.{u} := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro n hn k hk Ω _ P _ X hX hInv
    have hLaw := (Canonical.invariant_iff_hasLaw n k hk P X hX).mp hInv
    refine ⟨hLaw, ?_⟩
    intro f hf
    obtain ⟨hInt, hZ, hExp⟩ := h n hn k hk Ω P X hX hLaw.map_eq f hf
    have hb := div_nonneg (mul_nonneg hC.le (admissibleInf_nonneg hf)) (Real.sqrt_nonneg (n : ℝ))
    have hNorm := (psiTwoNorm_le_ofReal_iff_squareExponential P _ hZ _ hb).mpr hExp
    exact ⟨hInt, isSubGaussian_iff_psiTwoNorm_finite.mpr (hNorm.trans_lt ENNReal.ofReal_lt_top), hNorm⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro n hn k hk Ω _ P _ X hX hMap f hf
    have hInv := (Canonical.invariant_iff_hasLaw n k hk P X hX).mpr ⟨hX.aemeasurable, hMap⟩
    obtain ⟨hInt, hSub, hNorm⟩ := (h n hn k hk Ω P X hX hInv).2 f hf
    have hb := div_nonneg (mul_nonneg hC.le (admissibleInf_nonneg hf)) (Real.sqrt_nonneg (n : ℝ))
    exact ⟨hInt, hSub.1, (psiTwoNorm_le_ofReal_iff_squareExponential P _ hSub.1 _ hb).mp hNorm⟩

theorem contract : Statement.{u} :=
  statement_equivalence.mpr GrassmannianProjectorCanonicalLaw.contract

end NumStability.HDP.Contract.GrassmannianConcentration
