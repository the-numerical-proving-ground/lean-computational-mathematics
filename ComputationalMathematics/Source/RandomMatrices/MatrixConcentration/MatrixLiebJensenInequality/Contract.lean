import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLiebJensenInequality.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.LiebJensenPositive

/-!
# Proof of Jensen's inequality for the Lieb trace function

By the real spectral theorem, `LiebTrace.traceFunctional H` is a realization of the Lieb trace
function. Every realization agrees with it on positive definite matrices, hence almost surely
along `X` and at `𝔼 X`, so the inequality, the integrability and the positive definiteness of
the mean follow from `LiebJensenPositive.integral_traceFunctional_le`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.Contract
open MeasureTheory
open NumStability.HDP.Matrix.RealSpectral
open scoped Matrix.Norms.Elementwise

private lemma canonical_lieb_realization {n : ℕ} {H : RealMatrix n}
    (hH : RawSymmetric H) : LiebTraceRealization H (LiebTrace.traceFunctional H) := by
  intro A hA _
  obtain ⟨L, hL, _⟩ := existsUnique_spectralImage n A Real.log hA.1
  have hLs : RawSymmetric L := by
    rcases hL with ⟨lam, U, _, rfl⟩
    exact rawSpectralSum_symmetric Real.log lam U
  have hHL : RawSymmetric (H + L) := by
    intro i j
    change H i j + L i j = H j i + L j i
    rw [hH i j, hLs i j]
  obtain ⟨E, hE, _⟩ := existsUnique_spectralImage n (H + L) Real.exp hHL
  exact ⟨⟨L, E, hL, hE, (LiebTrace.image_trace_eq hL hE).symm⟩,
    fun L E hL hE => (LiebTrace.image_trace_eq hL hE).symm⟩

/-- Jensen's inequality for the Lieb trace function `A ↦ tr exp(H + log A)`. -/
theorem matrix_lieb_jensen : matrixLiebJensenStatement := by
  intro n H hH
  refine ⟨⟨LiebTrace.traceFunctional H, canonical_lieb_realization hH⟩, ?_⟩
  intro φ hφ Ω _ μ _ X _ hXp hXi
  obtain ⟨hMP, hMU, hi, hb⟩ := LiebJensenPositive.integral_traceFunctional_le μ hH hXi hXp
  have hEq (A : RealMatrix n) (hA : RawPSD A) (hu : IsUnit A) :
      φ A = LiebTrace.traceFunctional H A := by
    obtain ⟨⟨L, E, hL, hE, hφA⟩, _⟩ := hφ A hA hu
    exact hφA.trans (LiebTrace.image_trace_eq hL hE)
  have heq : (fun ω => φ (X ω)) =ᵐ[μ]
      (fun ω => LiebTrace.traceFunctional H (X ω)) :=
    hXp.mono fun _ h => hEq _ h.1 h.2
  refine ⟨⟨hMP, hMU⟩, hi.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, hEq _ hMP hMU]
  exact hb

end NumStability.HDP.Contract
