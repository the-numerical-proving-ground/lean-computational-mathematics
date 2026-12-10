import ComputationalMathematics.Analysis.MatrixInequalities.GoldenThompson
import ComputationalMathematics.HDP.Matrix.RealSpectral.FunctionalCalculus

/-!
# Golden–Thompson for real spectral exponentials

Identify each exponential defined by complete orthonormal spectral data with
the ordinary matrix exponential. The reusable Golden–Thompson theorem then
bounds the trace for any real symmetric pair, independently of the chosen
spectral bases.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace NumStability.HDP.Matrix.RealSpectral

/-- A spectral exponential image is the ordinary matrix exponential. -/
lemma rawSpectralImage_exp_eq_exp {n : ℕ} {A E : RealMatrix n}
    (hE : RawSpectralImage A Real.exp E) : E = NormedSpace.exp A := by
  rcases hE with ⟨lam, U, hd, rfl⟩
  rw [← native_cfc_eq_rawSpectralSum_of_data hd Real.exp]
  exact CFC.real_exp_eq_normedSpace_exp (a := A)
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (raw_data_isHermitian hd))

/-- Golden–Thompson trace inequality for spectral exponential images
of arbitrary real symmetric matrices, including dimension zero. -/
theorem rawSpectralImages_trace_inequality
    {n : ℕ} {A B EA EB EAB : RealMatrix n}
    (hA : RawSymmetric A) (hB : RawSymmetric B)
    (hEA : RawSpectralImage A Real.exp EA)
    (hEB : RawSpectralImage B Real.exp EB)
    (hEAB : RawSpectralImage (A + B) Real.exp EAB) :
    Matrix.trace EAB ≤ Matrix.trace (EA * EB) := by
  rw [rawSpectralImage_exp_eq_exp hEA, rawSpectralImage_exp_eq_exp hEB,
    rawSpectralImage_exp_eq_exp hEAB]
  exact NumStability.MatrixInequalities.GoldenThompson.real_trace_exp_add_le_trace_exp_mul_exp
    A B hA hB

/-- The three spectral exponential images of a real symmetric pair and its sum
exist, and every valid choice satisfies the Golden–Thompson trace bound. -/
theorem exists_trace_bound_exponential_images_of_symmetric (n : ℕ)
    (A B : RealMatrix n) (hA : RawSymmetric A) (hB : RawSymmetric B) :
    (∃ EA EB EAB : RealMatrix n,
      RawSpectralImage A Real.exp EA ∧ RawSpectralImage B Real.exp EB ∧
        RawSpectralImage (A + B) Real.exp EAB) ∧
    (∀ EA EB EAB : RealMatrix n, RawSpectralImage A Real.exp EA →
      RawSpectralImage B Real.exp EB → RawSpectralImage (A + B) Real.exp EAB →
        Matrix.trace EAB ≤ Matrix.trace (EA * EB)) := by
  constructor
  · have hsum : RawSymmetric (A + B) := by
      intro r s
      simp only [Matrix.add_apply]
      rw [hA r s, hB r s]
    obtain ⟨EA, hEA, _⟩ := existsUnique_spectralImage n A Real.exp hA
    obtain ⟨EB, hEB, _⟩ := existsUnique_spectralImage n B Real.exp hB
    obtain ⟨EAB, hEAB, _⟩ := existsUnique_spectralImage n (A + B) Real.exp hsum
    exact ⟨EA, EB, EAB, hEA, hEB, hEAB⟩
  · intro EA EB EAB hEA hEB hEAB
    exact rawSpectralImages_trace_inequality hA hB hEA hEB hEAB

end NumStability.HDP.Matrix.RealSpectral
end
