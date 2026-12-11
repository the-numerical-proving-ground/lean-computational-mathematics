import ComputationalMathematics.HDP.Matrix.RealSpectral.TripleTraceCounterexample
import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.GoldenThompsonMultiFactorFailure.Signature

/-!
# Failure of the Golden–Thompson inequality for three or more factors: proof

Dimension two suffices: for every number of factors at least three, an explicit ordered family
of real symmetric `2 × 2` matrices strictly reverses the trace bound. Its spectral exponentials
exist, and every valid choice of them gives the same strict comparison.
-/
namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- The multi-factor trace bound fails in some finite dimension for every number of factors at
least three. -/
theorem golden_thompson_multi_factor_failure : goldenThompsonMultiFactorFailureStatement := by
  intro k hk
  obtain ⟨xs, hlen, hsym, hex, hstrict⟩ :=
    TripleTraceCounterexample.counterexample_every_length_spectral k hk
  refine ⟨2, xs, hlen, hsym, ?_, ?_⟩
  · obtain ⟨ys, ES, hys, hES⟩ := hex
    have hz := List.forall₂_iff_zip.mp hys
    refine ⟨ys, ES, hz.1, ?_, hES⟩
    rintro ⟨X, E⟩ hp
    exact hz.2 hp
  · intro ys ES hlength hzip hES
    apply hstrict ys ES ?_ hES
    exact List.forall₂_iff_zip.mpr ⟨hlength, fun hp => hzip _ hp⟩

end NumStability.HDP.Contract
