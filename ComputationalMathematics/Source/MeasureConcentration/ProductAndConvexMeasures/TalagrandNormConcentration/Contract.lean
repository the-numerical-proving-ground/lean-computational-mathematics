import ComputationalMathematics.Source.MeasureConcentration.ProductAndConvexMeasures.TalagrandNormConcentration.Signature
import ComputationalMathematics.Source.MeasureConcentration.ProductAndConvexMeasures.TalagrandConvexConcentration.Contract
import ComputationalMathematics.HDP.Metric.Lipschitz.CoordinateCube
import Mathlib.Tactic

/-!
# Talagrand's concentration inequality for norms: proof

Finite-dimensional seminorm bounds give the regularity of the norm and its optimal
constants. Talagrand's inequality on the cube (`TalagrandConvexConcentration.contract`),
applied to the restriction of the norm to the cube, then gives both bounds with the same
constant, because clipping leaves the coordinate vector unchanged almost surely.
-/

noncomputable section

universe u

namespace NumStability.HDP.Contract.TalagrandNormConcentration.ProofSupport

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
open NumStability.HDP.Contract.TalagrandNormConcentration
open NumStability.HDP.Metric.LipschitzConstants

theorem cube_admissible_eq_global {n : ℕ} (N : EuclideanVectorNorm n) :
    nonnegativeAdmissible (cubeNorm N) = nonnegativeAdmissible (normFunction N) :=
  seminorm_cube_admissible_eq_global N.toSeminorm

theorem norm_geometry {n : ℕ} (N : EuclideanVectorNorm n) : NormGeometry N := by
  have hne : (nonnegativeAdmissible (normFunction N)).Nonempty :=
    euclidean_seminorm_nonnegativeAdmissible_nonempty n N.toSeminorm
  have hLip := lipschitzWith_sInf_nonnegativeAdmissible (normFunction N) hne
  obtain ⟨L, hDom, hGlobal, hInf⟩ := euclidean_norm_optimal n N
  have hL0 : 0 ≤ L := hDom.1.1
  have hDomInf : sInf (nonnegativeDominationBounds N.toSeminorm) = L := by
    rw [← nonnegative_seminorm_sets_eq N.toSeminorm]
    exact hInf
  refine ⟨N.toSeminorm.convexOn, hLip.continuous, hLip.continuous.measurable,
    hne, L, hL0, hDom, hGlobal, hDomInf, hInf, ?_⟩
  rw [cube_admissible_eq_global N]
  exact hInf

/-- Talagrand's inequality for norms, with the constant of Talagrand's inequality on the
    cube. -/
theorem talagrand_norm_concentration : Statement.{u} := by
  obtain ⟨C, hC, hParent⟩ :=
    NumStability.HDP.Contract.TalagrandConvexConcentration.contract
  refine ⟨C, hC, ?_⟩
  intro n hn N
  have hGeometry := norm_geometry N
  refine ⟨hGeometry, ?_⟩
  intro Ω _ μ _ X hX hind hXbound
  have hCubeConv :
      NumStability.HDP.Contract.TalagrandConvexConcentration.IntrinsicConvex (cubeNorm N) := by
    intro x y z a b ha hb hab hz
    have h := hGeometry.1.2 (Set.mem_univ x.val) (Set.mem_univ y.val) ha hb hab
    rw [← hz] at h
    simpa only [cubeNorm, smul_eq_mul] using h
  have hCubeNe : (nonnegativeAdmissible (cubeNorm N)).Nonempty := by
    rw [cube_admissible_eq_global N]
    exact hGeometry.2.2.2.1
  have hParentResult := hParent n hn Ω μ X hX hind hXbound
    (cubeNorm N) hCubeConv hCubeNe
  let Y : Ω → ℝ := fun ω => normFunction N (coordinateVector X ω)
  let Yclip : Ω → ℝ := fun ω => cubeNorm N
    (NumStability.HDP.Contract.TalagrandConvexConcentration.clipCube (coordinateVector X ω))
  have hAE : Yclip =ᵐ[μ] Y := by
    filter_upwards [hParentResult.1] with ω hω
    change (NumStability.HDP.Contract.TalagrandConvexConcentration.clipCube
      (coordinateVector X ω) : Vector n) = coordinateVector X ω at hω
    change normFunction N
      (NumStability.HDP.Contract.TalagrandConvexConcentration.clipCube
        (coordinateVector X ω) : Vector n) = normFunction N (coordinateVector X ω)
    rw [hω]
  have hYInt : Integrable Y μ := hParentResult.2.1.congr hAE
  have hMean : (∫ ω, Yclip ω ∂μ) = ∫ ω, Y ω ∂μ := integral_congr_ae hAE
  have hCenteredAE : (fun ω => Yclip ω - ∫ η, Yclip η ∂μ) =ᵐ[μ]
      (fun ω => Y ω - ∫ η, Y η ∂μ) := by
    filter_upwards [hAE] with ω hω
    rw [hω, hMean]
  have hRawMeas : Measurable (coordinateVector X) :=
    NumStability.HDP.Contract.TalagrandConvexConcentration.ProofSupport.measurable_raw_vector hX
  have hYMeas : Measurable Y := hGeometry.2.2.1.comp hRawMeas
  have hCubeCont : Continuous (cubeNorm N) := hGeometry.2.1.comp continuous_subtype_val
  have hYclipMeas : Measurable Yclip := hCubeCont.measurable.comp
    (NumStability.HDP.Contract.TalagrandConvexConcentration.ProofSupport.continuous_clipCube.measurable.comp
      hRawMeas)
  have hGaugeEq : PsiTwoNorm μ (fun ω => Yclip ω - ∫ η, Yclip η ∂μ) =
      PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) :=
    psiTwoGauge_ae_congr (hYclipMeas.sub measurable_const)
      (hYMeas.sub measurable_const) hCenteredAE
  have hCubeBound : PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
      ENNReal.ofReal (C * sInf (nonnegativeAdmissible (cubeNorm N))) := by
    rw [← hGaugeEq]
    exact hParentResult.2.2
  refine ⟨hYInt, hCubeBound, ?_⟩
  rw [← cube_admissible_eq_global N]
  exact hCubeBound

end NumStability.HDP.Contract.TalagrandNormConcentration.ProofSupport

end

namespace NumStability.HDP.Contract.TalagrandNormConcentration

/-- Talagrand's concentration inequality for norms, at the optimal Lipschitz constants. -/
theorem contract : Statement.{u} := ProofSupport.talagrand_norm_concentration

end NumStability.HDP.Contract.TalagrandNormConcentration
