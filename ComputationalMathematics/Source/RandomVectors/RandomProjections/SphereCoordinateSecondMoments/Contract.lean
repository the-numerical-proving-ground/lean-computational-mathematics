import ComputationalMathematics.Source.RandomVectors.RandomProjections.SphereCoordinateSecondMoments.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixEquivalence
import ComputationalMathematics.HDP.Vector.SphereCoordinateExpectation
import ComputationalMathematics.HDP.Matrix.Projection.HaarNorm
import ComputationalMathematics.HDP.Matrix.Projection.SphereNorm

/-!
# Proof of the second-moment identities

The uniform law on the sphere is concentrated on unit vectors, which gives `‖Z‖² = 1` almost
surely, and each squared coordinate has mean `1/n`. The identities for the block of the first
`m` coordinates come from the general expectation chain for coordinate blocks. The second moment
of a fixed projection of a uniform unit vector is its rank divided by `n`, and the case of a
random projection is transferred from the Haar-random conjugated coordinate projection.
-/
noncomputable section
universe u v
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace NumStability.HDP.Contract.SphereCoordinateSecondMoments
open NumStability.HDP.ProjectorMatrixGrassmannian
open NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Matrix.Projection
open NumStability.HDP.Vector.Spherical
/-- The Borel σ-algebra on rank-`m` projection matrices, from the matrix entries. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

private theorem measurable_matrix_norm (n : ℕ) (z : Euclidean n) :
    Measurable (fun A : RealMatrix n => ‖Matrix.toEuclideanLin A z‖) := by
  change Measurable (fun A : RealMatrix n => ‖WithLp.toLp 2 (A.mulVec (WithLp.ofLp z))‖)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (continuous_id.matrix_mulVec continuous_const)).norm.measurable

private theorem random_square_package
    {Ω : Type*} [MeasurableSpace Ω] (d m : ℕ) (hmn : m ≤ d+1)
    (μ : Measure Ω) (E : Ω → Grassmannian (d+1) m)
    (hE : HasLaw (fun o => (E o).val) (canonicalProjectionLaw (d+1) m hmn) μ)
    (z : Euclidean (d+1)) :
    Integrable (fun o => ‖projectedVector (d+1) (E o).val z‖^2) μ ∧
    (∫ o, ‖projectedVector (d+1) (E o).val z‖^2 ∂μ) =
      ((m : ℝ)/(d+1 : ℕ)) * ‖z‖^2 ∧
    Real.sqrt (∫ o, ‖projectedVector (d+1) (E o).val z‖^2 ∂μ) =
      Real.sqrt ((m : ℝ)/(d+1 : ℕ)) * ‖z‖ := by
  let I := firstCoordinates (d+1) m hmn
  let F : RealMatrix (d+1) → ℝ := fun A => ‖Matrix.toEuclideanLin A z‖^2
  have hF : Measurable F := (measurable_matrix_norm (d+1) z).pow_const 2
  have hH : HasLaw (conjugatedCoordinateProjectionMatrix I)
      (canonicalProjectionLaw (d+1) m hmn) (NumStability.normalizedOrthogonalHaar (d+1)) :=
    ⟨(continuous_conjugatedCoordinateProjectionMatrix I).measurable.aemeasurable, rfl⟩
  have hiLaw : Integrable F (canonicalProjectionLaw (d+1) m hmn) :=
    (integrable_map_measure hF.aestronglyMeasurable hH.aemeasurable).mpr
      (haarProjectionMatrix_square_integrable I z)
  have hi : Integrable (fun o => F (E o).val) μ := by
    have hi' : Integrable F (μ.map (fun o => (E o).val)) := by
      rw [hE.map_eq]
      exact hiLaw
    exact (integrable_map_measure hF.aestronglyMeasurable hE.aemeasurable).mp hi'
  have he : (∫ o, F (E o).val ∂μ) =
      ∫ U, F (conjugatedCoordinateProjectionMatrix I U)
        ∂NumStability.normalizedOrthogonalHaar (d+1) :=
    (hE.integral_comp hF.aestronglyMeasurable).trans
      (hH.integral_comp hF.aestronglyMeasurable).symm
  have hm : (∫ o, ‖projectedVector (d+1) (E o).val z‖^2 ∂μ) =
      ((m : ℝ)/(d+1 : ℕ)) * ‖z‖^2 := by
    simpa only [I, F, firstCoordinates_card, Nat.cast_add, Nat.cast_one] using!
      he.trans (haarProjectionMatrix_fixedVector_secondMoment d I z)
  refine ⟨hi, hm, ?_⟩
  rw [hm, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg z)]

private theorem fixed_square_integrable
    {Ω : Type*} [MeasurableSpace Ω] (d m : ℕ) (P₀ : Grassmannian (d+1) m)
    (ν : Measure Ω) (Z : Ω → Euclidean (d+1))
    (hZ : HasLaw Z (uniformSphereLaw (d+1)) ν) :
    Integrable (fun o => ‖projectedVector (d+1) P₀.val (Z o)‖^2) ν := by
  let F : Euclidean (d+1) → ℝ := fun x => ‖Matrix.toEuclideanLin P₀.val x‖^2
  have hF : Measurable F :=
    ((Matrix.toEuclideanLin P₀.val).continuous_of_finiteDimensional.norm.pow 2).measurable
  have hiLaw : Integrable F (uniformSphereLaw (d+1)) :=
    (integrable_map_measure hF.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mpr
      (deterministic_projection_sphere_square_integrable d P₀.val P₀.property.1 P₀.property.2.1)
  have hi' : Integrable F (ν.map Z) := by rw [hZ.map_eq]; exact hiLaw
  exact (integrable_map_measure hF.aestronglyMeasurable hZ.aemeasurable).mp hi'

theorem contract : sphereCoordinateSecondMomentsStatement.{u,v} := by
  intro n m hn hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  constructor
  · intro Ω _ μ _ Z _ hZ
    let i₀ : Fin (d+1) := ⟨0, by omega⟩
    let I := firstCoordinates (d+1) m hmn
    obtain ⟨hints, hiMask, heMask, heSum, heCard⟩ :=
      CoordinateExpectation.coordinate_expectation_chain μ Z hZ I i₀
    have hcoord (i : Fin (d+1)) : (∫ o, (Z o i)^2 ∂μ) = 1 / (d+1 : ℕ) := by
      have hf : Measurable (fun x : Euclidean (d+1) => (x i)^2) := by fun_prop
      have hval : HasLaw (fun x : NumStability.OrthogonalSphere (d+1) => x.val)
          (uniformSphereLaw (d+1)) (@uniformUnitSphereMeasure (d+1)) :=
        ⟨measurable_subtype_coe.aemeasurable, rfl⟩
      have h1 := hZ.integral_comp hf.aestronglyMeasurable
      have h2 := hval.integral_comp hf.aestronglyMeasurable
      simpa only [unitSphereCoordinate, one_div] using!
        (h1.trans h2.symm).trans (integral_sq_unitSphereCoordinate (by omega) i)
    have hsquare (x : Euclidean (d+1)) : ‖x‖^2 = ∑ i : Fin (d+1), (x i)^2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
    have hunitSet : MeasurableSet {x : Euclidean (d+1) | ‖x‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    have hunitLaw : ∀ᵐ x ∂uniformSphereLaw (d+1), ‖x‖ = 1 := by
      apply (ae_map_iff measurable_subtype_coe.aemeasurable hunitSet).mpr
      exact ae_of_all _ (fun x => by simpa only [Metric.mem_sphere, dist_zero_right] using x.property)
    have hunit : ∀ᵐ o ∂μ, ‖Z o‖ = 1 := by
      rw [← hZ.map_eq] at hunitLaw
      exact (ae_map_iff hZ.aemeasurable hunitSet).mp hunitLaw
    have hunitSquare : ∀ᵐ o ∂μ, ‖Z o‖^2 = (1 : ℝ) := hunit.mono (fun _ h => by rw [h]; norm_num)
    have hpair : ∀ᵐ o ∂μ, ‖Z o‖^2 = 1 ∧ (∑ i : Fin (d+1), (Z o i)^2) = 1 := by
      filter_upwards [hunitSquare] with o ho
      exact ⟨ho, (hsquare (Z o)).symm.trans ho⟩
    have hiNorm : Integrable (fun o => ‖Z o‖^2) μ := (integrable_const (1 : ℝ)).congr (hunitSquare.mono (fun _ h => h.symm))
    have hiSum : Integrable (fun o => ∑ i : Fin (d+1), (Z o i)^2) μ :=
      integrable_finsetSum Finset.univ (fun i _ => hints i)
    have heOne : (1 : ℝ) = ∫ o, ‖Z o‖^2 ∂μ := by
      calc
        1 = ∫ _o : Ω, (1 : ℝ) ∂μ := by simp
        _ = _ := integral_congr_ae (hunitSquare.mono (fun _ h => h.symm))
    have heNormSum : (∫ o, ‖Z o‖^2 ∂μ) = ∫ o, ∑ i : Fin (d+1), (Z o i)^2 ∂μ :=
      integral_congr_ae (ae_of_all μ (fun o => hsquare (Z o)))
    have heFullCard : (∑ i : Fin (d+1), ∫ o, (Z o i)^2 ∂μ) =
        (d+1 : ℕ) * (∫ o, (Z o i₀)^2 ∂μ) := by
      simp_rw [hcoord]
      simp
    have hiMaskedSum : Integrable (fun o => ∑ i ∈ I, (Z o i)^2) μ :=
      integrable_finsetSum I (fun i _ => hints i)
    refine ⟨hpair, fun i => ⟨hints i, hcoord i⟩, hiNorm, hiSum, heOne, heNormSum,
      integral_finsetSum Finset.univ (fun i _ => hints i), heFullCard, hiMask,
      hiMaskedSum, heMask, heSum, ?_, ?_, ?_⟩
    · simpa only [I, firstCoordinates_card] using heCard
    · rw [hcoord]
      ring
    · intro P₀
      refine ⟨fixed_square_integrable d m P₀ μ Z hZ, ?_⟩
      let F : Euclidean (d+1) → ℝ := fun x => ‖Matrix.toEuclideanLin P₀.val x‖^2
      have hF : Measurable F :=
        ((Matrix.toEuclideanLin P₀.val).continuous_of_finiteDimensional.norm.pow 2).measurable
      have hval : HasLaw (fun x : NumStability.OrthogonalSphere (d+1) => x.val)
          (uniformSphereLaw (d+1)) (@uniformUnitSphereMeasure (d+1)) :=
        ⟨measurable_subtype_coe.aemeasurable, rfl⟩
      have h1 := hZ.integral_comp hF.aestronglyMeasurable
      have h2 := hval.integral_comp hF.aestronglyMeasurable
      have h3 := deterministic_projection_sphere_secondMoment d P₀.val P₀.property.1 P₀.property.2.1
      rw [NumStability.HDP.ProjectorMatrixEquivalence.rank_eq (d+1) m P₀] at h3
      simpa only [F, Function.comp_apply, Nat.cast_add, Nat.cast_one, Nat.cast_succ,
        NumStability.HDP.ProjectorMatrixEquivalence.projectedVector_eq] using
        (h1.trans h2.symm).trans h3
  · intro Ω _ μ _ E _ hE z
    exact random_square_package d m hmn μ E hE z

end NumStability.HDP.Contract.SphereCoordinateSecondMoments
