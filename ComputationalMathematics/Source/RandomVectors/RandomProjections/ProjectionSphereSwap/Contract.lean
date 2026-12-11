import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionSphereSwap.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixEquivalence
import ComputationalMathematics.HDP.Matrix.Projection.HaarNorm
import ComputationalMathematics.HDP.Matrix.Projection.SphereNorm
import ComputationalMathematics.HDP.Matrix.Projection.HaarLawUniqueness

/-!
# Proof of the exchange between random projection and random unit vector

The second moment of `‖E z‖` is computed from the Haar law of the projection. The extension from
unit vectors to all vectors uses homogeneity of the two-sided bound in `z`, the case `z = 0`
being trivial. Equality of laws comes from writing both `‖E z‖` and `‖P₀ Z‖` as images of the
normalized Haar measure on the orthogonal group: the orthogonal conjugates of `P₀` have the
canonical projection law, the orbit of a unit vector under a Haar-random orthogonal matrix is
uniformly distributed on the sphere, and `‖Uᵀ P₀ U z‖ = ‖P₀ (U z)‖`. Probabilities of Borel sets
and second moments are then equal as functionals of the common law.
-/
noncomputable section
universe u v
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace NumStability.HDP.Contract.ProjectionSphereSwap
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
    rmsEquality (d+1) m μ E z := by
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
  unfold rmsEquality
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

 theorem contract : projectionSphereSwapStatement.{u,v} := by
  intro n m hn hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro Ω _ μ _ E _ hE
  refine ⟨fun z => (random_square_package d m hmn μ E hE z).1, ?_, ?_⟩
  · intro c _ ε _ hunit z
    refine ⟨(random_square_package d m hmn μ E hE z).2.2, ?_⟩
    by_cases hz : z = 0
    · subst z
      have hb : {o | projectionBand (d+1) m (E o) ε 0} = Set.univ := by
        ext o
        simp [projectionBand, NumStability.HDP.ProjectorMatrixEquivalence.projectedVector_eq]
      rw [hb, probReal_univ]
      have he := Real.exp_pos (-(c * ε^2 * (m : ℝ)))
      linarith
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let w : Euclidean (d+1) := ‖z‖⁻¹ • z
      have hw : ‖w‖ = 1 := by
        dsimp [w]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzpos),
          inv_mul_cancel₀ hzpos.ne']
      have hscaled : ‖z‖ • w = z := by
        dsimp [w]
        rw [smul_smul, mul_inv_cancel₀ hzpos.ne', one_smul]
      have hnorm (P : Grassmannian (d+1) m) :
          ‖projectedVector (d+1) P.val z‖ = ‖z‖ * ‖projectedVector (d+1) P.val w‖ := by
        change ‖Matrix.toEuclideanLin P.val z‖ = _
        conv_lhs => rw [← hscaled]
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hzpos]
        rfl
      have hband (P : Grassmannian (d+1) m) :
          projectionBand (d+1) m P ε z ↔ projectionBand (d+1) m P ε w := by
        dsimp only [projectionBand]
        rw [hw, hnorm P, mul_one, mul_one,
          mul_comm ((1-ε) * Real.sqrt ((m : ℝ)/(d+1 : ℕ))) ‖z‖,
          mul_comm ((1+ε) * Real.sqrt ((m : ℝ)/(d+1 : ℕ))) ‖z‖]
        exact and_congr (mul_le_mul_iff_right₀ hzpos) (mul_le_mul_iff_right₀ hzpos)
      have hevent : {o | projectionBand (d+1) m (E o) ε z} =
          {o | projectionBand (d+1) m (E o) ε w} := Set.ext (fun o => hband (E o))
      rw [hevent]
      exact (hunit w hw).2
  · intro z hz P₀ Ω' _ ν _ Z _ hZ
    have hInt := fixed_square_integrable d m P₀ ν Z hZ
    let I := firstCoordinates (d+1) m hmn
    let H := NumStability.normalizedOrthogonalHaar (d+1)
    let O : NumStability.RealOrthogonalGroup (d+1) → RealMatrix (d+1) :=
      fun U => (U : RealMatrix (d+1)).transpose * P₀.val * (U : RealMatrix (d+1))
    let F : RealMatrix (d+1) → ℝ := fun A => ‖Matrix.toEuclideanLin A z‖
    let B : Euclidean (d+1) → ℝ := fun x => ‖Matrix.toEuclideanLin P₀.val x‖
    have hF : Measurable F := measurable_matrix_norm (d+1) z
    have hB : Measurable B := (Matrix.toEuclideanLin P₀.val).continuous_of_finiteDimensional.norm.measurable
    let ρ := (canonicalProjectionLaw (d+1) m hmn).map F
    let τ := (uniformSphereLaw (d+1)).map B
    have hFLaw : HasLaw F ρ (canonicalProjectionLaw (d+1) m hmn) := ⟨hF.aemeasurable, rfl⟩
    have hBLaw : HasLaw B τ (uniformSphereLaw (d+1)) := ⟨hB.aemeasurable, rfl⟩
    have hObs := hFLaw.fun_comp hE
    have hFixed := hBLaw.fun_comp hZ
    have hO : HasLaw O (canonicalProjectionLaw (d+1) m hmn) H := by
      refine ⟨(by fun_prop : Measurable O).aemeasurable, ?_⟩
      exact projection_orbit_law_eq P₀.val P₀.property.1 P₀.property.2.1 I
        ((NumStability.HDP.ProjectorMatrixEquivalence.rank_eq (d+1) m P₀).trans
          (firstCoordinates_card (d+1) m hmn).symm)
    have hOrbit := hFLaw.fun_comp hO
    let zhat : NumStability.OrthogonalSphere (d+1) := ⟨z, by
      simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩
    have hval : HasLaw (fun x : NumStability.OrthogonalSphere (d+1) => x.val)
        (uniformSphereLaw (d+1)) (@uniformUnitSphereMeasure (d+1)) :=
      ⟨measurable_subtype_coe.aemeasurable, rfl⟩
    have hSphereOrbit := hBLaw.fun_comp (hval.fun_comp (haar_unitOrbit_hasLaw d zhat))
    have heq : ρ = τ := by
      calc
        ρ = H.map (fun U => F (O U)) := hOrbit.map_eq.symm
        _ = H.map (fun U => B (U • zhat).val) := by
          apply Measure.map_congr
          filter_upwards [] with U
          exact orthogonal_conjugation_norm_action d U P₀.val z
        _ = τ := hSphereOrbit.map_eq
    have hmaps : μ.map (fun o => ‖projectedVector (d+1) (E o).val z‖) =
        ν.map (fun o => ‖projectedVector (d+1) P₀.val (Z o)‖) :=
      hObs.map_eq.trans (heq.trans hFixed.map_eq.symm)
    refine ⟨hInt, hmaps, ?_, ?_⟩
    · intro A hA
      calc
        μ {o | ‖projectedVector (d+1) (E o).val z‖ ∈ A} =
            (μ.map (fun o => ‖projectedVector (d+1) (E o).val z‖)) A :=
          (Measure.map_apply_of_aemeasurable hObs.aemeasurable hA).symm
        _ = (ν.map (fun o => ‖projectedVector (d+1) P₀.val (Z o)‖)) A := congrArg (fun scalarLaw => scalarLaw A) hmaps
        _ = ν {o | ‖projectedVector (d+1) P₀.val (Z o)‖ ∈ A} :=
          Measure.map_apply_of_aemeasurable hFixed.aemeasurable hA
    · have hsq : Measurable (fun r : ℝ => r^2) := by fun_prop
      have h1 := hObs.integral_comp hsq.aestronglyMeasurable
      have h2 := hFixed.integral_comp hsq.aestronglyMeasurable
      exact h1.trans (by rw [heq]; exact h2.symm)

end NumStability.HDP.Contract.ProjectionSphereSwap
