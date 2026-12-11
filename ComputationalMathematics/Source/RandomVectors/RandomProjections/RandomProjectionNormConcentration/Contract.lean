import ComputationalMathematics.Source.RandomVectors.RandomProjections.RandomProjectionNormConcentration.Signature
import ComputationalMathematics.HDP.Matrix.Projection.HaarNorm

/-!
# Proof of the random projection norm bounds

Integrability of `‖E z‖²` and the second moment `E ‖E z‖² = (m/n)‖z‖²` are computed for the
Haar-random conjugated coordinate projection and transferred to every random projection with the
same law. The concentration bound is the fixed-vector tail estimate for the Haar-random
projection, transferred in the same way through the probability of the complementary event.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NumStability.HDP.Contract.RandomProjectionNormConcentration
open NumStability.HDP.ProjectorMatrixGrassmannian
open NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Matrix.Projection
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

theorem contract : randomProjectionNormConcentrationStatement.{u} := by
  obtain ⟨c, hc, htail⟩ := exists_haarProjection_fixedVector_tail
  refine ⟨c, hc, ?_⟩
  intro n m hn hmn Ω _ μ _ E _ hE z
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨hi, _, hrms⟩ := random_square_package d m hmn μ E hE z
  refine ⟨hi, hrms, ?_⟩
  intro ε hε
  let I := firstCoordinates (d+1) m hmn
  let H := NumStability.normalizedOrthogonalHaar (d+1)
  let F : RealMatrix (d+1) → ℝ := fun A => ‖Matrix.toEuclideanLin A z‖
  let a := (1-ε) * Real.sqrt ((m : ℝ)/(d+1 : ℕ)) * ‖z‖
  let b := (1+ε) * Real.sqrt ((m : ℝ)/(d+1 : ℕ)) * ‖z‖
  let G : Set (RealMatrix (d+1)) := {A | a ≤ F A ∧ F A ≤ b}
  have hF : Measurable F := measurable_matrix_norm (d+1) z
  have hG : MeasurableSet G :=
    (measurableSet_le measurable_const hF).inter (measurableSet_le hF measurable_const)
  have hH : HasLaw (conjugatedCoordinateProjectionMatrix I)
      (canonicalProjectionLaw (d+1) m hmn) H :=
    ⟨(continuous_conjugatedCoordinateProjectionMatrix I).measurable.aemeasurable, rfl⟩
  have hprob : μ {o | (E o).val ∈ G} = H {U | conjugatedCoordinateProjectionMatrix I U ∈ G} := by
    calc
      _ = (μ.map (fun o => (E o).val)) G :=
        (Measure.map_apply_of_aemeasurable hE.aemeasurable hG).symm
      _ = (H.map (conjugatedCoordinateProjectionMatrix I)) G :=
        congrArg (fun law => law G) (hE.map_eq.trans hH.map_eq.symm)
      _ = _ := Measure.map_apply_of_aemeasurable hH.aemeasurable hG
  have hgood : MeasurableSet {U | conjugatedCoordinateProjectionMatrix I U ∈ G} :=
    hG.preimage (continuous_conjugatedCoordinateProjectionMatrix I).measurable
  have hsum := probReal_add_probReal_compl (μ := H) hgood
  have hbad := htail d I z ε hε
  have hcompl : {U | conjugatedCoordinateProjectionMatrix I U ∈ G}ᶜ =
      {U | F (conjugatedCoordinateProjectionMatrix I U) < a ∨
        b < F (conjugatedCoordinateProjectionMatrix I U)} := by
    ext U
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G, not_and_or, not_le]
  rw [hcompl] at hsum
  have hbad' : H.real {U | F (conjugatedCoordinateProjectionMatrix I U) < a ∨
      b < F (conjugatedCoordinateProjectionMatrix I U)} ≤
        2 * Real.exp (-(c * ε^2 * (m : ℝ))) := by
    simpa only [H, F, a, b, I, firstCoordinates_card, Nat.cast_add, Nat.cast_one] using hbad
  have hreal : μ.real {o | (E o).val ∈ G} =
      H.real {U | conjugatedCoordinateProjectionMatrix I U ∈ G} := congrArg ENNReal.toReal hprob
  change 1 - 2 * Real.exp (-(c * ε^2 * (m : ℝ))) ≤ μ.real {o | (E o).val ∈ G}
  rw [hreal]
  linarith

end NumStability.HDP.Contract.RandomProjectionNormConcentration
