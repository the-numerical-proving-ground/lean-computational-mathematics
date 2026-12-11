import ComputationalMathematics.HDP.Geometry.Grassmannian.CanonicalProbability
import ComputationalMathematics.HDP.Geometry.Grassmannian.MatrixImageMeasurable
import ComputationalMathematics.HDP.Matrix.GaussianLaw

/-!
# Gaussian column spans have the canonical Grassmannian law

The actual image of a rectangular iid standard Gaussian matrix has the canonical
orthogonally invariant subspace probability. The proof combines full matrix-law
invariance, almost-sure full column rank, all-rank image measurability and the
existing uniqueness theorem for invariant rank-supported probabilities.

Every measurable realization on an arbitrary probability space has this full
law. Orthogonal image covariance holds pointwise, and both rotated image laws
are the same canonical probability. Every pair m ≤ n is included: empty-column
images are zero at every outcome, full-square images are the whole space almost
surely, and their laws are the corresponding Dirac probabilities.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.RealSubspace.GaussianSpan

open NumStability.HDP.Matrix
open MeasureTheory ProbabilityTheory
open NumStability.RealProjection
attribute [local instance] Gaussian.matrixMeasurableSpace
attribute [local instance] MatrixImage.ambientBorel

lemma measurable_gaussian_image (n m : ℕ) : Measurable (MatrixImage.image n m) :=
  MatrixImage.measurable_image n m

/-- The actual Gaussian image law as a concrete full pushforward, never an input certificate. -/
def imageLaw (n m : ℕ) : Measure (Subspace n) :=
  (Gaussian.law n m).map (MatrixImage.image n m)

instance imageLaw_probability (n m : ℕ) : IsProbabilityMeasure (imageLaw n m) :=
  (Gaussian.law n m).isProbabilityMeasure_map (measurable_gaussian_image n m).aemeasurable

/-- Every full Gaussian-matrix-law realization has the same complete actual image law. -/
theorem hasLaw_image {Ω : Type u} [MeasurableSpace Ω] {n m : ℕ}
    {P : Measure Ω} {G : Ω → Gaussian.RealMatrix n m}
    (hG : HasLaw G (Gaussian.law n m) P) :
    HasLaw (fun ω => MatrixImage.image n m (G ω)) (imageLaw n m) P := by
  have hfixed : HasLaw (MatrixImage.image n m) (imageLaw n m) (Gaussian.law n m) :=
    ⟨(measurable_gaussian_image n m).aemeasurable, rfl⟩
  exact hfixed.fun_comp hG

lemma measurableSet_image_finrank (n m : ℕ) :
    MeasurableSet {A : Gaussian.RealMatrix n m |
      Module.finrank ℝ (MatrixImage.image n m A) = m} :=
  (CanonicalLaw.measurable_rank_stratum n m).preimage
    (MatrixImage.measurable_image n m)

/-- Almost-sure full column rank transfers through the actual whole matrix law. -/
theorem ae_finrank_image_of_hasLaw {Ω : Type u} [MeasurableSpace Ω] {n m : ℕ}
    (hmn : m ≤ n) {P : Measure Ω} {G : Ω → Gaussian.RealMatrix n m}
    (hG : HasLaw G (Gaussian.law n m) P) :
    ∀ᵐ ω ∂P, Module.finrank ℝ (MatrixImage.image n m (G ω)) = m := by
  have h := Gaussian.ae_finrank_image n m hmn
  rw [← hG.map_eq] at h
  exact (ae_map_iff hG.aemeasurable (measurableSet_image_finrank n m)).mp h

/-- Genuine law/rank/Borel join for arbitrary measurable Gaussian matrix realizations.
The actual range is retained at every outcome, including the null singular ones. -/
@[nolint unusedArguments]
theorem realization_image_law_rank_rotation {Ω : Type u} [MeasurableSpace Ω]
    (n m : ℕ) (hmn : m ≤ n) (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → Gaussian.RealMatrix n m) (hGMeas : Measurable G)
    (hG : HasLaw G (Gaussian.law n m) P) :
    Measurable (fun ω => MatrixImage.image n m (G ω)) ∧
    HasLaw (fun ω => MatrixImage.image n m (G ω)) (imageLaw n m) P ∧
    (∀ᵐ ω ∂P, Module.finrank ℝ (MatrixImage.image n m (G ω)) = m) ∧
    ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ ω, MatrixImage.image n m ((U : Matrix (Fin n) (Fin n) ℝ) * G ω) =
        rotateSubspace n U (MatrixImage.image n m (G ω))) ∧
      HasLaw (fun ω => MatrixImage.image n m ((U : Matrix (Fin n) (Fin n) ℝ) * G ω))
        (imageLaw n m) P ∧
      HasLaw (fun ω => rotateSubspace n U
        (MatrixImage.image n m (G ω))) (imageLaw n m) P := by
  refine ⟨(measurable_gaussian_image n m).comp hGMeas, hasLaw_image hG,
    ae_finrank_image_of_hasLaw hmn hG, ?_⟩
  intro U
  have hcov (ω : Ω) : MatrixImage.image n m ((U : Matrix (Fin n) (Fin n) ℝ) * G ω) =
      rotateSubspace n U (MatrixImage.image n m (G ω)) := by
    exact Gaussian.image_left n m U (G ω)
  have hrot := hasLaw_image (Gaussian.hasLaw_left_orthogonal hG U)
  exact ⟨hcov, hrot, hrot.congr (Filter.Eventually.of_forall fun ω => (hcov ω).symm)⟩


/-- The actual Gaussian image pushforward is the unique canonical O(n)-invariant
rank-m-supported probability, in every finite dimension/rank including zero. -/
theorem imageLaw_eq_canonical (n m : ℕ) (hmn : m ≤ n) :
    imageLaw n m = CanonicalLaw.ambientLaw n m hmn := by
  apply CanonicalLaw.ambient_unique n m hmn (imageLaw n m)
  · intro U
    have h := realization_image_law_rank_rotation n m hmn (Gaussian.law n m)
      id measurable_id HasLaw.id
    have hrot := (h.2.2.2 U).2.2
    unfold imageLaw
    rw [Measure.map_map (NumStability.HDP.RealSubspace.measurable_rotateSubspace n U)
      (measurable_gaussian_image n m)]
    exact hrot.map_eq
  · change ∀ᵐ (E : Subspace n)
      ∂(Gaussian.law n m).map (MatrixImage.image n m), Module.finrank ℝ E = m
    exact (ae_map_iff (measurable_gaussian_image n m).aemeasurable
      (CanonicalLaw.measurable_rank_stratum n m)).mpr
      (Gaussian.ae_finrank_image n m hmn)

/-- Every full iid Gaussian matrix realization has the complete canonical Haar
image law, with the literal image retained on every singular outcome. -/
theorem hasLaw_image_canonical {Ω : Type u} [MeasurableSpace Ω] {n m : ℕ}
    (hmn : m ≤ n) {P : Measure Ω} {G : Ω → Gaussian.RealMatrix n m}
    (hG : HasLaw G (Gaussian.law n m) P) :
    HasLaw (fun ω => MatrixImage.image n m (G ω))
      (CanonicalLaw.ambientLaw n m hmn) P := by
  rw [← imageLaw_eq_canonical n m hmn]
  exact hasLaw_image hG

/-- Complete measurable realization/rank/pointwise covariance/full Haar-law theorem.
All image laws here are equality of full ambient projection-Borel probabilities. -/
theorem realization_image_canonical_rank_rotation {Ω : Type u} [MeasurableSpace Ω]
    (n m : ℕ) (hmn : m ≤ n) (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → Gaussian.RealMatrix n m) (hGMeas : Measurable G)
    (hG : HasLaw G (Gaussian.law n m) P) :
    Measurable (fun ω => MatrixImage.image n m (G ω)) ∧
    HasLaw (fun ω => MatrixImage.image n m (G ω))
      (CanonicalLaw.ambientLaw n m hmn) P ∧
    (∀ᵐ ω ∂P, Module.finrank ℝ (MatrixImage.image n m (G ω)) = m) ∧
    ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ ω, MatrixImage.image n m ((U : Matrix (Fin n) (Fin n) ℝ) * G ω) =
        rotateSubspace n U (MatrixImage.image n m (G ω))) ∧
      HasLaw (fun ω => MatrixImage.image n m ((U : Matrix (Fin n) (Fin n) ℝ) * G ω))
        (CanonicalLaw.ambientLaw n m hmn) P ∧
      HasLaw (fun ω => rotateSubspace n U
        (MatrixImage.image n m (G ω)))
        (CanonicalLaw.ambientLaw n m hmn) P := by
  have h := realization_image_law_rank_rotation n m hmn P G hGMeas hG
  rw [imageLaw_eq_canonical n m hmn] at h
  exact h

/-- Empty-column images are the zero subspace at EVERY matrix outcome. -/
theorem image_zero_columns (n : ℕ) (A : Gaussian.RealMatrix n 0) :
    MatrixImage.image n 0 A = ⊥ := by
  have hA : A = 0 := Subsingleton.elim _ _
  rw [hA]
  simp [MatrixImage.image]

/-- Full-square Gaussian image is the entire ambient space almost surely. -/
theorem ae_image_full_of_hasLaw {Ω : Type u} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {G : Ω → Gaussian.RealMatrix n n}
    (hG : HasLaw G (Gaussian.law n n) P) :
    ∀ᵐ ω ∂P, MatrixImage.image n n (G ω) = ⊤ := by
  filter_upwards [ae_finrank_image_of_hasLaw (le_refl n) hG] with ω hω
  exact CanonicalLaw.rank_full_eq_top n
    ⟨MatrixImage.image n n (G ω), hω⟩

/-- The actual zero-column Gaussian image probability is Dirac at zero. -/
theorem imageLaw_zero (n : ℕ) : imageLaw n 0 = Measure.dirac ⊥ := by
  rw [imageLaw_eq_canonical n 0 (Nat.zero_le n),
    CanonicalLaw.ambient_zero]

/-- The actual full-square Gaussian image probability is Dirac at the whole space. -/
theorem imageLaw_full (n : ℕ) : imageLaw n n = Measure.dirac ⊤ := by
  rw [imageLaw_eq_canonical n n le_rfl,
    CanonicalLaw.ambient_full]

end NumStability.HDP.RealSubspace.GaussianSpan
