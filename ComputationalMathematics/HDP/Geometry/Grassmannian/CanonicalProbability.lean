import ComputationalMathematics.HDP.Geometry.Grassmannian.HaarLaw
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionLaw
import ComputationalMathematics.HDP.Matrix.Projection.HaarLawUniqueness
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Canonical probability on Euclidean subspaces

Ambient orthogonally invariant laws supported on a fixed rank are unique.
Pointwise Haar samples define the intrinsic probability on the corresponding
Grassmannian, and its full law characterizes uniform measurable realizations.
The zero-rank and full-rank laws are Dirac measures in every finite dimension.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open NumStability.RealProjection NumStability.EuclideanProjection
open NumStability.HDP.Matrix.Projection
namespace NumStability.HDP.RealSubspace.CanonicalLaw
/-- The Borel σ-algebra `subspaceBorel n` on subspaces of `n`-dimensional Euclidean space. -/
local instance (n : ℕ) : MeasurableSpace (Subspace n) := subspaceBorel n
/-- The Borel σ-algebra `grassmannBorel n m` on the Grassmannian of `m`-dimensional
subspaces. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

/-- Equality of image laws reflects equality when domain events are exactly
pullbacks. No topological embedding or function injectivity is assumed. -/
lemma measure_eq_of_comap {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] (f : α → β) (hσ : mα = mβ.comap f)
    {μ ν : Measure α} (hmap : μ.map f = ν.map f) : μ = ν := by
  have hf : Measurable f := by rw [hσ]; exact comap_measurable f
  apply Measure.ext
  intro s hs
  have hs' : MeasurableSet[mβ.comap f] s := by rwa [← hσ]
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  calc
    μ (f ⁻¹' t) = μ.map f t := (Measure.map_apply hf ht).symm
    _ = ν.map f t := congrArg (fun ρ : Measure β => ρ t) hmap
    _ = ν (f ⁻¹' t) := Measure.map_apply hf ht

/-- Ambient subspace measures agree when their complete projection-matrix image laws agree. -/
lemma ambient_measure_eq (n : ℕ) {μ ν : Measure (Subspace n)}
    (h : μ.map (subspaceProjectionMatrix n) = ν.map (subspaceProjectionMatrix n)) : μ = ν :=
  measure_eq_of_comap _ (subspaceBorel_eq_projectionMatrixComap n) h

/-- Intrinsic Grassmannian measures agree when their complete ambient image laws agree. -/
lemma intrinsic_measure_eq (n m : ℕ) {μ ν : Measure (Grassmannian n m)}
    (h : μ.map Subtype.val = ν.map Subtype.val) : μ = ν :=
  measure_eq_of_comap Subtype.val rfl h

/-- The ambient set of subspaces of a specified finite rank is Borel. -/
lemma measurable_rank_stratum (n m : ℕ) :
    MeasurableSet {E : Subspace n | Module.finrank ℝ E = m} := by
  have hSet : {E : Subspace n | Module.finrank ℝ E = m} =
      (subspaceProjectionMatrix n) ⁻¹'
        {P : Matrix (Fin n) (Fin n) ℝ | P.transpose=P ∧ P*P=P ∧ P.rank=m} := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, subspaceProjectionMatrix_transpose,
      subspaceProjectionMatrix_idempotent, subspaceProjectionMatrix_rank, true_and]
  rw [hSet]
  exact (measurableSet_rank_projection n m).preimage (measurable_projectionMatrix_operatorBorel n)

/-- Inclusion of the exact-rank subtype is an actual measurable embedding. -/
lemma measurableEmbedding_val (n m : ℕ) :
    MeasurableEmbedding (Subtype.val : Grassmannian n m → Subspace n) :=
  MeasurableEmbedding.subtype_coe (measurable_rank_stratum n m)

/-- The Haar subspace law has exactly the existing canonical projection-matrix law. -/
lemma projection_map_ambient {n : ℕ} (I : Finset (Fin n)) :
    (canonicalHaarSubspaceLaw I).map (subspaceProjectionMatrix n) = haarProjectionLaw I := by
  rw [canonicalHaarSubspaceLaw, Measure.map_map (measurable_projectionMatrix_operatorBorel n)
    (measurable_canonicalHaarSubspace I)]
  congr 1
  funext U
  exact canonicalHaarSubspace_projection I U

/-- Canonical ambient law in every finite dimension and rank, including zero. -/
abbrev ambientLaw (n m : ℕ) (hmn : m ≤ n) : Measure (Subspace n) :=
  canonicalHaarSubspaceLaw (firstCoordinates n m hmn)

/-- All invariant rank-supported ambient probability laws coincide. -/
theorem ambient_unique (n m : ℕ) (hmn : m ≤ n)
    (ν : Measure (Subspace n)) [IsProbabilityMeasure ν]
    (hInv : ∀ U : NumStability.RealOrthogonalGroup n, ν.map (rotateSubspace n U) = ν)
    (hDim : ∀ᵐ (E : Subspace n) ∂ν, Module.finrank ℝ E = m) : ν = ambientLaw n m hmn := by
  have h := randomSubspace_projection_law n m ν hInv hDim
  let : IsProbabilityMeasure (ν.map (subspaceProjectionMatrix n)) :=
    ν.isProbabilityMeasure_map (measurable_projectionMatrix_operatorBorel n).aemeasurable
  apply ambient_measure_eq n
  rw [projection_map_ambient]
  exact invariant_projectionLaw_eq_haar (firstCoordinates n m hmn) _ h.1
    (by simpa only [firstCoordinates_card] using h.2)

/-- Haar samples lift pointwise into the actual exact-rank subtype. -/
def sample (n m : ℕ) (hmn : m ≤ n) (U : NumStability.RealOrthogonalGroup n) :
    Grassmannian n m :=
  ⟨canonicalHaarSubspace (firstCoordinates n m hmn) U,
    (canonicalHaarSubspace_dimension _ U).trans (firstCoordinates_card n m hmn)⟩

/-- The pointwise exact-rank Haar sample is measurable for the relative Borel structure. -/
lemma measurable_sample (n m : ℕ) (hmn : m ≤ n) : Measurable (sample n m hmn) := by
  apply measurable_comap_iff.mpr
  exact measurable_canonicalHaarSubspace _

/-- Every rank at most the ambient dimension has an actual Grassmannian point. -/
lemma grassmann_nonempty (n m : ℕ) (hmn : m ≤ n) : Nonempty (Grassmannian n m) :=
  ⟨sample n m hmn 1⟩

/-- The intrinsic Haar law uses no null-outcome default or rank correction. -/
def intrinsicLaw (n m : ℕ) (hmn : m ≤ n) : Measure (Grassmannian n m) :=
  (NumStability.normalizedOrthogonalHaar n).map (sample n m hmn)

/-- The pointwise Haar pushforward is a genuine intrinsic probability measure. -/
instance intrinsicLaw_probability (n m : ℕ) (hmn : m ≤ n) :
    IsProbabilityMeasure (intrinsicLaw n m hmn) :=
  Measure.isProbabilityMeasure_map (measurable_sample n m hmn).aemeasurable

/-- The intrinsic Haar probability has the full canonical ambient subspace law. -/
lemma intrinsic_map_val (n m : ℕ) (hmn : m ≤ n) :
    (intrinsicLaw n m hmn).map Subtype.val = ambientLaw n m hmn := by
  rw [intrinsicLaw, Measure.map_map (measurableEmbedding_val n m).measurable
    (measurable_sample n m hmn)]
  rfl

/-- Even without a probability premise, the full ambient lift determines the
intrinsic measure uniquely. -/
theorem intrinsic_unique (n m : ℕ) (hmn : m ≤ n)
    (ν : Measure (Grassmannian n m))
    (h : ν.map Subtype.val = ambientLaw n m hmn) : ν = intrinsicLaw n m hmn :=
  intrinsic_measure_eq n m (h.trans (intrinsic_map_val n m hmn).symm)

/-- A measurable Grassmann-valued realization has measurable ambient inclusion. -/
lemma measurable_observation {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {E : Ω → Grassmannian n m} (hE : Measurable E) :
    Measurable (fun ω => (E ω).val) :=
  (measurableEmbedding_val n m).measurable.comp hE

/-- Full intrinsic and ambient laws characterize the event-invariance
predicate, for every measurable probability-space realization. -/
theorem uniform_iff_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (n m : ℕ) (hmn : m ≤ n) (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Ω → Grassmannian n m) :
    UniformRandomSubspace n m P E ↔ Measurable E ∧
      HasLaw E (intrinsicLaw n m hmn) P ∧
      HasLaw (fun ω => (E ω).val) (ambientLaw n m hmn) P := by
  constructor
  · intro hU
    have hF := measurable_observation hU.1
    have h := uniformRandomSubspace_projectionMatrix_law n m P E hU
    let : IsProbabilityMeasure (P.map (fun ω => subspaceProjectionMatrix n (E ω).val)) :=
      P.isProbabilityMeasure_map h.1.aemeasurable
    have hMatrix := invariant_projectionLaw_eq_haar (firstCoordinates n m hmn)
      (P.map (fun ω => subspaceProjectionMatrix n (E ω).val)) h.2.1
      (by simpa only [firstCoordinates_card] using h.2.2)
    have hAmbient : P.map (fun ω => (E ω).val) = ambientLaw n m hmn := by
      apply ambient_measure_eq n
      rw [Measure.map_map (measurable_projectionMatrix_operatorBorel n) hF,
        projection_map_ambient]
      exact hMatrix
    have hIntrinsic : P.map E = intrinsicLaw n m hmn := by
      apply intrinsic_unique n m hmn
      rw [Measure.map_map (measurableEmbedding_val n m).measurable hU.1]
      exact hAmbient
    exact ⟨hU.1, ⟨hU.1.aemeasurable, hIntrinsic⟩, ⟨hF.aemeasurable, hAmbient⟩⟩
  · rintro ⟨hE, _, hLaw⟩
    have hF := measurable_observation hE
    refine ⟨hE, ?_⟩
    intro U A hA
    have hRot := measurable_rotateSubspace n U
    have hInv : (P.map (fun ω => (E ω).val)).map (rotateSubspace n U) =
        P.map (fun ω => (E ω).val) := by
      rw [hLaw.map_eq]
      exact canonicalHaarSubspaceLaw_invariant _ U
    calc
      P {ω | (E ω).val ∈ A} = (P.map (fun ω => (E ω).val)) A :=
        (Measure.map_apply hF hA).symm
      _ = ((P.map (fun ω => (E ω).val)).map (rotateSubspace n U)) A :=
        (congrArg (fun ρ : Measure (Subspace n) => ρ A) hInv).symm
      _ = P {ω | rotateSubspace n U (E ω).val ∈ A} := by
        rw [Measure.map_apply hRot hA, Measure.map_apply hF (hA.preimage hRot)]
        rfl

/-- A zero-dimensional real Euclidean subspace is the zero subspace. -/
lemma rank_zero_eq_bot (n : ℕ) (E : Grassmannian n 0) : E.val = ⊥ :=
  Submodule.finrank_eq_zero.mp E.property

/-- A full-dimensional real Euclidean subspace is the whole ambient space. -/
lemma rank_full_eq_top (n : ℕ) (E : Grassmannian n n) : E.val = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by simpa only [Euclidean, finrank_euclideanSpace_fin] using E.property)

/-- Actual ambient rank-zero law, including the zero-dimensional universe. -/
theorem ambient_zero (n : ℕ) : ambientLaw n 0 (Nat.zero_le n) = Measure.dirac ⊥ := by
  have hFun : canonicalHaarSubspace (firstCoordinates n 0 (Nat.zero_le n)) =
      fun _ : NumStability.RealOrthogonalGroup n => (⊥ : Subspace n) := by
    funext U
    exact rank_zero_eq_bot n (sample n 0 (Nat.zero_le n) U)
  change (NumStability.normalizedOrthogonalHaar n).map _ = _
  rw [hFun, Measure.map_const, measure_univ, one_smul]

/-- Actual ambient full-rank law, including the zero-dimensional universe. -/
theorem ambient_full (n : ℕ) : ambientLaw n n le_rfl = Measure.dirac ⊤ := by
  have hFun : canonicalHaarSubspace (firstCoordinates n n le_rfl) =
      fun _ : NumStability.RealOrthogonalGroup n => (⊤ : Subspace n) := by
    funext U
    exact rank_full_eq_top n (sample n n le_rfl U)
  change (NumStability.normalizedOrthogonalHaar n).map _ = _
  rw [hFun, Measure.map_const, measure_univ, one_smul]

/-- The unique rank-zero Grassmannian point in every finite dimension. -/
def zeroGrass (n : ℕ) : Grassmannian n 0 := ⟨⊥, by simp⟩
/-- The unique full-rank Grassmannian point in every finite dimension. -/
def fullGrass (n : ℕ) : Grassmannian n n := ⟨⊤, by simp [Euclidean]⟩

/-- The intrinsic rank-zero law is the Dirac probability at the zero subspace. -/
theorem intrinsic_zero (n : ℕ) :
    intrinsicLaw n 0 (Nat.zero_le n) = Measure.dirac (zeroGrass n) := by
  have hFun : sample n 0 (Nat.zero_le n) = fun _ => zeroGrass n := by
    funext U
    exact Subtype.ext (rank_zero_eq_bot n _)
  rw [intrinsicLaw, hFun, Measure.map_const, measure_univ, one_smul]

/-- The intrinsic full-rank law is the Dirac probability at the whole ambient space. -/
theorem intrinsic_full (n : ℕ) :
    intrinsicLaw n n le_rfl = Measure.dirac (fullGrass n) := by
  have hFun : sample n n le_rfl = fun _ => fullGrass n := by
    funext U
    exact Subtype.ext (rank_full_eq_top n _)
  rw [intrinsicLaw, hFun, Measure.map_const, measure_univ, one_smul]

end NumStability.HDP.RealSubspace.CanonicalLaw
end
