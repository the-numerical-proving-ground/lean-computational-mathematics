import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrientationRepair
import ComputationalMathematics.HDP.Geometry.Grassmannian.CanonicalProbability
import Mathlib.Tactic

/-!
# Special-orthogonal orbits of actual Euclidean subspaces

Equally-dimensional subspaces are related by an ambient orthogonal isometry.
A coordinate reflection in the reference stabilizer corrects the determinant,
giving special-orthogonal transitivity for every positive ambient dimension and
every rank from zero to full rank. This does not identify a quotient stabilizer.

The literal reference orbit is measurable. Actual special-orthogonal Haar
probability has the complete existing canonical orthogonal-invariant ambient
and intrinsic subspace laws under this orbit, including dimension one and both
extreme ranks. The construction stores actual unoriented subspaces throughout.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open NumStability NumStability.RealProjection NumStability.EuclideanProjection
open NumStability.HDP.Geometry.SpecialOrthogonal
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
namespace NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit

/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance soMeasurable (n : ℕ) : MeasurableSpace (Frobenius.SpecialOrthogonal n) :=
  Frobenius.frobeniusBorel n
local instance soBorel (n : ℕ) : BorelSpace (Frobenius.SpecialOrthogonal n) :=
  ⟨Frobenius.frobeniusBorel_eq n⟩
/-- Subspaces of `ℝⁿ` carry the σ-algebra `subspaceBorel n`. -/
local instance ambientMeasurable (n : ℕ) : MeasurableSpace (Subspace n) := subspaceBorel n
/-- The Grassmannian carries the σ-algebra `grassmannBorel n m`. -/
local instance intrinsicMeasurable (n m : ℕ) : MeasurableSpace (Grassmannian n m) :=
  grassmannBorel n m


lemma rotate_rank (n : ℕ) (U : RealOrthogonalGroup n) (E : Subspace n) :
    Module.finrank ℝ (rotateSubspace n U E) = Module.finrank ℝ E := by
  exact (orthogonalGroupEuclideanLinearIsometryEquiv n U).toLinearEquiv.finrank_map_eq E

lemma rotate_one (n : ℕ) (E : Subspace n) : rotateSubspace n 1 E = E := by
  simp [rotateSubspace, Matrix.toLpLin_one]

lemma rotate_mul (n : ℕ) (U V : RealOrthogonalGroup n) (E : Subspace n) :
    rotateSubspace n (U * V) E = rotateSubspace n U (rotateSubspace n V E) := by
  change E.map (Matrix.toEuclideanLin ((U : Matrix (Fin n) (Fin n) ℝ) *
    (V : Matrix (Fin n) (Fin n) ℝ))) = _
  rw [Matrix.toLpLin_mul_same, Submodule.map_comp]
  rfl

/-- Forward action on the actual fixed-rank Grassmannian, including rank0/full. -/
def act (n m : ℕ) (A : Frobenius.SpecialOrthogonal n) (E : Grassmannian n m) :
    Grassmannian n m :=
  ⟨rotateSubspace n (toO n A) E.val, (rotate_rank n _ _).trans E.property⟩

@[simp] lemma act_val (n m : ℕ) (A : Frobenius.SpecialOrthogonal n) (E : Grassmannian n m) :
    (act n m A E).val = rotateSubspace n (toO n A) E.val := rfl

lemma act_one (n m : ℕ) (E : Grassmannian n m) : act n m 1 E = E := by
  apply Subtype.ext
  exact rotate_one n E.val

lemma act_mul (n m : ℕ) (A B : Frobenius.SpecialOrthogonal n) (E : Grassmannian n m) :
    act n m (A * B) E = act n m A (act n m B E) := by
  apply Subtype.ext
  exact rotate_mul n (toO n A) (toO n B) E.val

/-- Extend an isometry of equally-dimensional subspaces to the whole ambient
Euclidean space. This is genuine O(n) transitivity, not an input hypothesis. -/
theorem orthogonal_transitive (n : ℕ) (E F' : Subspace n)
    (hDim : Module.finrank ℝ E = Module.finrank ℝ F') :
    ∃ U : RealOrthogonalGroup n, rotateSubspace n U E = F' := by
  let e : E ≃ₗᵢ[ℝ] F' :=
    (stdOrthonormalBasis ℝ E).repr.trans
      ((stdOrthonormalBasis ℝ F').reindex (finCongr hDim.symm)).repr.symm
  let L : E →ₗᵢ[ℝ] Euclidean n := F'.subtypeₗᵢ.comp e.toLinearIsometry
  have hs : Function.Surjective L.extend :=
    (LinearMap.injective_iff_surjective).mp L.extend.injective
  let T : Euclidean n ≃ₗᵢ[ℝ] Euclidean n := LinearIsometryEquiv.ofSurjective L.extend hs
  let U := orthogonalGroupOfEuclideanLinearIsometryEquiv n T
  have hext (x : E) : Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ) x = (e x).val := by
    rw [orthogonalGroupOfEuclideanLinearIsometryEquiv_apply]
    change L.extend x = L x
    exact L.extend_apply x
  refine ⟨U, ?_⟩
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    rw [← show ((⟨x,hx⟩ : E) : Euclidean n) = x from rfl, hext]
    exact (e ⟨x,hx⟩).property
  · intro y hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    apply Submodule.mem_map.mpr
    refine ⟨x.val, x.property, ?_⟩
    rw [hext, hx]

/-- The unchanged canonical coordinate reference is defined in every allowed rank. -/
def reference (n m : ℕ) (hmn : m ≤ n) : Grassmannian n m :=
  CanonicalLaw.sample n m hmn 1

lemma reference_projection (n m : ℕ) (hmn : m ≤ n) :
    subspaceProjectionMatrix n (reference n m hmn).val =
      coordinateProjectionMatrix (firstCoordinates n m hmn) := by
  change subspaceProjectionMatrix n (canonicalHaarSubspace (firstCoordinates n m hmn) 1) = _
  rw [canonicalHaarSubspace_projection]
  simp [conjugatedCoordinateProjectionMatrix]

/-- This reflection preserves EVERY coordinate subspace, so no exclusion of
m=0 or m=n and no false connected-block stabilizer assertion is needed. -/
lemma reflection_fixes_reference (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    rotateSubspace n (reflection n hn) (reference n m hmn).val =
      (reference n m hmn).val := by
  apply subspaceProjectionMatrix_injective n
  have h := projectionMatrix_forwardInverseRotation n (reflection n hn)
    (reference n m hmn).val
  rw [reflection_inv, reference_projection] at h
  rw [h, reference_projection]
  change (reflectionMatrix n hn).transpose *
    coordinateProjectionMatrix (firstCoordinates n m hmn) * reflectionMatrix n hn = _
  simp only [reflectionMatrix, coordinateProjectionMatrix,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = (⟨0, hn⟩ : Fin n) <;>
      by_cases hm : i ∈ firstCoordinates n m hmn <;> simp_all [Matrix.diagonal]
  · simp [Matrix.diagonal, hij]

/-- Every actual Grassmannian point is the image of the reference under SO(n).
The determinant correction occurs in the reference stabilizer on the RIGHT. -/
theorem reference_orbit_surjective (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n)
    (E : Grassmannian n m) : ∃ A : Frobenius.SpecialOrthogonal n, act n m A (reference n m hmn) = E := by
  obtain ⟨U, hU⟩ := orthogonal_transitive n (reference n m hmn).val E.val
    ((reference n m hmn).property.trans E.property.symm)
  rcases orthogonal_det_cases n U with hd | hd
  · let A : Frobenius.SpecialOrthogonal n := ⟨U.val, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨U.property, hd⟩⟩
    exact ⟨A, Subtype.ext hU⟩
  · let V : RealOrthogonalGroup n := U * reflection n hn
    have hV : (V : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
      change ((U : Matrix (Fin n) (Fin n) ℝ) *
        (reflection n hn : Matrix (Fin n) (Fin n) ℝ)).det = 1
      rw [Matrix.det_mul, hd, reflection_det]
      norm_num
    let A : Frobenius.SpecialOrthogonal n := ⟨V.val, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨V.property, hV⟩⟩
    refine ⟨A, Subtype.ext ?_⟩
    change rotateSubspace n (U * reflection n hn) (reference n m hmn).val = E.val
    rw [rotate_mul, reflection_fixes_reference, hU]

/-- Full SO transitivity, all positive n and all ranks0<=m<=n. -/
theorem specialOrthogonal_transitive (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n)
    (E F' : Grassmannian n m) : ∃ A : Frobenius.SpecialOrthogonal n, act n m A E = F' := by
  obtain ⟨U, hU⟩ := reference_orbit_surjective n m hn hmn E
  obtain ⟨V, hV⟩ := reference_orbit_surjective n m hn hmn F'
  refine ⟨V * U⁻¹, ?_⟩
  rw [← hU, ← act_mul]
  simpa only [inv_mul_cancel_right] using hV

/-- Every SO sample of the rank-zero reference is literally the zero subspace. -/
lemma zero_rank_endpoint (n : ℕ) (A : Frobenius.SpecialOrthogonal n) :
    act n 0 A (reference n 0 (Nat.zero_le n)) = CanonicalLaw.zeroGrass n := by
  apply Subtype.ext
  exact CanonicalLaw.rank_zero_eq_bot n _

/-- Every SO sample of the full-rank reference is literally the ambient space. -/
lemma full_rank_endpoint (n : ℕ) (A : Frobenius.SpecialOrthogonal n) :
    act n n A (reference n n le_rfl) = CanonicalLaw.fullGrass n := by
  apply Subtype.ext
  exact CanonicalLaw.rank_full_eq_top n _

/-- Positive dimension one is retained and realized by an actual SO element. -/
lemma dimension_one_endpoint :
    ∃ A : Frobenius.SpecialOrthogonal 1,
      act 1 1 A (reference 1 1 le_rfl) = CanonicalLaw.fullGrass 1 := by
  exact ⟨1, full_rank_endpoint 1 1⟩

lemma orientationRepair_reference (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n)
    (U : RealOrthogonalGroup n) :
    (act n m (orientationRepair n hn U) (reference n m hmn)).val =
      rotateSubspace n U (reference n m hmn).val := by
  by_cases h : (U : Matrix (Fin n) (Fin n) ℝ).det = 1
  · simp [orientationRepair, h, act, toO]
  · change rotateSubspace n (toO n (orientationRepair n hn U)) _ = _
    have hv : toO n (orientationRepair n hn U) = U * reflection n hn := by
      apply Subtype.ext
      simp [orientationRepair, h, toO]
    rw [hv, rotate_mul, reflection_fixes_reference]

/-- Forward rotation is the existing transpose-conjugated canonical sample at
U inverse. This keeps the actual canonical O-law producer unchanged. -/
lemma forward_reference_eq_inverse_sample (n m : ℕ) (hmn : m ≤ n)
    (U : RealOrthogonalGroup n) :
    rotateSubspace n U (reference n m hmn).val =
      canonicalHaarSubspace (firstCoordinates n m hmn) U⁻¹ := by
  apply subspaceProjectionMatrix_injective n
  have h := projectionMatrix_forwardInverseRotation n U⁻¹ (reference n m hmn).val
  rw [inv_inv, reference_projection] at h
  rw [h, canonicalHaarSubspace_projection]
  rfl

lemma forward_reference_measurable (n m : ℕ) (hmn : m ≤ n) :
    Measurable (fun U : RealOrthogonalGroup n => rotateSubspace n U (reference n m hmn).val) := by
  simp_rw [forward_reference_eq_inverse_sample]
  exact (measurable_canonicalHaarSubspace _).comp measurable_inv

lemma orbit_ambient_measurable (n m : ℕ) (hmn : m ≤ n) :
    Measurable (fun A : Frobenius.SpecialOrthogonal n => (act n m A (reference n m hmn)).val) := by
  have hi : Measurable (toO n) := (continuous_subtype_val.subtype_mk _).measurable
  exact (forward_reference_measurable n m hmn).comp hi

lemma orbit_intrinsic_measurable (n m : ℕ) (hmn : m ≤ n) :
    Measurable (fun A : Frobenius.SpecialOrthogonal n => act n m A (reference n m hmn)) := by
  exact measurable_comap_iff.mpr (orbit_ambient_measurable n m hmn)

/-- Actual SO-Haar orbit has the full ambient canonical O-invariant law,
all n>=1 and ranks0<=m<=n, not just fixed-vector marginals or AE ranks. -/
theorem map_soHaar_orbit_ambient (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    (Frobenius.probabilityHaar n).map
      (fun A => (act n m A (reference n m hmn)).val) = CanonicalLaw.ambientLaw n m hmn := by
  rw [← orientationRepair_haar n hn,
    Measure.map_map (orbit_ambient_measurable n m hmn) (orientationRepair_measurable n hn)]
  have hcomp : (fun A => (act n m A (reference n m hmn)).val) ∘ orientationRepair n hn =
      canonicalHaarSubspace (firstCoordinates n m hmn) ∘ Inv.inv := by
    funext U
    rw [Function.comp_apply, orientationRepair_reference, forward_reference_eq_inverse_sample]
    rfl
  rw [hcomp, ← Measure.map_map (measurable_canonicalHaarSubspace _) measurable_inv,
    normalizedOrthogonalHaar_map_inv]
  rfl

/-- The same full-law equality intrinsically, with the actual projection Borel
sigma-algebra. No arbitrary realization law or invariant-law oracle is data. -/
theorem map_soHaar_orbit_intrinsic (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    (Frobenius.probabilityHaar n).map (fun A => act n m A (reference n m hmn)) =
      CanonicalLaw.intrinsicLaw n m hmn := by
  apply CanonicalLaw.intrinsic_unique n m hmn
  rw [Measure.map_map (CanonicalLaw.measurableEmbedding_val n m).measurable
    (orbit_intrinsic_measurable n m hmn)]
  exact map_soHaar_orbit_ambient n m hn hmn

end NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit
end
