import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothAtlas
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrientationRepair

/-!
# Smooth atlas on the actual special orthogonal group

The existing special orthogonal carrier is homeomorphic, by the identity on
matrix entries, to an open subset of the actual orthogonal group. Its inherited
smooth atlas transports back to that same carrier. The existing
`Frobenius.frobeniusTopology_eq` identifies its matrix-subtype topology with the
named Frobenius topology. Every natural dimension is included, and the manifold
results use the chosen charted-space structure explicitly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalSmoothAtlas
open OrthogonalLinearization OrthogonalFixedSkew

/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra

/-- The determinant-one locus is open in the actual orthogonal group. -/
theorem detOne_isOpen (n : ℕ) :
    IsOpen {U : Matrix.orthogonalGroup (Fin n) ℝ | (U : Mat n).det = 1} := by
  have hset : {U : Matrix.orthogonalGroup (Fin n) ℝ | (U : Mat n).det = 1} =
      {U : Matrix.orthogonalGroup (Fin n) ℝ | 0 < (U : Mat n).det} := by
    ext U
    rcases Frobenius.orthogonal_det_cases n U with h | h <;> norm_num [h]
  rw [hset]
  exact isOpen_lt continuous_const continuous_subtype_val.matrix_det

/-- This open set is a genuine subset of actual O(n), with inherited topology. -/
def detOneOpen (n : ℕ) : TopologicalSpace.Opens (Matrix.orthogonalGroup (Fin n) ℝ) :=
  ⟨{U | (U : Mat n).det = 1}, detOne_isOpen n⟩

/-- The existing SO carrier and the open locus have identical underlying
matrices in both directions. -/
def soHomeomorph (n : ℕ) : Frobenius.SpecialOrthogonal n ≃ₜ detOneOpen n where
  toFun A := ⟨Frobenius.toO n A, (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2⟩
  invFun U := ⟨(U : Matrix.orthogonalGroup (Fin n) ℝ).val,
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(U : Matrix.orthogonalGroup (Fin n) ℝ).property, U.property⟩⟩
  left_inv A := by apply Subtype.ext; rfl
  right_inv U := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

@[simp] theorem soHomeomorph_val (n : ℕ) (A : Frobenius.SpecialOrthogonal n) :
    (((soHomeomorph n A : detOneOpen n) : Matrix.orthogonalGroup (Fin n) ℝ) : Mat n) =
      A.val := rfl

/-- The existing determinant-one inclusion is an open embedding. -/
theorem toO_isOpenEmbedding (n : ℕ) : Topology.IsOpenEmbedding (Frobenius.toO n) := by
  exact (detOneOpen n).isOpen.isOpenEmbedding_subtypeVal.comp (soHomeomorph n).isOpenEmbedding

/-- Total homeomorphism transport preserves actual overlap maps and their
source sets exactly, rather than merely agreeing near a base point. -/
theorem transported_transition_eq {n : ℕ}
    (c d : OpenPartialHomeomorph (detOneOpen n) (Skew n)) :
    ((soHomeomorph n).transOpenPartialHomeomorph c).symm.trans
      ((soHomeomorph n).transOpenPartialHomeomorph d) = c.symm.trans d := by
  apply OpenPartialHomeomorph.ext
  · intro K
    change d (soHomeomorph n ((soHomeomorph n).symm (c.symm K))) = d (c.symm K)
    rw [(soHomeomorph n).apply_symm_apply]
  · intro K
    change c (soHomeomorph n ((soHomeomorph n).symm (d.symm K))) = c (d.symm K)
    rw [(soHomeomorph n).apply_symm_apply]
  · ext K
    change (K ∈ c.target ∧
      soHomeomorph n ((soHomeomorph n).symm (c.symm K)) ∈ d.source) ↔
      (K ∈ c.target ∧ c.symm K ∈ d.source)
    rw [(soHomeomorph n).apply_symm_apply]

/-- The inherited open-subset atlas is transported to the existing SO carrier.
The orthogonal atlas is supplied explicitly and remains the same throughout. -/
@[instance_reducible]
def chosenChartedSpace (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  letI := OrthogonalSmoothAtlas.chosenChartedSpace n
  { atlas := (fun c : OpenPartialHomeomorph (detOneOpen n) (Skew n) =>
      (soHomeomorph n).transOpenPartialHomeomorph c) '' atlas (Skew n) (detOneOpen n)
    chartAt A := (soHomeomorph n).transOpenPartialHomeomorph
      (chartAt (Skew n) (soHomeomorph n A))
    mem_chart_source A := by
      change soHomeomorph n A ∈ (chartAt (Skew n) (soHomeomorph n A)).source
      exact mem_chart_source (Skew n) (soHomeomorph n A)
    chart_mem_atlas A :=
      ⟨chartAt (Skew n) (soHomeomorph n A), chart_mem_atlas (Skew n) (soHomeomorph n A), rfl⟩ }

/-- The actual special orthogonal group is smooth in this explicitly named
inherited atlas, including dimension zero. -/
theorem isManifold (n : ℕ) :
    letI := chosenChartedSpace n
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) := by
  let := OrthogonalSmoothAtlas.chosenChartedSpace n
  let := OrthogonalSmoothAtlas.isManifold n
  let := chosenChartedSpace n
  apply isManifold_of_contDiffOn (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n)
  rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
  rw [transported_transition_eq]
  have hh := (contDiffGroupoid ∞ (𝓘(ℝ, Skew n))).compatible hc hd
  exact (mem_groupoid_of_pregroupoid.mp hh).1

/-- Compatibility is on the same actual SO carrier and the same chosen atlas. -/
theorem hasGroupoid (n : ℕ) :
    letI := chosenChartedSpace n
    HasGroupoid (Frobenius.SpecialOrthogonal n) (contDiffGroupoid ∞ (𝓘(ℝ, Skew n))) := by
  let := chosenChartedSpace n
  let := isManifold n
  infer_instance

end NumStability.HDP.Geometry.SpecialOrthogonal.SpecialOrthogonalSmoothAtlas
