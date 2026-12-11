import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFixedSkew

/-!
# Actual orthogonal local charts in the fixed skew model

The ambient implicit chart restricts to the actual orthogonal subgroup, with
its inherited topology. Its target is an open slice in the fixed skew space.
The result applies to every natural dimension, including zero.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology ContDiff
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalLocalChart
open OrthogonalLinearization SymmetricConstraintCalculus OrthogonalLocalFiber OrthogonalFixedSkew
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  Matrix.finiteDimensional

/-- The actual constraint is constant on the orthogonal subgroup. -/
theorem constraint_eq {n : ℕ} (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    symmetricConstraint (B : Mat n) = symmetricConstraint (A : Mat n) := by
  apply Subtype.ext
  simp only [symmetricConstraint_val,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp B.property,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp A.property]

/-- Every actual orthogonal matrix has an open local chart in the fixed
skew-adjoint model. The source is the ambient implicit-chart source pulled
back to the genuine subgroup subtype; the target is the fixed-level slice.
Forward and inverse formulas are the actual implicit coordinates. -/
theorem exists_local_chart {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ (χ : OpenPartialHomeomorph (Mat n) (Sym n × (derivative (A : Mat n)).ker))
      (c : OpenPartialHomeomorph (Matrix.orthogonalGroup (Fin n) ℝ) (Skew n)),
      (∀ B, (χ B).1 = symmetricConstraint B) ∧
      χ (A : Mat n) = (symmetricConstraint (A : Mat n), 0) ∧
      c.source = {B : Matrix.orthogonalGroup (Fin n) ℝ | (B : Mat n) ∈ χ.source} ∧
      c.target = {K | (symmetricConstraint (A : Mat n),
        skewKernelContinuousEquiv (A : Mat n) A.property K) ∈ χ.target} ∧
      (∀ B, c B = (skewKernelContinuousEquiv (A : Mat n) A.property).symm
        (χ (B : Mat n)).2) ∧
      (∀ K ∈ c.target, (c.symm K : Mat n) = χ.symm
        (symmetricConstraint (A : Mat n),
          skewKernelContinuousEquiv (A : Mat n) A.property K)) ∧
      A ∈ c.source ∧ c A = 0 := by
  classical
  obtain ⟨χ, g, hfst, hχA, hA, _hg0, _hgd, _hgs, _hgo, _hgc⟩ :=
    exists_local_fiber (A : Mat n) A.property
  let e := skewKernelContinuousEquiv (A : Mat n) A.property
  let fA := symmetricConstraint (A : Mat n)
  let U : Set (Matrix.orthogonalGroup (Fin n) ℝ) := {B | (B : Mat n) ∈ χ.source}
  let V : Set (Skew n) := {K | (fA, e K) ∈ χ.target}
  let slice : Skew n → Sym n × (derivative (A : Mat n)).ker := fun K => (fA, e K)
  have hs : Continuous slice := continuous_const.prodMk e.continuous
  have hlevel (K : Skew n) (hK : K ∈ V) :
      χ.symm (slice K) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    have hr := congrArg Prod.fst (χ.right_inv hK)
    rw [hfst] at hr
    apply (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr
    have hh := congrArg Subtype.val hr
    have hh' : (χ.symm (slice K)).transpose * χ.symm (slice K) =
        (A : Mat n).transpose * (A : Mat n) := by
      simpa only [slice, fA, symmetricConstraint_val] using hh
    exact hh'.trans ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp A.property)
  let inv : Skew n → Matrix.orthogonalGroup (Fin n) ℝ := fun K =>
    if hK : K ∈ V then ⟨χ.symm (slice K), hlevel K hK⟩ else A
  have hinv (K : Skew n) (hK : K ∈ V) :
      (inv K : Mat n) = χ.symm (slice K) := by simp only [inv, dite_eq_left hK]
  have hpair (B : Matrix.orthogonalGroup (Fin n) ℝ) :
      slice (e.symm (χ (B : Mat n)).2) = χ (B : Mat n) := by
    apply Prod.ext
    · exact (constraint_eq A B).symm.trans (hfst (B : Mat n)).symm
    · exact e.apply_symm_apply _
  let c : OpenPartialHomeomorph (Matrix.orthogonalGroup (Fin n) ℝ) (Skew n) :=
    { toFun := fun B => e.symm (χ (B : Mat n)).2
      invFun := inv
      source := U
      target := V
      map_source' := by
        intro B hB
        change slice (e.symm (χ (B : Mat n)).2) ∈ χ.target
        rw [hpair]
        exact χ.map_source hB
      map_target' := by
        intro K hK
        change (inv K : Mat n) ∈ χ.source
        rw [hinv K hK]
        exact χ.map_target hK
      left_inv' := by
        intro B hB
        apply Subtype.ext
        have hv : e.symm (χ (B : Mat n)).2 ∈ V := by
          change slice (e.symm (χ (B : Mat n)).2) ∈ χ.target
          rw [hpair]
          exact χ.map_source hB
        rw [hinv _ hv, hpair]
        exact χ.left_inv hB
      right_inv' := by
        intro K hK
        rw [hinv K hK, χ.right_inv hK]
        exact e.symm_apply_apply K
      open_source := χ.open_source.preimage continuous_subtype_val
      open_target := χ.open_target.preimage hs
      continuousOn_toFun := e.symm.continuous.comp_continuousOn
        ((χ.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).snd)
      continuousOn_invFun := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        apply Continuous.subtype_mk
        have hc : ContinuousOn (fun K => χ.symm (slice K)) V :=
          χ.continuousOn_symm.comp hs.continuousOn (fun _ h => h)
        have hc' := continuousOn_iff_continuous_domRestrict.mp hc
        exact hc'.congr (fun K => (hinv K.val K.property).symm) }
  refine ⟨χ, c, hfst, hχA, rfl, rfl, (fun _ => rfl), ?_, hA, ?_⟩
  · intro K hK
    exact hinv K hK
  · change e.symm (χ (A : Mat n)).2 = 0
    rw [hχA]
    exact e.symm.map_zero

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalLocalChart
