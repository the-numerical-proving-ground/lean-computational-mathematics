import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.SymmetricConstraintCalculus
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Local implicit parametrization of actual orthogonal matrices

The actual symmetric-codomain map B ↦ BᵀB has an onto strict derivative at
orthogonal A. The pinned implicit function theorem gives its local fibers,
including all natural dimensions. No global manifold or Ricci claim is made.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology ContDiff
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalLocalFiber
open OrthogonalLinearization SymmetricConstraintCalculus
/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  Matrix.finiteDimensional
local instance matrixCompleteSpace (n : ℕ) : CompleteSpace (Mat n) := by
  let : ProperSpace (Mat n) := FiniteDimensional.proper ℝ (Mat n)
  infer_instance
local instance symmetricCompleteSpace (n : ℕ) : CompleteSpace (Sym n) := by
  let : ProperSpace (Sym n) := FiniteDimensional.proper ℝ (Sym n)
  infer_instance

/-- The actual continuous linear derivative of the symmetric constraint. -/
def derivative {n : ℕ} (A : Mat n) : Mat n →L[ℝ] Sym n :=
  (symmetrizeCLM n).comp (orthogonalityLinearization A).toContinuousLinearMap

/-- Onto-ness expressed in the form required by the pinned implicit theorem. -/
theorem derivative_range {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) : (derivative A).range = ⊤ :=
  LinearMap.range_eq_top_of_surjective _ (symmetric_derivative_surjective A hA)

/-- The genuine local orthogonal fiber has its actual kernel as parameter
space. Every nearby orthogonal matrix is represented, and the parameter
map is smooth with derivative the actual kernel inclusion. -/
theorem exists_local_fiber {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ (χ : OpenPartialHomeomorph (Mat n) (Sym n × (derivative A).ker))
      (g : (derivative A).ker → Mat n),
      (∀ B, (χ B).1 = symmetricConstraint B) ∧
      χ A = (symmetricConstraint A, 0) ∧ A ∈ χ.source ∧
      g 0 = A ∧
      HasStrictFDerivAt g (derivative A).ker.subtypeL 0 ∧
      ContDiffAt ℝ ∞ g 0 ∧
      (∀ᶠ z in 𝓝 (0 : (derivative A).ker),
        g z ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      (∀ᶠ B in 𝓝 A, B ∈ Matrix.orthogonalGroup (Fin n) ℝ →
        ∃ z : (derivative A).ker, g z = B) := by
  let f : Mat n → Sym n := symmetricConstraint
  let d : Mat n →L[ℝ] Sym n := derivative A
  have hf : HasStrictFDerivAt f d A := hasStrictFDerivAt_symmetricConstraint A
  have hd : d.range = ⊤ := derivative_range A hA
  let χ := hf.implicitToOpenPartialHomeomorph f d hd
  let g : d.ker → Mat n := hf.implicitFunction f d hd (f A)
  have hker : d.ker.ClosedComplemented := d.ker_closedComplemented_of_finiteDimensional_range
  let φ := hf.implicitFunctionDataOfComplemented f d hd hker
  have hleft : ContDiffAt ℝ ∞ φ.leftFun φ.pt :=
    (contDiff_symmetricConstraint n).contDiffAt
  have hright : ContDiffAt ℝ ∞ φ.rightFun φ.pt := by
    change ContDiffAt ℝ ∞ (fun B : Mat n => Classical.choose hker (B - A)) A
    exact ((Classical.choose hker).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hφ := φ.contDiffAt_implicitFunction hleft hright (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hφpoint : φ.prodFun φ.pt = (f A, 0) := by
    simp [φ, HasStrictFDerivAt.implicitFunctionDataOfComplemented, ImplicitFunctionData.prodFun]
  rw [hφpoint] at hφ
  have hgSmooth : ContDiffAt ℝ ∞ g 0 := by
    have hp : ContDiffAt ℝ ∞ (fun z : d.ker => (f A, z)) 0 :=
      contDiffAt_const.prodMk contDiffAt_id
    convert! hφ.comp 0 hp using 1
  refine ⟨χ, g, ?_, ?_, ?_, ?_, ?_, hgSmooth, ?_, ?_⟩
  · intro B
    exact hf.implicitToOpenPartialHomeomorph_fst hd B
  · exact hf.implicitToOpenPartialHomeomorph_self hd
  · exact hf.mem_implicitToOpenPartialHomeomorph_source hd
  · exact hf.implicitFunction_apply_image hd
  · exact hf.to_implicitFunction hd
  · have hpair : Tendsto (fun z : d.ker => (f A, z)) (𝓝 0) (𝓝 (f A, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hlevel := hpair.eventually (hf.map_implicitFunction_eq hd)
    filter_upwards [hlevel] with z hz
    apply (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr
    have hh := congrArg Subtype.val hz
    have hh' : (g z).transpose * g z = A.transpose * A := by
      simpa only [f, symmetricConstraint_val] using hh
    exact hh'.trans ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA)
  · have hreconstruct := hf.eq_implicitFunction hd
    filter_upwards [hreconstruct] with B hB hBO
    have hlevel : f B = f A := by
      apply Subtype.ext
      change (symmetricConstraint B).val = (symmetricConstraint A).val
      rw [symmetricConstraint_val, symmetricConstraint_val,
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hBO,
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA]
    refine ⟨(χ B).2, ?_⟩
    simpa only [hlevel] using hB

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalLocalFiber
