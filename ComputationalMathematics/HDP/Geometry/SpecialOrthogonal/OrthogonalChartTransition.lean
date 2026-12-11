import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalLocalChart

/-!
# Analytic ambient orthogonal charts and fixed-skew transitions

The actual implicit chart restricts to an open analytic chart. Analytic order
provides one open neighborhood on which all orders of smoothness hold. The
fixed-skew transition formula is smooth throughout the first chart's level
slice. These results apply to every natural dimension, including zero.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology ContDiff
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalChartTransition
open OrthogonalLinearization OrthogonalConstraintCalculus SymmetricConstraintCalculus
  OrthogonalLocalFiber OrthogonalFixedSkew

/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  Matrix.finiteDimensional
local instance matrixCompleteSpace (n : ℕ) : CompleteSpace (Mat n) := by
  let : ProperSpace (Mat n) := FiniteDimensional.proper ℝ (Mat n)
  infer_instance
local instance symmetricCompleteSpace (n : ℕ) : CompleteSpace (Sym n) := by
  let : ProperSpace (Sym n) := FiniteDimensional.proper ℝ (Sym n)
  infer_instance

/-- The genuine constraint is analytic, including dimension zero. -/
theorem contDiff_omega_symmetricConstraint (n : ℕ) :
    ContDiff ℝ ω (symmetricConstraint : Mat n → Sym n) :=
  (symmetrizeCLM n).contDiff.comp ((transposeCLM n).contDiff.mul contDiff_id)

/-- A restriction of the genuine implicit chart has an analytic inverse on its
whole open target. Its forward map remains the original constraint paired with
the chosen affine kernel projection. -/
theorem exists_analytic_ambient_chart {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ χ : OpenPartialHomeomorph (Mat n) (Sym n × (derivative A).ker),
      (∀ B, (χ B).1 = symmetricConstraint B) ∧
      χ A = (symmetricConstraint A, 0) ∧ A ∈ χ.source ∧
      ContDiff ℝ ω (χ : Mat n → Sym n × (derivative A).ker) ∧
      ContDiffOn ℝ ω χ.symm χ.target := by
  let f : Mat n → Sym n := symmetricConstraint
  let d : Mat n →L[ℝ] Sym n := derivative A
  have hf : HasStrictFDerivAt f d A := hasStrictFDerivAt_symmetricConstraint A
  have hd : d.range = ⊤ := derivative_range A hA
  have hker : d.ker.ClosedComplemented := d.ker_closedComplemented_of_finiteDimensional_range
  let φ := hf.implicitFunctionDataOfComplemented f d hd hker
  let χ₀ := φ.toOpenPartialHomeomorph
  have hforward : ContDiff ℝ ω (χ₀ : Mat n → Sym n × d.ker) := by
    change ContDiff ℝ ω (fun B : Mat n => (f B, Classical.choose hker (B - A)))
    exact (contDiff_omega_symmetricConstraint n).prodMk
      ((Classical.choose hker).contDiff.comp (contDiff_id.sub contDiff_const))
  have hpoint : χ₀ A = (f A, 0) := by
    change (f A, Classical.choose hker (A - A)) = (f A, 0)
    simp
  have hsource₀ : A ∈ χ₀.source := φ.pt_mem_toOpenPartialHomeomorph_source
  have hinverse : ContDiffAt ℝ ω χ₀.symm (χ₀ A) := by
    have hl : ContDiffAt ℝ ω φ.leftFun φ.pt :=
      (contDiff_omega_symmetricConstraint n).contDiffAt
    have hr : ContDiffAt ℝ ω φ.rightFun φ.pt := by
      change ContDiffAt ℝ ω (fun B : Mat n => Classical.choose hker (B - A)) A
      exact ((Classical.choose hker).contDiff.comp
        (contDiff_id.sub contDiff_const)).contDiffAt
    exact φ.contDiffAt_implicitFunction hl hr (by simp)
  have hω : (ω : WithTop ℕ∞) ≠ ∞ := by simp
  let χ := χ₀.restrContDiff ℝ ω hω
  have hsource : A ∈ χ.source := by
    change A ∈ χ₀.source ∧ ContDiffAt ℝ ω χ₀ A ∧ ContDiffAt ℝ ω χ₀.symm (χ₀ A)
    exact ⟨hsource₀, hforward.contDiffAt, hinverse⟩
  refine ⟨χ, ?_, ?_, hsource, ?_, ?_⟩
  · intro B
    rfl
  · exact hpoint
  · exact hforward
  · exact χ₀.contDiffOn_restrContDiff_target ℝ hω

/-- The actual ambient formula for changing fixed-skew coordinates is smooth
on the first chart's fixed-level target slice. Restricting further to a chart
overlap preserves this smoothness. -/
theorem contDiffOn_fixedSkew_transition {n : ℕ}
    (A B : Matrix.orthogonalGroup (Fin n) ℝ)
    (χA : OpenPartialHomeomorph (Mat n) (Sym n × (derivative (A : Mat n)).ker))
    (χB : OpenPartialHomeomorph (Mat n) (Sym n × (derivative (B : Mat n)).ker))
    (hA : ContDiffOn ℝ ∞ χA.symm χA.target)
    (hB : ContDiff ℝ ∞ (χB : Mat n → Sym n × (derivative (B : Mat n)).ker)) :
    ContDiffOn ℝ ∞
      (fun K : Skew n => (skewKernelContinuousEquiv (B : Mat n) B.property).symm
        (χB (χA.symm (symmetricConstraint (A : Mat n),
          skewKernelContinuousEquiv (A : Mat n) A.property K))).2)
      {K | (symmetricConstraint (A : Mat n),
        skewKernelContinuousEquiv (A : Mat n) A.property K) ∈ χA.target} := by
  let eA := skewKernelContinuousEquiv (A : Mat n) A.property
  let eB := skewKernelContinuousEquiv (B : Mat n) B.property
  let slice : Skew n → Sym n × (derivative (A : Mat n)).ker :=
    fun K => (symmetricConstraint (A : Mat n), eA K)
  have hs : ContDiff ℝ ∞ slice := contDiff_const.prodMk eA.contDiff
  have hg : ContDiffOn ℝ ∞ (χA.symm ∘ slice) (slice ⁻¹' χA.target) :=
    hA.comp hs.contDiffOn (fun _ h => h)
  have ht := eB.symm.contDiff.comp_contDiffOn ((hB.comp_contDiffOn hg).snd)
  simpa only [Function.comp_apply] using! ht

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalChartTransition
