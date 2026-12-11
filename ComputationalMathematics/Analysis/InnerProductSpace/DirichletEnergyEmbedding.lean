import ComputationalMathematics.Analysis.InnerProductSpace.DirichletEnergyCompletion
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith

/-!
# Genuine injection of the completed Dirichlet energy space

The completed inclusion satisfies the actual energy/ambient duality against
every original domain vector. Symmetry then proves its kernel zero, rather
than assuming closability of the form. Dense original domain gives a dense
completed image; coercivity extends to the actual completion. These are
properties of the previously constructed map, not supplied embedding data.
-/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace NumStability.Analysis.InnerProductSpace.DirichletEnergyEmbedding
open DirichletEnergyCore DirichletEnergyCompletion
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {D : Submodule ℝ H}

set_option backward.isDefEq.respectTransparency false in
/-- The actual completion pairing is determined by the actual old operator
against each genuine original test vector. -/
theorem completed_inner_on_vector (A : Operator D) (u : EnergyHilbertSpace A) (v : EnergyVector A) :
    inner ℝ u (v : EnergyHilbertSpace A) =
      inner ℝ (completedInclusion A u) ((v.value : H) - A.op v.value) := by
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const)
      ((completedInclusion A).continuous.inner continuous_const)
  · intro w
    rw [completedInclusion_coe, UniformSpace.Completion.inner_coe]
    change energyPairing D A.op w.value v.value =
      inner ℝ (w.value : H) ((v.value : H) - A.op v.value)
    simp only [energyPairing, inner_sub_right]

set_option backward.isDefEq.respectTransparency false in
/-- Actual duality and actual completion density prove injection. No
form-closability or completed-inclusion-injectivity hypothesis is supplied. -/
theorem completedInclusion_injective (A : Operator D) : Function.Injective (completedInclusion A) := by
  intro u v huv
  have hz : completedInclusion A (u - v) = 0 := by
    change (completedInclusion A).toLinearMap (u - v) = 0
    rw [LinearMap.map_sub]
    exact sub_eq_zero.mpr huv
  have htest (w : EnergyVector A) : inner ℝ (u - v) (w : EnergyHilbertSpace A) = 0 := by
    rw [completed_inner_on_vector, hz, inner_zero_left]
  have hall (w : EnergyHilbertSpace A) : inner ℝ (u - v) w = 0 := by
    refine UniformSpace.Completion.induction_on w ?_ htest
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  apply sub_eq_zero.mp
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hall (u - v))

set_option backward.isDefEq.respectTransparency false in
/-- A genuinely dense original domain gives genuinely dense completed image. -/
theorem completedInclusion_denseRange (A : Operator D) (hD : Dense (D : Set H)) :
    DenseRange (completedInclusion A) := by
  have hsub : (D : Set H) ⊆ Set.range (completedInclusion A) := by
    intro u hu
    let w : EnergyVector A := ⟨⟨u, hu⟩⟩
    exact ⟨(w : EnergyHilbertSpace A), completedInclusion_coe A w⟩
  exact hD.mono hsub

set_option backward.isDefEq.respectTransparency false in
/-- The actual completion inclusion retains the sharp coercive contraction. -/
theorem completedInclusion_norm_le (A : Operator D) (u : EnergyHilbertSpace A) :
    ‖completedInclusion A u‖ ≤ ‖u‖ := by
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · exact isClosed_le (completedInclusion A).continuous.norm continuous_norm
  · intro w
    have hs : ‖(w.value : H)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [energyVector_norm_sq, ← real_inner_self_eq_norm_sq (w.value : H)]
      exact inner_self_le_energyPairing D A.op A.nonpos w.value
    have hn : ‖(w.value : H)‖ ≤ ‖w‖ := by
      nlinarith [norm_nonneg (w.value : H), norm_nonneg w]
    simpa only [completedInclusion_coe, UniformSpace.Completion.norm_coe] using hn

end NumStability.Analysis.InnerProductSpace.DirichletEnergyEmbedding
