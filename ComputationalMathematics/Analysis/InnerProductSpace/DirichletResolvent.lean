import ComputationalMathematics.Analysis.InnerProductSpace.DirichletEnergyEmbedding
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.NormNum

/-!
# The actual bounded resolvent constructed from Dirichlet energy

The actual energy inclusion I and its genuine Hilbert adjoint construct
R=I I*. Adjoint duality and the proved energy identity derive symmetry,
positivity, contraction, and R(u-Tu)=u on the original domain. When that domain
is dense, injection and dense image are proved. No resolvent, weak solution,
selfadjoint extension or semigroup profile is supplied. Heat flow remains
separate work.
-/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace NumStability.Analysis.InnerProductSpace.DirichletResolvent
open DirichletEnergyCompletion DirichletEnergyEmbedding
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {D : Submodule ℝ H}

/-- The actual coercive-energy resolvent, built from the actual inclusion
and its Riesz adjoint. -/
def resolvent (A : Operator D) : H →L[ℝ] H :=
  (completedInclusion A).comp (ContinuousLinearMap.adjoint (completedInclusion A))

set_option backward.isDefEq.respectTransparency false in
/-- Actual adjoint duality proves real symmetry. -/
theorem resolvent_symmetric (A : Operator D) (u v : H) :
    inner ℝ (resolvent A u) v = inner ℝ u (resolvent A v) := by
  let I := completedInclusion A
  change inner ℝ (I (ContinuousLinearMap.adjoint I u)) v =
    inner ℝ u (I (ContinuousLinearMap.adjoint I v))
  exact (ContinuousLinearMap.adjoint_inner_right I (ContinuousLinearMap.adjoint I u) v).symm.trans
    (ContinuousLinearMap.adjoint_inner_left I (ContinuousLinearMap.adjoint I v) u)

set_option backward.isDefEq.respectTransparency false in
/-- The resolvent is genuinely nonnegative in the Hilbert pairing. -/
theorem resolvent_nonneg (A : Operator D) (u : H) : 0 ≤ inner ℝ (resolvent A u) u := by
  change 0 ≤ inner ℝ (completedInclusion A
    (ContinuousLinearMap.adjoint (completedInclusion A) u)) u
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact real_inner_self_nonneg

set_option backward.isDefEq.respectTransparency false in
/-- Actual completed energy coercivity gives operator norm at most one. -/
theorem inclusion_opNorm_le_one (A : Operator D) : ‖completedInclusion A‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  simpa only [one_mul] using completedInclusion_norm_le A u

set_option backward.isDefEq.respectTransparency false in
/-- The actual resolvent is a contraction, by actual inclusion coercivity
and genuine isometry of the adjoint operation. -/
theorem resolvent_norm_le (A : Operator D) (u : H) : ‖resolvent A u‖ ≤ ‖u‖ := by
  let I := completedInclusion A
  have hn : ‖ContinuousLinearMap.adjoint I‖ = ‖I‖ := ContinuousLinearMap.adjoint.norm_map I
  have ha : ‖ContinuousLinearMap.adjoint I‖ ≤ 1 := hn.trans_le (inclusion_opNorm_le_one A)
  change ‖I (ContinuousLinearMap.adjoint I u)‖ ≤ ‖u‖
  calc
    _ ≤ ‖ContinuousLinearMap.adjoint I u‖ := completedInclusion_norm_le A _
    _ ≤ ‖ContinuousLinearMap.adjoint I‖ * ‖u‖ := (ContinuousLinearMap.adjoint I).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg u)
    _ = ‖u‖ := one_mul _

set_option backward.isDefEq.respectTransparency false in
/-- The actual adjoint solves the genuine energy equation on each original
operator-domain vector; no weak-solution existence premise is used. -/
theorem adjoint_value_minus_operator (A : Operator D) (u : EnergyVector A) :
    ContinuousLinearMap.adjoint (completedInclusion A) ((u.value : H) - A.op u.value) =
      (u : EnergyHilbertSpace A) := by
  apply ext_inner_left ℝ
  intro v
  exact (ContinuousLinearMap.adjoint_inner_right (completedInclusion A) v _).trans
    (completed_inner_on_vector A v u).symm

set_option backward.isDefEq.respectTransparency false in
/-- The genuine resolvent agrees with (1-T)^(-1) on every actual original
operator-domain vector, without requiring surjectivity of 1-T there. -/
theorem resolvent_value_minus_operator (A : Operator D) (u : EnergyVector A) :
    resolvent A ((u.value : H) - A.op u.value) = (u.value : H) := by
  change completedInclusion A
    (ContinuousLinearMap.adjoint (completedInclusion A) ((u.value : H) - A.op u.value)) = _
  rw [adjoint_value_minus_operator, completedInclusion_coe]

set_option backward.isDefEq.respectTransparency false in
/-- The actual composition is selfadjoint under the genuine adjoint operation. -/
theorem resolvent_adjoint (A : Operator D) : ContinuousLinearMap.adjoint (resolvent A) = resolvent A := by
  unfold resolvent
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

set_option backward.isDefEq.respectTransparency false in
/-- Density of the actual original domain and the proved inclusion injection
force the genuine bounded resolvent to have zero kernel. -/
theorem resolvent_injective (A : Operator D) (hD : Dense (D : Set H)) :
    Function.Injective (resolvent A) := by
  intro u v huv
  change completedInclusion A (ContinuousLinearMap.adjoint (completedInclusion A) u) =
    completedInclusion A (ContinuousLinearMap.adjoint (completedInclusion A) v) at huv
  have ha := completedInclusion_injective A huv
  have hp (z : EnergyHilbertSpace A) :
      inner ℝ u (completedInclusion A z) = inner ℝ v (completedInclusion A z) := by
    exact (ContinuousLinearMap.adjoint_inner_left (completedInclusion A) z u).symm.trans
      ((congrArg (fun x => inner ℝ x z) ha).trans
        (ContinuousLinearMap.adjoint_inner_left (completedInclusion A) z v))
  apply ext_inner_right ℝ
  intro y
  have hc : IsClosed {w : H | inner ℝ u w = inner ℝ v w} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have hs : Set.range (completedInclusion A) ⊆ {w : H | inner ℝ u w = inner ℝ v w} := by
    rintro w ⟨z, rfl⟩
    exact hp z
  have hcl := closure_minimal hs hc
  rw [(completedInclusion_denseRange A hD).closure_eq] at hcl
  exact hcl (mem_univ y)

set_option backward.isDefEq.respectTransparency false in
/-- Selfadjointness and zero kernel prove dense actual resolvent image. -/
theorem resolvent_denseRange (A : Operator D) (hD : Dense (D : Set H)) : DenseRange (resolvent A) := by
  have hk : (resolvent A).ker = ⊥ := LinearMap.ker_eq_bot.mpr (resolvent_injective A hD)
  have ho := ContinuousLinearMap.orthogonal_ker (resolvent A)
  rw [hk, Submodule.bot_orthogonal_eq_top, resolvent_adjoint] at ho
  change Dense ((resolvent A).range : Set H)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr ho.symm

end NumStability.Analysis.InnerProductSpace.DirichletResolvent
