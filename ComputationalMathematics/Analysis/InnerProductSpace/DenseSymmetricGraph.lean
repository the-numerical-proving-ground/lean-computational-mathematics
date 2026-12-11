import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Graph closure of a symmetric operator on a dense linear domain

The graph is the actual range of the domain inclusion paired with the operator.
Its actual topological closure has a unique value above each input, derived from
symmetry and density. No closedness or closability assumption is supplied. This
lemma alone neither constructs a selfadjoint extension nor a heat semigroup.
-/
noncomputable section
set_option autoImplicit false
open Set
namespace NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (D : Submodule ℝ H) (T : D →ₗ[ℝ] H)

/-- The genuine ambient graph of a linear operator with a linear domain. -/
def graph : Submodule ℝ (H × H) := LinearMap.range (D.subtype.prod T)

/-- The actual ambient topological closure of the graph. -/
def closedGraph : Submodule ℝ (H × H) := (graph D T).topologicalClosure

/-- Every original operator pair belongs to its actual graph closure. -/
theorem pair_mem_closedGraph (u : D) : ((u : H), T u) ∈ closedGraph D T :=
  (graph D T).le_topologicalClosure ⟨u, rfl⟩

/-- The closed graph satisfies the genuine symmetric pairing against every
original domain vector, since that identity is an ambient closed condition. -/
theorem closedGraph_pairing
    (hT : ∀ u v : D, inner ℝ (T u) (v : H) = inner ℝ (u : H) (T v))
    {z : H × H} (hz : z ∈ closedGraph D T) (u : D) :
    inner ℝ z.2 (u : H) = inner ℝ z.1 (T u) := by
  have hc : IsClosed {w : H × H | inner ℝ w.2 (u : H) = inner ℝ w.1 (T u)} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  have hs : (graph D T : Set (H × H)) ⊆
      {w : H × H | inner ℝ w.2 (u : H) = inner ℝ w.1 (T u)} := by
    rintro w ⟨v, rfl⟩
    exact hT v u
  exact closure_minimal hs hc hz

/-- Symmetry on a genuinely dense domain forces every graph-closure vector
above zero to have zero value. This proves closability rather than assuming it. -/
theorem closedGraph_zero_fiber (hD : Dense (D : Set H))
    (hT : ∀ u v : D, inner ℝ (T u) (v : H) = inner ℝ (u : H) (T v))
    {y : H} (hy : ((0 : H), y) ∈ closedGraph D T) : y = 0 := by
  have hp : ∀ u : D, inner ℝ y (u : H) = 0 := by
    intro u
    simpa only [inner_zero_left] using closedGraph_pairing D T hT hy u
  have hc : IsClosed {x : H | inner ℝ y x = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hs : (D : Set H) ⊆ {x : H | inner ℝ y x = 0} := by
    intro x hx
    exact hp ⟨x, hx⟩
  have hsub := closure_minimal hs hc
  rw [hD.closure_eq] at hsub
  exact inner_self_eq_zero.mp (hsub (mem_univ y))

/-- The actual graph closure is single valued at every input. -/
theorem closedGraph_fiber_unique (hD : Dense (D : Set H))
    (hT : ∀ u v : D, inner ℝ (T u) (v : H) = inner ℝ (u : H) (T v))
    {x y y' : H} (hy : (x, y) ∈ closedGraph D T) (hy' : (x, y') ∈ closedGraph D T) : y = y' := by
  have hz : ((0 : H), y - y') ∈ closedGraph D T := by
    have hz := (closedGraph D T).sub_mem hy hy'
    change (x - x, y - y') ∈ closedGraph D T at hz
    simpa only [sub_self] using hz
  exact sub_eq_zero.mp (closedGraph_zero_fiber D T hD hT hz)

end NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph
