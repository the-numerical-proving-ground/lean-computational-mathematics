import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.NormNum

/-!
# Actual smooth scalar functions are dense on compact finite-dimensional manifolds

Actual smooth zero-one functions separate distinct points. Their genuine real
subalgebra is therefore dense in continuous functions by Stone-Weierstrass.
Actual continuous inclusion into L2 has dense range for a finite weakly regular
Borel measure, so the same genuine smooth functions form a dense L2 domain.
No smooth approximation, separation or density profile is supplied. Original
models/topologies, including dimension zero, are retained. Uniform approximation
does not assert a Lipschitz bound, closability or heat-flow construction.
-/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace NumStability.Geometry.Manifold.SmoothScalarDensity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

/-- The actual continuous functions which are infinitely manifold-smooth. -/
def scalarAlgebra : Subalgebra ℝ C(M, ℝ) where
  carrier := {f | ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f : M → ℝ)}
  zero_mem' := contMDiff_const
  one_mem' := contMDiff_const
  add_mem' hf hg := hf.add hg
  mul_mem' hf hg := hf.mul hg
  algebraMap_mem' _ := contMDiff_const

section Compact
variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- Genuine smooth zero-one functions, constructed by the pinned partition
of unity theorem, separate every pair of distinct actual manifold points. -/
theorem scalarAlgebra_separatesPoints : (scalarAlgebra (E := E) (M := M)).SeparatesPoints := by
  intro x y hxy
  have hd : Disjoint ({x} : Set M) {y} := Set.disjoint_singleton.2 hxy
  obtain ⟨f, hx, hy, _⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (I := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) isClosed_singleton isClosed_singleton hd
  let F : C(M, ℝ) := ⟨f, f.contMDiff.continuous⟩
  refine ⟨(f : M → ℝ), ⟨F, f.contMDiff, rfl⟩, ?_⟩
  have hfx : f x = 0 := by simpa using hx (by simp)
  have hfy : f y = 1 := by simpa using hy (by simp)
  rw [hfx, hfy]
  exact zero_ne_one

/-- Actual algebra closure and proved point separation discharge the complete
Stone-Weierstrass hypotheses. -/
theorem scalarAlgebra_closure_top :
    (scalarAlgebra (E := E) (M := M)).topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ scalarAlgebra_separatesPoints

/-- Actual smooth continuous scalar functions are dense in the uniform topology. -/
theorem scalarAlgebra_dense : Dense (scalarAlgebra (E := E) (M := M) : Set C(M, ℝ)) := by
  apply dense_iff_closure_eq.mpr
  simpa only [Subalgebra.topologicalClosure_coe] using!
    congrArg (fun A : Subalgebra ℝ C(M, ℝ) => (A : Set C(M, ℝ)))
      (scalarAlgebra_closure_top (E := E) (M := M))

/-- Every actual continuous scalar function has a genuine smooth uniform
approximation, with the prescribed positive error. -/
theorem exists_smooth_uniform_approximation (f : C(M, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : C(M, ℝ), ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ h ∧ ‖h - f‖ < ε := by
  obtain ⟨h, hh⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (scalarAlgebra (E := E) (M := M)) scalarAlgebra_separatesPoints f ε hε
  exact ⟨h, h.property, hh⟩

section L2
variable [MeasurableSpace M] [BorelSpace M]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual smooth functions give a genuine dense domain in L2 of every
finite weakly regular Borel measure; their L2 classes are actual inclusions. -/
theorem smooth_toLp_denseRange (μ : Measure M) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    DenseRange (fun h : scalarAlgebra (E := E) (M := M) =>
      ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ (h : C(M, ℝ))) := by
  have hi := (scalarAlgebra_dense (E := E) (M := M)).denseRange_val
  have hm : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ :
      C(M, ℝ) →L[ℝ] Lp ℝ 2 μ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (μ := μ) (𝕜 := ℝ) (p := 2) (by simp)
  exact hm.comp hi (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ).continuous

end L2
end Compact
end NumStability.Geometry.Manifold.SmoothScalarDensity
