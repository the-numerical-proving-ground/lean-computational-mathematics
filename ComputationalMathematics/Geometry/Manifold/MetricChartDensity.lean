import ComputationalMathematics.Geometry.Manifold.ChartGramTransition
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic.Ring

/-!
# Density of an actual smooth Riemannian metric in actual chart frames

The supplied metric is an actual
ContMDiffRiemannianMetric on the existing tangent bundle. Its bilinear forms
are evaluated directly; no RiemannianBundle instance or tangent norm is
installed. The actual inverse tangent trivialization identifies its smooth
local basis with the actual inverse-chart derivative used by ChartGramTransition.
Positive definiteness, positive smooth local density and its actual overlap
Jacobian law are conclusions. This is not yet a construction of global volume.
Every finite basis, including the empty basis, is allowed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace NumStability.Geometry.Manifold.MetricChartDensity

open ChartGramTransition

private theorem bilinearGram_posDef {ι F : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F] (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) (v : ι → F)
    (hv : LinearIndependent ℝ v) :
    (Matrix.of (fun i j => B (v i) (v j))).PosDef := by
  classical
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext_iff.mpr
    intro i j
    simpa only [Matrix.of_apply, star_trivial] using hsymm (v j) (v i)
  · intro x hx
    have hne : (∑ i, x i • v i) ≠ 0 := by
      intro hz
      apply hx
      funext i
      exact (Fintype.linearIndependent_iff.mp hv) x hz i
    have hsum : star x ⬝ᵥ (Matrix.of (fun i j => B (v i) (v j)) *ᵥ x) =
        B (∑ i, x i • v i) (∑ i, x i • v i) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum]
    exact hpos _ hne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

private def metricBilinear (p : M) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp
    (g.inner p : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap

/-- The actual metric Gram matrix in the actual inverse-chart frame. -/
def metricChartGram {ι : Type*} (e : Module.Basis ι ℝ E) (a p : M) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => g.inner p
    (inverseChartDerivative (E := E) a p (e i))
    (inverseChartDerivative (E := E) a p (e j)))

/-- On the actual chart source, the standard tangent local frame is the
same inverse-chart frame used in the genuine transition theorem. -/
theorem localFrame_eq_inverseChartFrame {ι : Type*} (e : Module.Basis ι ℝ E)
    (a p : M) (hp : p ∈ (chartAt E a).source) (i : ι) :
    (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).localFrame e i p =
      inverseChartDerivative (E := E) a p (e i) := by
  have hp' : p ∈ (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).baseSet := hp
  rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hp']
  simp only [Bundle.Trivialization.basisAt, Module.Basis.map_apply,
    Bundle.Trivialization.linearEquivAt_symm_apply]
  rw [← (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).symmL_apply (R := ℝ) hp']
  have ht :
      (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).symmL ℝ p =
        inverseChartDerivative (E := E) a p := by
    have hraw := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hp
    change (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).symmL ℝ p =
      mfderivWithin (𝓘(ℝ, E)) (𝓘(ℝ, E))
        ((chartAt E a).symm ∘ (id : E → E)) (Set.range (id : E → E)) ((chartAt E a) p) at hraw
    simpa only [Function.comp_id, Set.range_id, mfderivWithin_univ] using! hraw
  exact congrArg (fun T : E →L[ℝ] E => T (e i)) ht

/-- Strict positive definiteness follows from the genuine metric and actual
inverse tangent trivialization; no Gram-positivity hypothesis is supplied. -/
theorem metricChartGram_posDef {ι : Type*} [Fintype ι]
    (e : Module.Basis ι ℝ E) (a p : M) (hp : p ∈ (chartAt E a).source) :
    (metricChartGram g e a p).PosDef := by
  have hp' : p ∈ (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).baseSet := hp
  have hli : LinearIndependent ℝ (fun i => inverseChartDerivative (E := E) a p (e i)) := by
    have h := ((trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).basisAt e hp').linearIndependent
    convert! h using 1
    funext i
    rw [← localFrame_eq_inverseChartFrame e a p hp i,
      Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hp']
  exact bilinearGram_posDef (metricBilinear g p) (g.symm p) (g.pos p) _ hli

/-- Actual Gram entries are smooth on the actual chart source. -/
theorem metricChartGram_entry_contMDiffOn {ι : Type*} (e : Module.Basis ι ℝ E)
    (a : M) (i j : ι) :
    ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ)) ∞
      (fun p => metricChartGram g e a p i j) (chartAt E a).source := by
  let τ := trivializationAt E (TangentSpace (𝓘(ℝ, E))) a
  have hi := τ.contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, E)) ∞ e i
  have hj := τ.contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, E)) ∞ e j
  have hlocal : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ)) ∞
      (fun p => g.inner p (τ.localFrame e i p) (τ.localFrame e j p)) τ.baseSet := by
    intro p hp
    have h := ((g.contMDiff p).contMDiffWithinAt).clm_bundle_apply₂ (hi p hp) (hj p hp)
    simp only [contMDiffWithinAt_totalSpace_iff] at h
    exact h.2
  have hsource : τ.baseSet = (chartAt E a).source := rfl
  rw [hsource] at hlocal
  apply hlocal.congr
  intro p hp
  dsimp only [τ]
  simp only [metricChartGram, Matrix.of_apply]
  rw [localFrame_eq_inverseChartFrame e a p hp i,
    localFrame_eq_inverseChartFrame e a p hp j]

section Density
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive unoriented local metric density in the actual chart frame. -/
def metricChartDensity (e : Module.Basis ι ℝ E) (a p : M) : ℝ :=
  Real.sqrt (metricChartGram g e a p).det

/-- This local density is strictly positive, including the empty model case. -/
theorem metricChartDensity_pos (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) : 0 < metricChartDensity g e a p :=
  Analysis.InnerProductSpace.GramDensity.sqrt_det_pos_of_posDef
    (metricChartGram_posDef g e a p hp)

private theorem det_metricChartGram_contMDiffOn (e : Module.Basis ι ℝ E) (a : M) :
    ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ)) ∞
      (fun p => (metricChartGram g e a p).det) (chartAt E a).source := by
  simp_rw [Matrix.det_apply']
  apply contMDiffOn_finsetSum
  intro σ hσ
  apply contMDiffOn_const.mul
  apply contMDiffOn_finsetProd
  intro i hi
  exact metricChartGram_entry_contMDiffOn g e a (σ i) i

/-- The actual square-root determinant density is smooth at every point
of its actual chart source, by genuine positivity and smooth metric entries. -/
theorem metricChartDensity_contMDiffAt (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) :
    ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ)) ∞ (metricChartDensity g e a) p := by
  have hdet := (det_metricChartGram_contMDiffOn g e a).contMDiffAt
    ((chartAt E a).open_source.mem_nhds hp)
  exact (Real.contDiffAt_sqrt (metricChartGram_posDef g e a p hp).det_pos.ne').contMDiffAt.comp p hdet

/-- The actual metric density obeys the actual overlap Jacobian law.
The derivative matrix and inverse-chart frames are the same actual ones
proved in ChartGramTransition, not separately chosen data. -/
theorem metricChartDensity_transition (e : Module.Basis ι ℝ E) (a b p : M)
    (ha : p ∈ (chartAt E a).source) (hb : p ∈ (chartAt E b).source) :
    metricChartDensity g e b p =
      |(chartTransitionMatrix e a b p).det| * metricChartDensity g e a p := by
  exact sqrt_det_chartGram_transition (E := E) (metricBilinear g p) e a b p ha hb

end Density
end NumStability.Geometry.Manifold.MetricChartDensity
