import ComputationalMathematics.Geometry.Manifold.FiniteModelRicciJointContinuity
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The metric-unit Ricci infimum

The unit tangent vectors are those with `g.inner p v v = 1` for the Riemannian metric `g`
(not the model norm), and `ricciLowerInfimum g` is the real infimum of the unaveraged Ricci
quadratic form over them. Every nonzero tangent vector rescales to metric length one. A zero
model fiber has no unit tangent vectors, so the infimum is `sInf ∅ = 0`.

Boundedness below, attainment and the pointwise bound
`ricciLowerInfimum g * g.inner p u u ≤ ricci g p u u` for every sign of the infimum are
proved on compact manifolds in `FiniteModelUnitTangentCompactness` and
`FiniteModelRicciLowerCharacterization`.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Topology Manifold ContDiff
namespace NumStability.Geometry.Manifold.FiniteModelRicciLowerInfimum

open FiniteModelRicciContraction FiniteModelRicciJointContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- The actual unit tangent set uses the supplied metric's actual quadratic
form on the existing tangent total space. -/
def metricUnitTangents : Set (TotalSpace E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) :=
  {z | g.inner z.proj z.2 z.2 = 1}

set_option backward.isDefEq.respectTransparency false in
/-- Genuine positive-definiteness normalizes each nonzero actual tangent
vector to metric length one, without any new tangent norm. -/
theorem metric_unit_normalize (p : M) (u : TangentSpace (𝓘(ℝ, E)) p) (hu : u ≠ 0) :
    g.inner p ((Real.sqrt (g.inner p u u))⁻¹ • u)
      ((Real.sqrt (g.inner p u u))⁻¹ • u) = 1 := by
  let q := g.inner p u u
  let s := Real.sqrt q
  have hq : 0 < q := g.pos p u hu
  have hs : 0 < s := Real.sqrt_pos.2 hq
  have hs2 : s ^ 2 = q := Real.sq_sqrt hq.le
  have hinv : (s⁻¹) ^ 2 * q = 1 := by
    calc
      _ = (s⁻¹) ^ 2 * s ^ 2 := congrArg (fun x : ℝ => (s⁻¹) ^ 2 * x) hs2.symm
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hs), one_pow]
  calc
    _ = (s⁻¹) ^ 2 * q := by
      change g.inner p (s⁻¹ • u) (s⁻¹ • u) = (s⁻¹) ^ 2 * q
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    _ = 1 := hinv

set_option backward.isDefEq.respectTransparency false in
/-- A zero model fiber admits no actual metric-unit tangent vector. -/
theorem metricUnitTangents_eq_empty_of_subsingleton [Subsingleton E] :
    metricUnitTangents g = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hv : z.2 = (0 : TangentSpace (𝓘(ℝ, E)) z.proj) := by
    exact @Subsingleton.elim E (inferInstance : Subsingleton E) (z.2 : E) (0 : E)
  have hzero : g.inner z.proj z.2 z.2 = 0 := by
    rw [hv]
    simp only [map_zero]
  exact one_ne_zero ((show g.inner z.proj z.2 z.2 = 1 from hz).symm.trans hzero)

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The actual values of actual unaveraged Ricci on the true metric-unit
tangent set, with no supplied curvature or lower-bound profile. -/
def unitRicciValues : Set ℝ := tangentRicciQuadratic g '' metricUnitTangents g

/-- The literal real infimum of the actual unit-tangent Ricci values. -/
def ricciLowerInfimum : ℝ := sInf (unitRicciValues g)

/-- Zero model fibers have no unit-tangent Ricci values. -/
theorem unitRicciValues_eq_empty_of_subsingleton [Subsingleton E] :
    unitRicciValues g = ∅ := by
  rw [unitRicciValues, metricUnitTangents_eq_empty_of_subsingleton g, Set.image_empty]

/-- The empty-unit-set convention gives literal real infimum zero, including
the singleton-model case in finite dimension zero. -/
theorem ricciLowerInfimum_eq_zero_of_subsingleton [Subsingleton E] :
    ricciLowerInfimum g = 0 := by
  rw [ricciLowerInfimum, unitRicciValues_eq_empty_of_subsingleton g, Real.sInf_empty]

end NumStability.Geometry.Manifold.FiniteModelRicciLowerInfimum
