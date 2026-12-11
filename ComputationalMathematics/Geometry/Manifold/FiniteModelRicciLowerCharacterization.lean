import ComputationalMathematics.Geometry.Manifold.FiniteModelUnitTangentCompactness

/-!
# Actual all-sign Ricci lower-bound characterization

The proved actual compact Ricci value set supplies boundedness below for every
Ricci sign. True metric normalization and actual bilinearity give the tensor
lower bound without c > 0. In positive dimension an actual unit minimizer proves
that this infimum is the greatest metric lower constant. Dimension zero is
handled through actual zero tangent vectors and the explicitly labelled zero
completion, not through an empty-set greatest-lower-bound claim. Original model
norms, actual metric, unaveraged Ricci, charts and tangent structures are retained.
No Ricci, compactness, boundedness or minimizer profile is supplied.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Topology Manifold ContDiff
namespace NumStability.Geometry.Manifold.FiniteModelRicciLowerCharacterization

open FiniteModelRicciContraction FiniteModelRicciLowerInfimum FiniteModelUnitTangentCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- The actual scalar metric lower constants of the actual canonical Ricci
quadratic form, with no lower-bound profile as data. -/
def ricciMetricLowerConstants : Set ℝ :=
  {b | ∀ p : M, ∀ u : TangentSpace (𝓘(ℝ, E)) p,
    b * g.inner p u u ≤ ricci g p u u}

set_option backward.isDefEq.respectTransparency false in
/-- Actual zero-dimensional tangent values are zero, so actual Ricci vanishes. -/
theorem ricci_eq_zero_of_finrank_zero (hdim : Module.finrank ℝ E = 0) (p : M)
    (u : TangentSpace (𝓘(ℝ, E)) p) : ricci g p u u = 0 := by
  have hsub : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hdim
  have hu : u = (0 : TangentSpace (𝓘(ℝ, E)) p) := @Subsingleton.elim E hsub (u : E) (0 : E)
  rw [hu]
  change ricciBilinear g p 0 0 = 0
  simp only [map_zero]

variable [CompactSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- Compactness of the actual unit Ricci values, already proved from actual
geometry, bounds every true metric-unit Ricci value below for all Ricci signs. -/
theorem ricciLowerInfimum_le_unit (p : M) (v : TangentSpace (𝓘(ℝ, E)) p)
    (hv : g.inner p v v = 1) : ricciLowerInfimum g ≤ ricci g p v v := by
  apply csInf_le (unitRicciValues_bddBelow g)
  exact ⟨TotalSpace.mk' E p v, hv, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Actual compactness and homogeneity give the tensor lower bound for every
sign of the actual unit infimum. No positivity premise is needed. -/
theorem ricciLowerInfimum_mul_inner_le (p : M) (u : TangentSpace (𝓘(ℝ, E)) p) :
    ricciLowerInfimum g * g.inner p u u ≤ ricci g p u u := by
  by_cases hu : u = 0
  · subst u
    have hr : ricci g p 0 0 = 0 := by
      change ricciBilinear g p 0 0 = 0
      simp only [map_zero]
    have hgzero : g.inner p 0 0 = 0 := by simp only [map_zero]
    simpa only [hr, hgzero, mul_zero] using (le_refl (0 : ℝ))
  let q := g.inner p u u
  let s := Real.sqrt q
  have hq : 0 < q := g.pos p u hu
  have hs : 0 < s := Real.sqrt_pos.2 hq
  have hs2 : s ^ 2 = q := Real.sq_sqrt hq.le
  have hcancel : q * (s⁻¹) ^ 2 = 1 := by
    calc
      _ = s ^ 2 * (s⁻¹) ^ 2 := congrArg (fun x : ℝ => x * (s⁻¹) ^ 2) hs2.symm
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hs), one_pow]
  have hunit : g.inner p (s⁻¹ • u) (s⁻¹ • u) = 1 := metric_unit_normalize g p u hu
  have hmin := ricciLowerInfimum_le_unit g p (s⁻¹ • u) hunit
  have hscale : ricci g p (s⁻¹ • u) (s⁻¹ • u) = (s⁻¹) ^ 2 * ricci g p u u := by
    rw [ricci_smul_left, ricci_smul_right]
    simp only [smul_eq_mul]
    ring
  rw [hscale] at hmin
  calc
    _ = q * ricciLowerInfimum g := mul_comm _ _
    _ ≤ q * ((s⁻¹) ^ 2 * ricci g p u u) := mul_le_mul_of_nonneg_left hmin hq.le
    _ = ricci g p u u := by rw [← mul_assoc, hcancel, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual metric lower constant is at most the actual unit infimum
in positive dimension, by evaluating at the genuine attained unit minimizer. -/
theorem le_ricciLowerInfimum_of_metric_lower [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) (b : ℝ) (hb : b ∈ ricciMetricLowerConstants g) :
    b ≤ ricciLowerInfimum g := by
  obtain ⟨p, v, hv, hmin⟩ := exists_unit_minimizer g hdim
  have h := hb p v
  rw [hv, mul_one, hmin] at h
  exact h

/-- In positive dimension the actual unit Ricci infimum is exactly the
greatest genuine metric lower constant, for every sign of curvature. -/
theorem ricciLowerInfimum_isGreatest [Nonempty M] (hdim : 0 < Module.finrank ℝ E) :
    IsGreatest (ricciMetricLowerConstants g) (ricciLowerInfimum g) := by
  refine ⟨ricciLowerInfimum_mul_inner_le g, ?_⟩
  intro b hb
  exact le_ricciLowerInfimum_of_metric_lower g hdim b hb

set_option backward.isDefEq.respectTransparency false in
/-- The explicitly completed constant is an actual metric Ricci lower bound
in every finite dimension. Its zero-dimensional branch uses actual v = 0. -/
theorem completedRicciLowerConstant_mul_inner_le (p : M) (u : TangentSpace (𝓘(ℝ, E)) p) :
    completedRicciLowerConstant g * g.inner p u u ≤ ricci g p u u := by
  by_cases hdim : Module.finrank ℝ E = 0
  · simpa only [completedRicciLowerConstant_of_finrank_zero g hdim, zero_mul,
      ricci_eq_zero_of_finrank_zero g hdim p u] using (le_refl (0 : ℝ))
  · rw [completedRicciLowerConstant_of_finrank_pos g (Nat.pos_of_ne_zero hdim)]
    exact ricciLowerInfimum_mul_inner_le g p u

omit [CompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- In dimension zero every real scalar is a metric lower constant. This
makes explicit why the labelled zero completion is not an empty-set GLB claim. -/
theorem ricciMetricLowerConstants_eq_univ_of_finrank_zero (hdim : Module.finrank ℝ E = 0) :
    ricciMetricLowerConstants g = univ := by
  apply Set.eq_univ_of_forall
  intro b p u
  have hsub : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hdim
  have hu : u = (0 : TangentSpace (𝓘(ℝ, E)) p) := @Subsingleton.elim E hsub (u : E) (0 : E)
  have hgzero : g.inner p u u = 0 := by rw [hu]; simp only [map_zero]
  simpa only [hgzero, mul_zero, ricci_eq_zero_of_finrank_zero g hdim p u] using (le_refl (0 : ℝ))

end NumStability.Geometry.Manifold.FiniteModelRicciLowerCharacterization
