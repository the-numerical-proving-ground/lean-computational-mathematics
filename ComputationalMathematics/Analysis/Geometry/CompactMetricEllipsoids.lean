import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compact families of actual positive-definite unit ellipsoids

A continuous positive-definite matrix family over a compact
parameter set has compact union of its true quadratic unit sets. The proof
parametrizes those sets by the compact original Pi-norm unit sphere, then
normalizes by the square root of the actual matrix quadratic form. Every true
quadratic-unit vector is recovered, including empty-index cases. No norm is
replaced, no uniform coercivity/minimum profile is supplied, and no manifold
compactness or Ricci attainment is asserted by this local prerequisite alone.
-/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CompactMetricEllipsoids

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal real quadratic form of the supplied actual matrix. -/
def quadratic (G : X → Matrix ι ι ℝ) (x : X) (v : ι → ℝ) : ℝ := v ⬝ᵥ (G x *ᵥ v)

/-- The actual quadratic unit set over a given parameter set. -/
def unitEllipsoids (G : X → Matrix ι ι ℝ) (K : Set X) : Set (X × (ι → ℝ)) :=
  {z | z.1 ∈ K ∧ quadratic G z.1 z.2 = 1}

/-- Actual quadratic normalization, with the original Pi vector operations. -/
def normalize (G : X → Matrix ι ι ℝ) (z : X × (ι → ℝ)) : X × (ι → ℝ) :=
  (z.1, (Real.sqrt (quadratic G z.1 z.2))⁻¹ • z.2)

omit [TopologicalSpace X] [DecidableEq ι] in
/-- The actual matrix quadratic form is homogeneous of degree two. -/
theorem quadratic_smul (G : X → Matrix ι ι ℝ) (x : X) (r : ℝ) (v : ι → ℝ) :
    quadratic G x (r • v) = r ^ 2 * quadratic G x v := by
  simp only [quadratic, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

omit [TopologicalSpace X] [DecidableEq ι] in
/-- Positive-definiteness normalizes every actual nonzero vector. -/
theorem quadratic_normalize (G : X → Matrix ι ι ℝ) (x : X) (hpos : (G x).PosDef)
    (v : ι → ℝ) (hv : v ≠ 0) :
    quadratic G x ((Real.sqrt (quadratic G x v))⁻¹ • v) = 1 := by
  have hq : 0 < quadratic G x v := by
    simpa only [quadratic, star_trivial] using hpos.dotProduct_mulVec_pos hv
  have hs : 0 < Real.sqrt (quadratic G x v) := Real.sqrt_pos.2 hq
  have hs2 := Real.sq_sqrt hq.le
  rw [quadratic_smul]
  calc
    _ = ((Real.sqrt (quadratic G x v))⁻¹) ^ 2 *
        (Real.sqrt (quadratic G x v)) ^ 2 :=
      congrArg (fun t : ℝ => ((Real.sqrt (quadratic G x v))⁻¹) ^ 2 * t) hs2.symm
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hs), one_pow]

omit [DecidableEq ι] in
/-- The actual quadratic form is continuous on the compact-source sphere
domain by its literal finite polynomial expression. -/
theorem quadratic_continuousOn (G : X → Matrix ι ι ℝ) (K : Set X)
    (hG : ContinuousOn G K) :
    ContinuousOn (fun z : X × (ι → ℝ) => quadratic G z.1 z.2)
      (K ×ˢ Metric.sphere (0 : ι → ℝ) 1) := by
  have hmat : ContinuousOn (fun z : X × (ι → ℝ) => G z.1)
      (K ×ˢ Metric.sphere (0 : ι → ℝ) 1) :=
    hG.comp continuous_fst.continuousOn (fun z hz => hz.1)
  have hv (i : ι) : ContinuousOn (fun z : X × (ι → ℝ) => z.2 i)
      (K ×ˢ Metric.sphere (0 : ι → ℝ) 1) :=
    ((continuous_apply i).comp continuous_snd).continuousOn
  have hentry (i j : ι) := (continuous_apply j).comp_continuousOn
    ((continuous_apply i).comp_continuousOn hmat)
  have hsum := continuousOn_finsetSum Finset.univ (fun i _ =>
    continuousOn_finsetSum Finset.univ (fun j _ => ((hv i).mul (hentry i j)).mul (hv j)))
  simpa only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using! hsum

omit [DecidableEq ι] in
/-- The actual normalization map is continuous on the original unit sphere;
positive-definiteness, not a supplied lower-bound profile, removes zeros. -/
theorem normalize_continuousOn (G : X → Matrix ι ι ℝ) (K : Set X)
    (hG : ContinuousOn G K) (hpos : ∀ x ∈ K, (G x).PosDef) :
    ContinuousOn (normalize G) (K ×ˢ Metric.sphere (0 : ι → ℝ) 1) := by
  have hq := quadratic_continuousOn G K hG
  have hnz : ∀ z ∈ K ×ˢ Metric.sphere (0 : ι → ℝ) 1,
      Real.sqrt (quadratic G z.1 z.2) ≠ 0 := by
    intro z hz
    have hn : ‖z.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz.2
    have hv : z.2 ≠ 0 := by
      intro hv
      rw [hv, norm_zero] at hn
      exact zero_ne_one hn
    have hp : 0 < quadratic G z.1 z.2 := by
      simpa only [quadratic, star_trivial] using (hpos z.1 hz.1).dotProduct_mulVec_pos hv
    exact ne_of_gt (Real.sqrt_pos.2 hp)
  exact continuous_fst.continuousOn.prodMk ((hq.sqrt.inv₀ hnz).smul continuous_snd.continuousOn)

omit [TopologicalSpace X] [DecidableEq ι] in
/-- Every genuine quadratic unit is recovered from the original norm-unit
sphere; the equality also handles zero-dimensional empty spheres. -/
theorem unitEllipsoids_eq_normalize_image (G : X → Matrix ι ι ℝ) (K : Set X)
    (hpos : ∀ x ∈ K, (G x).PosDef) :
    unitEllipsoids G K = normalize G '' (K ×ˢ Metric.sphere (0 : ι → ℝ) 1) := by
  ext z
  constructor
  · intro hz
    have hq : quadratic G z.1 z.2 = 1 := hz.2
    have hv : z.2 ≠ 0 := by
      intro hv
      have hzero : quadratic G z.1 z.2 = 0 := by simp only [hv, quadratic, Matrix.mulVec_zero, dotProduct_zero]
      exact zero_ne_one (hzero.symm.trans hq)
    let n := ‖z.2‖
    have hn : 0 < n := norm_pos_iff.mpr hv
    let w := n⁻¹ • z.2
    have hw : w ∈ Metric.sphere (0 : ι → ℝ) 1 := by
      have hw' : ‖w‖ = 1 := by
        change ‖n⁻¹ • z.2‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
        exact inv_mul_cancel₀ (ne_of_gt hn)
      simpa only [Metric.mem_sphere, dist_zero_right] using hw'
    have hqw : quadratic G z.1 w = (n⁻¹) ^ 2 := by
      rw [quadratic_smul, hq, mul_one]
    have hsqrt : Real.sqrt (quadratic G z.1 w) = n⁻¹ := by
      rw [hqw, Real.sqrt_sq (inv_nonneg.mpr hn.le)]
    refine ⟨(z.1, w), ⟨hz.1, hw⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change (Real.sqrt (quadratic G z.1 w))⁻¹ • w = z.2
      rw [hsqrt]
      change ((n⁻¹)⁻¹) • (n⁻¹ • z.2) = z.2
      rw [inv_inv, smul_smul, mul_inv_cancel₀ (ne_of_gt hn), one_smul]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hy.1, ?_⟩
    have hn : ‖y.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hy.2
    have hv : y.2 ≠ 0 := by
      intro hv
      rw [hv, norm_zero] at hn
      exact zero_ne_one hn
    exact quadratic_normalize G y.1 (hpos y.1 hy.1) y.2 hv

omit [DecidableEq ι] in
/-- Actual positive-definite unit ellipsoids over a compact parameter set
are compact, as a proved continuous image of the original compact unit sphere. -/
theorem isCompact_unitEllipsoids (G : X → Matrix ι ι ℝ) (K : Set X)
    (hK : IsCompact K) (hG : ContinuousOn G K) (hpos : ∀ x ∈ K, (G x).PosDef) :
    IsCompact (unitEllipsoids G K) := by
  rw [unitEllipsoids_eq_normalize_image G K hpos]
  exact (hK.prod (isCompact_sphere (0 : ι → ℝ) 1)).image_of_continuousOn
    (normalize_continuousOn G K hG hpos)

end NumStability.Analysis.Geometry.CompactMetricEllipsoids
