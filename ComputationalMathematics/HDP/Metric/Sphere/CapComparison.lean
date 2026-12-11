import ComputationalMathematics.HDP.Metric.Sphere.CapShift
import ComputationalMathematics.HDP.Metric.Sphere.CapRearrangement
import ComputationalMathematics.HDP.Metric.Sphere.RadialScaling
import Mathlib.Tactic

/-!
# Uniform neighborhood comparisons for compact spherical sets

Transport fixed-pole compact cap minimization to every positive radius. A cap
of strictly smaller mass then compares to the compact competitor. At uniformly
large radius, explicit cap-shift witnesses give the shifted-cap comparison.
-/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal Topology
namespace NumStability.HDP.Metric.Sphere.CapComparison
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
/-- Real Euclidean space of dimension `n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- The sphere of radius `R` in `E n`. -/
abbrev S (n : ℕ) (R : ℝ) := RadiusSphere (E n) R

/-- The points of the sphere whose inner product with `p` is at most `b`. -/
def lowerCap (n : ℕ) (R : ℝ) (p : E n) (b : ℝ) : Set (S n R) :=
  {x | inner ℝ p x.val ≤ b}

theorem radiusScale_preimage_lowerCap (n : ℕ) (R : ℝ) (hR : 0<R)
    (p : E n) (b : ℝ) :
    (radiusScale R hR) ⁻¹' lowerCap n R p b = lowerCap n 1 p (b/R) := by
  ext x
  change inner ℝ p (R • x.val) ≤ b ↔ inner ℝ p x.val ≤ b/R
  rw [real_inner_smul_right]
  simpa only [mul_comm R] using (le_div_iff₀ hR).symm

/-- Existing fixed-pole compact spherical minimization transported exactly to
arbitrary positive radius and literal witnessed neighborhoods. -/
theorem radius_compact_cap_minimizer (n : ℕ) (hn : 0<n)
    (R : ℝ) (hR : 0<R) (p : E n) (hp : p ≠ 0)
    (B : Set (S n R)) (hB : IsCompact B) :
    ∃ a : ℝ,
      area n R hR (lowerCap n R p a) = area n R hR B ∧
      ∀ t : ℝ, area n R hR (closedRadiusNeighborhood (lowerCap n R p a) t) ≤
        area n R hR (closedRadiusNeighborhood B t) := by
  let e := radiusScale (E := E n) R hR
  have hA : IsCompact (e ⁻¹' B) := e.isCompact_preimage.mpr hB
  obtain ⟨a,hmass,hmin⟩ := Isoperimetry.compact_cap_minimizer hn p hp (e ⁻¹' B) hA
  have hpre : e ⁻¹' lowerCap n R p (R*a) = lowerCap n 1 p a := by
    rw [radiusScale_preimage_lowerCap]
    congr 1
    field_simp
  refine ⟨R*a,?_,?_⟩
  · rw [RadialScaling.area_apply, RadialScaling.area_apply]
    change unitArea n (e ⁻¹' lowerCap n R p (R*a)) = unitArea n (e ⁻¹' B)
    rw [hpre]
    exact hmass
  · intro t
    rw [RadialScaling.area_witnessedNeighborhood, RadialScaling.area_witnessedNeighborhood]
    change unitArea n (closedRadiusNeighborhood (e ⁻¹' lowerCap n R p (R*a)) (t/R)) ≤
      unitArea n (closedRadiusNeighborhood (e ⁻¹' B) (t/R))
    rw [hpre]
    exact hmin (t/R)

/-- A comparison against any strictly smaller fixed-pole cap follows from
actual equal-mass compact minimization and set monotonicity alone. -/
theorem radius_cap_neighborhood_comparison_of_mass_lt (n : ℕ) (hn : 0<n)
    (R : ℝ) (hR : 0<R) (p : E n) (hp : p ≠ 0)
    (B : Set (S n R)) (hB : IsCompact B) (β : ℝ)
    (hβ : area n R hR (lowerCap n R p β) < area n R hR B) (t : ℝ) :
    area n R hR (closedRadiusNeighborhood (lowerCap n R p β) t) ≤
      area n R hR (closedRadiusNeighborhood B t) := by
  obtain ⟨a,hmass,hmin⟩ := radius_compact_cap_minimizer n hn R hR p hp B hB
  have hba : β<a := by
    by_contra h
    have ha : a≤β := le_of_not_gt h
    have hmono : area n R hR (lowerCap n R p a) ≤ area n R hR (lowerCap n R p β) := by
      apply measure_mono
      intro x hx
      exact hx.trans ha
    rw [hmass] at hmono
    exact (not_le_of_gt hβ) hmono
  calc
    _ ≤ area n R hR (closedRadiusNeighborhood (lowerCap n R p a) t) := by
      apply measure_mono
      exact closedRadiusNeighborhood_mono_set
        (show lowerCap n R p β ⊆ lowerCap n R p a from fun _ hx => hx.trans hba.le) t
    _ ≤ _ := hmin t

/-- Uniform large-radius fixed-threshold cap comparison, with actual witnessed
neighborhoods and no threshold-selection/strict-CDF assumption. -/
theorem uniform_large_sphere_compact_comparison (β ε η : ℝ) (hε : 0<ε) (hη : 0<η) :
    ∃ R₀ : ℝ, 0<R₀ ∧ ∀ (n : ℕ) (_hn : 0<n) (p : E n), ‖p‖=1 →
      ∀ (R : ℝ) (hR : 0<R), R₀≤R → ∀ (B : Set (S n R)), IsCompact B →
        area n R hR (lowerCap n R p β) < area n R hR B →
        area n R hR (lowerCap n R p (β+ε-η)) ≤
          area n R hR (closedRadiusNeighborhood B ε) := by
  obtain ⟨R₀,hR₀,hshift⟩ := CapShift.cap_shift_uniform β ε η hε hη
  refine ⟨R₀,hR₀,?_⟩
  intro n hn p hp R hR hlarge B hB hmass
  have hpne : p≠0 := by
    intro hz
    rw [hz,norm_zero] at hp
    norm_num at hp
  have hinclusion : lowerCap n R p (β+ε-η) ⊆ closedRadiusNeighborhood (lowerCap n R p β) ε := by
    intro x hx
    obtain ⟨y,hynorm,hyheight,hdist⟩ := hshift p hp R hlarge x.val x.property hx
    exact ⟨⟨y,hynorm⟩,hyheight,hdist⟩
  exact (measure_mono hinclusion).trans
    (radius_cap_neighborhood_comparison_of_mass_lt n hn R hR p hpne B hB β hmass ε)

end NumStability.HDP.Metric.Sphere.CapComparison
