import ComputationalMathematics.Geometry.Manifold.RiemannianGeodesicSpray
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith

/-!
# Actual smooth local spray solutions and inverse-chart lifts

The pinned smooth-ODE bootstrap is applied to the actual metric-derived spray.
A genuine smaller closed time interval lies in both the actual metric chart
and the actual Picard interval. The actual inverse chart lifts its position
component to a smooth original-manifold curve with true coordinate recovery.
No minimizing-geodesic, normal-coordinate, local minimizing or regularity
callback is a premise. Identification with the actual minimizing metric segment
is a separate, still-open geometric obligation. Original norms/atlas retained.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.RiemannianGeodesicSmoothCurve

open NumStability.Analysis.Geometry.CoordinateKoszul
open RiemannianGeodesicSpray BasisChartCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- The actual smooth metric-derived spray bootstraps genuine ODE solutions
on an actual closed interval, using the pinned Picard smoothness theorem. -/
theorem geodesicSpray_solution_contDiffOn
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ p ∈ S, (G p).PosDef)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (l u : ℝ)
    (hmem : ∀ t ∈ Icc l u, (α t).1 ∈ S)
    (hα : ∀ t ∈ Icc l u, HasDerivAt α (geodesicSpray G (α t)) t) :
    ContDiffOn ℝ ∞ α (Icc l u) := by
  have hf : ContDiffOn ℝ ∞
      (Function.uncurry (fun (_ : ℝ) z => geodesicSpray G z))
      (Icc l u ×ˢ (S ×ˢ (univ : Set (CoordinateVector ι)))) :=
    (geodesicSpray_contDiffOn G S hS hG hpos).comp contDiffOn_snd
      (fun _ hz => hz.2)
  exact ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := (⊤ : ℕ∞)) hf
    (fun t ht => (hα t ht).hasDerivWithinAt) (fun t ht => ⟨hmem t ht, mem_univ _⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The actual Picard producer is shrunk into the actual metric domain and
bootstrapped there. No solution, interval or smoothness profile is supplied. -/
theorem exists_smooth_geodesicSpray_integralCurve
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ p ∈ S, (G p).PosDef)
    (p v : CoordinateVector ι) (hp : p ∈ S) (t₀ : ℝ) :
    ∃ α : ℝ → CoordinateVector ι × CoordinateVector ι, ∃ δ > (0 : ℝ),
      α t₀ = (p, v) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), (α t).1 ∈ S) ∧
      ContDiffOn ℝ ∞ α (Icc (t₀ - δ) (t₀ + δ)) ∧
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt α (geodesicSpray G (α t)) t := by
  obtain ⟨α, h₀, hnear, ε, hε, hode⟩ :=
    exists_geodesicSpray_integralCurve G S hS hG hpos p v hp t₀
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  let δ : ℝ := min ε (min (t₀ - a) (b - t₀)) / 2
  have hmin : 0 < min ε (min (t₀ - a) (b - t₀)) :=
    lt_min hε (lt_min (sub_pos.mpr hab.1) (sub_pos.mpr hab.2))
  have hδ : 0 < δ := div_pos hmin (by norm_num)
  have hδε : δ < ε := by
    have := min_le_left ε (min (t₀ - a) (b - t₀))
    dsimp only [δ]
    linarith
  have hδa : δ < t₀ - a := by
    have := (min_le_right ε (min (t₀ - a) (b - t₀))).trans
      (min_le_left (t₀ - a) (b - t₀))
    dsimp only [δ]
    linarith
  have hδb : δ < b - t₀ := by
    have := (min_le_right ε (min (t₀ - a) (b - t₀))).trans
      (min_le_right (t₀ - a) (b - t₀))
    dsimp only [δ]
    linarith
  have hm : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), (α t).1 ∈ S := by
    intro t ht
    exact hsub (show t ∈ Ioo a b by constructor <;> linarith [ht.1, ht.2])
  have hd : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt α (geodesicSpray G (α t)) t := by
    intro t ht
    exact hode t (by constructor <;> linarith [ht.1, ht.2])
  exact ⟨α, δ, hδ, h₀, hm,
    geodesicSpray_solution_contDiffOn G S hS hG hpos α _ _ hm hd, hd⟩

section OriginalManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

/-- Literal lift of the coordinate position component through an EXISTING
chart inverse and the fixed genuine finite-basis equivalence. -/
def liftedCurve (e : Module.Basis ι ℝ E) (a : M)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (t : ℝ) : M :=
  (chartAt E a).symm (e.equivFunL.symm (α t).1)

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
/-- Smoothness of the actual lifted original-manifold curve follows from
actual coordinate smoothness and actual inverse-chart smoothness. -/
theorem liftedCurve_contMDiffOn (e : Module.Basis ι ℝ E) (a : M)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (T : Set ℝ)
    (hα : ContDiffOn ℝ ∞ α T)
    (hmem : ∀ t ∈ T, (α t).1 ∈ basisChartTarget e a) :
    ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ (liftedCurve e a α) T := by
  have hp : ContDiffOn ℝ ∞ (fun t => (α t).1) T :=
    contDiff_fst.comp_contDiffOn hα
  have he := e.equivFunL.symm.contDiff.comp_contDiffOn hp
  exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E))).comp he.contMDiffOn
    (fun t ht => hmem t ht)

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] [IsManifold (𝓘(ℝ, E)) ∞ M] in
/-- Actual chart/basis coordinates of the actual lift recover the actual
ODE position, rather than postulating a coordinate identification. -/
theorem liftedCurve_coordinates (e : Module.Basis ι ℝ E) (a : M)
    (α : ℝ → CoordinateVector ι × CoordinateVector ι) (t : ℝ)
    (ht : (α t).1 ∈ basisChartTarget e a) :
    e.equivFunL ((chartAt E a) (liftedCurve e a α t)) = (α t).1 := by
  change e.equivFunL ((chartAt E a)
    ((chartAt E a).symm (e.equivFunL.symm (α t).1))) = _
  rw [(chartAt E a).right_inv ht, e.equivFunL.apply_symm_apply]

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Genuine metric data give an actual smooth local ODE curve, actual smooth
original-manifold lift and actual coordinate recovery. This is not yet the
minimizing segment regularity theorem. Empty finite coordinate bases included. -/
theorem exists_basis_smooth_geodesicCurve (e : Module.Basis ι ℝ E) (a : M)
    (p v : CoordinateVector ι) (hp : p ∈ basisChartTarget e a) (t₀ : ℝ) :
    ∃ α : ℝ → CoordinateVector ι × CoordinateVector ι, ∃ δ > (0 : ℝ),
      α t₀ = (p, v) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), (α t).1 ∈ basisChartTarget e a) ∧
      ContDiffOn ℝ ∞ α (Icc (t₀ - δ) (t₀ + δ)) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        HasDerivAt α (geodesicSpray (basisCoordinateMetric g e a) (α t)) t) ∧
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ (liftedCurve e a α)
        (Icc (t₀ - δ) (t₀ + δ)) ∧
      liftedCurve e a α t₀ = (chartAt E a).symm (e.equivFunL.symm p) ∧
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        e.equivFunL ((chartAt E a) (liftedCurve e a α t)) = (α t).1 := by
  obtain ⟨α, δ, hδ, h₀, hm, hc, hd⟩ :=
    exists_smooth_geodesicSpray_integralCurve (basisCoordinateMetric g e a)
      (basisChartTarget e a) (basisChartTarget_isOpen e a)
      (basisCoordinateMetric_contDiffOn g e a) (basisCoordinateMetric_posDef g e a) p v hp t₀
  refine ⟨α, δ, hδ, h₀, hm, hc, hd, liftedCurve_contMDiffOn e a α _ hc hm, ?_, ?_⟩
  · simp only [liftedCurve, h₀]
  · intro t ht
    exact liftedCurve_coordinates e a α t (hm t ht)

end OriginalManifold
end NumStability.Geometry.Manifold.RiemannianGeodesicSmoothCurve
