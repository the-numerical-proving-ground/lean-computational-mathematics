import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionNormInvariantLaw.Bridges

/-!
# Equivalence of the coordinate and metric-sphere projection-norm statements

The coordinate statement `Statement` is equivalent to `ProjectionNormLipschitzTail.Statement`,
with the same constant. The Lipschitz bound on coordinate unit vectors is equivalent to the
optimal Lipschitz constant on the metric sphere being at most one, and random unit vectors with
orthogonally invariant events correspond to random points of the metric sphere with the
normalized surface measure.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Contract.ProjectionNormInvariantLaw
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Metric.Sphere.Coordinates (NSphere coordinates toNormSphere
  normSphere_coordinates_unit measurable_coordinates_norm measurable_lift_norm
  norm_lift_hasLaw_of_invariant invariant_coordinates_of_hasLaw)

theorem projectionNorm_coordinates (n : ℕ) (P : Mat n) (x : NSphere n) :
    ProjectionNorm n P (coordinates n x.val) =
      ‖NumStability.HDP.ProjectorMatrixGrassmannian.projectedVector n P x.val‖ :=
  projectionNorm_eq n P (coordinates n x.val)

theorem chord_lift (n : ℕ) (x y : Vec n) (hx : Unit n x) (hy : Unit n y) :
    dist (toNormSphere n x hx) (toNormSphere n y hy) =
      Length n (fun i => x i - y i) :=
  (chord_eq n (toNormSphere n x hx) (toNormSphere n y hy)).symm

/-- The norm of the projection `P x` of a point `x` of the metric unit sphere. -/
def sphereProjectionNorm (n : ℕ) (P : Mat n) (x : NSphere n) : ℝ :=
  ‖NumStability.HDP.ProjectorMatrixGrassmannian.projectedVector n P x.val‖

theorem deterministic_iff (n : ℕ) (P : Mat n) :
    ((nonnegativeAdmissible (sphereProjectionNorm n P)).Nonempty ∧
      sInf (nonnegativeAdmissible (sphereProjectionNorm n P)) ≤ 1) ↔
      ∀ x y : Vec n, Unit n x → Unit n y →
        |ProjectionNorm n P x - ProjectionNorm n P y| ≤
          Length n (fun i => x i - y i) := by
  constructor
  · rintro ⟨hne, hopt⟩ x y hx hy
    have hOne : (1 : ℝ) ∈ nonnegativeAdmissible (sphereProjectionNorm n P) :=
      (mem_nonnegativeAdmissible_iff_sInf_le (sphereProjectionNorm n P) hne 1).mpr hopt
    have h := hOne.2 (toNormSphere n x hx) (toNormSphere n y hy)
    have hfx : sphereProjectionNorm n P (toNormSphere n x hx) = ProjectionNorm n P x :=
      (projectionNorm_eq n P x).symm
    have hfy : sphereProjectionNorm n P (toNormSphere n y hy) = ProjectionNorm n P y :=
      (projectionNorm_eq n P y).symm
    rw [Real.dist_eq, one_mul, hfx, hfy, chord_lift] at h
    exact h
  · intro h
    have hOne : (1 : ℝ) ∈ nonnegativeAdmissible (sphereProjectionNorm n P) := by
      refine ⟨by norm_num, ?_⟩
      intro x y
      have hxy := h (coordinates n x.val) (coordinates n y.val)
        (normSphere_coordinates_unit n x) (normSphere_coordinates_unit n y)
      rw [projectionNorm_coordinates, projectionNorm_coordinates, chord_eq] at hxy
      simpa only [sphereProjectionNorm, Real.dist_eq, one_mul] using hxy
    exact ⟨⟨1, hOne⟩, sInf_nonnegativeAdmissible_le hOne⟩

/-- The coordinate statement is equivalent to the statement on the metric unit sphere, with
the same constant and in the same universe. -/
theorem statement_iff_alternative : Statement.{u} ↔ ProjectionNormLipschitzTail.Statement.{u} := by
  constructor
  · rintro ⟨c, hc, hall⟩
    refine ⟨c, hc, ?_⟩
    intro n hn m hmn P hP
    have h := hall n hn m hmn P ((projector_iff n m P).mpr hP)
    refine ⟨(deterministic_iff n P).mpr h.1, ?_⟩
    intro Ω _ μ _ X hX hLaw t ht
    let Y : Ω → Vec n := fun ω => coordinates n (X ω).val
    have hY : Measurable Y := (measurable_coordinates_norm n).comp hX
    have hunit : ∀ ω, Unit n (Y ω) := fun ω => normSphere_coordinates_unit n (X ω)
    have hInv : Coordinates.Invariant n μ Y := invariant_coordinates_of_hasLaw n μ X hX hLaw
    have htail := h.2 Ω μ Y hY hunit hInv t ht
    simpa only [Y, projectionNorm_coordinates] using htail
  · rintro ⟨c, hc, hall⟩
    refine ⟨c, hc, ?_⟩
    intro n hn m hmn P hP
    have h := hall n hn m hmn P ((projector_iff n m P).mp hP)
    refine ⟨(deterministic_iff n P).mp h.1, ?_⟩
    intro Ω _ μ _ X hX hunit hInv t ht
    let Y : Ω → NSphere n := fun ω => toNormSphere n (X ω) (hunit ω)
    have hY : Measurable Y := measurable_lift_norm n X hX hunit
    have hLaw : HasLaw Y (unitArea n) μ :=
      norm_lift_hasLaw_of_invariant n hn μ X hX hunit hInv
    have htail := h.2 Ω μ Y hY hLaw t ht
    have hpoint (ω : Ω) :
        ‖NumStability.HDP.ProjectorMatrixGrassmannian.projectedVector n P (Y ω).val‖ =
          ProjectionNorm n P (X ω) := (projectionNorm_eq n P (X ω)).symm
    simpa only [hpoint] using htail

end NumStability.HDP.Contract.ProjectionNormInvariantLaw
