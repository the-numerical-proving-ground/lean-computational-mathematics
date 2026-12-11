import ComputationalMathematics.HDP.Metric.Sphere.FunctionalPolarization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Compact polarization orbits

Arzela-Ascoli supplies compact closures of finite polarization orbits within a
common Lipschitz family. Each concrete spherical datum has actual reflection
and metric fields, including points on the equator.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology BigOperators BoundedContinuousFunction
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
set_option backward.isDefEq.respectTransparency false

namespace NumStability.HDP.Metric.Sphere.PolarizationOrbit
open Set _root_.NumStability.HDP.Metric
open scoped NNReal InnerProductSpace BoundedContinuousFunction
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.FunctionalPolarization

section Ascoli
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The bounded continuous real functions that are `L`-Lipschitz and bounded in norm by `M`. -/
def boundedLipschitzFamily (L : ℝ≥0) (M : ℝ) : Set (X →ᵇ ℝ) :=
  {f | LipschitzWith L f ∧ ∀ x, ‖f x‖ ≤ M}

/-- The continuous real functions that are `L`-Lipschitz and bounded in norm by `M`. -/
def continuousLipschitzFamily (L : ℝ≥0) (M : ℝ) : Set C(X, ℝ) :=
  {f | LipschitzWith L f ∧ ∀ x, ‖f x‖ ≤ M}

omit [CompactSpace X] in
theorem isClosed_boundedLipschitzFamily (L : ℝ≥0) (M : ℝ) :
    IsClosed (boundedLipschitzFamily (X := X) L M) := by
  have hLip : IsClosed {f : X →ᵇ ℝ | LipschitzWith L f} := by
    change IsClosed ((fun f : X →ᵇ ℝ => (f : X → ℝ)) ⁻¹'
      {g : X → ℝ | LipschitzWith L g})
    have hclosed : IsClosed {g : X → ℝ | LipschitzWith L g} :=
      isClosed_setOfPred_lipschitzWith (α := X) (β := ℝ) L
    exact IsClosed.preimage
      (show Continuous (fun f : X →ᵇ ℝ => (f : X → ℝ)) from
        BoundedContinuousFunction.continuous_coe) hclosed
  have hBd : IsClosed {f : X →ᵇ ℝ | ∀ x, ‖f x‖ ≤ M} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le
      ((continuous_apply x).comp BoundedContinuousFunction.continuous_coe).norm continuous_const
  exact hLip.inter hBd

omit [CompactSpace X] in
theorem equicontinuous_boundedLipschitzFamily (L : ℝ≥0) (M : ℝ) :
    Equicontinuous (fun f : boundedLipschitzFamily (X := X) L M =>
      (f.val : X → ℝ)) := by
  apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (L : ℝ) * r)
  · have hc : Continuous (fun r : ℝ => (L : ℝ) * r) := continuous_const.mul continuous_id
    simpa only [mul_zero] using hc.tendsto (0 : ℝ)
  · intro x y f
    exact f.property.1.dist_le_mul x y

/-- Actual Arzela-Ascoli compactness, with no nonempty-X or positive-L restriction. -/
theorem isCompact_boundedLipschitzFamily (L : ℝ≥0) (M : ℝ) :
    IsCompact (boundedLipschitzFamily (X := X) L M) := by
  apply BoundedContinuousFunction.arzela_ascoli₂ (Icc (-M) M) isCompact_Icc
    (boundedLipschitzFamily (X := X) L M) (isClosed_boundedLipschitzFamily L M)
  · intro f x hf
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hf.2 x)
  · exact equicontinuous_boundedLipschitzFamily L M

/-- Compact in C(X,R)'s actual uniform/supnorm topology, by its isometric
identification with the bounded continuous maps on compact X. -/
theorem isCompact_continuousLipschitzFamily (L : ℝ≥0) (M : ℝ) :
    IsCompact (continuousLipschitzFamily (X := X) L M) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact X ℝ
  have heq : e.symm '' boundedLipschitzFamily (X := X) L M =
      continuousLipschitzFamily (X := X) L M := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨e f, hf, e.symm_apply_apply f⟩
  rw [← heq]
  exact (isCompact_boundedLipschitzFamily (X := X) L M).image e.symm.continuous

end Ascoli

section PointwiseValues
variable {X : Type*}

/-- Polarization only selects one of the existing reflected values. -/
theorem functionalPolarization_value_cases (σ : X → X) (H : Set X)
    (f : X → ℝ) (x : X) :
    functionalPolarization σ H f x = f x ∨
      functionalPolarization σ H f x = f (σ x) := by
  classical
  by_cases hx : x ∈ H
  · rw [functionalPolarization_pos σ H f hx]
    rcases le_total (f x) (f (σ x)) with h | h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)
  · rw [functionalPolarization_neg σ H f hx]
    rcases le_total (f x) (f (σ x)) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)

theorem functionalPolarization_range_subset (σ : X → X) (H : Set X)
    (f : X → ℝ) : range (functionalPolarization σ H f) ⊆ range f := by
  rintro z ⟨x, rfl⟩
  rcases functionalPolarization_value_cases σ H f x with h | h
  · exact ⟨x, h.symm⟩
  · exact ⟨σ x, h.symm⟩

theorem functionalPolarization_norm_bound (σ : X → X) (H : Set X)
    (f : X → ℝ) {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) (x : X) :
    ‖functionalPolarization σ H f x‖ ≤ M := by
  rcases functionalPolarization_value_cases σ H f x with h | h
  · rw [h]; exact hf x
  · rw [h]; exact hf (σ x)

/-- Comparing two polarized functions at the same point needs no reflection
hypotheses: the same branch applies to both max/min expressions. -/
theorem functionalPolarization_dist_bound (σ : X → X) (H : Set X)
    (f g : X → ℝ) {D : ℝ} (hfg : ∀ x, dist (f x) (g x) ≤ D) (x : X) :
    dist (functionalPolarization σ H f x) (functionalPolarization σ H g x) ≤ D := by
  classical
  by_cases hx : x ∈ H
  · rw [functionalPolarization_pos σ H f hx, functionalPolarization_pos σ H g hx,
      Real.dist_eq]
    exact (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by simpa only [Real.dist_eq] using hfg x)
        (by simpa only [Real.dist_eq] using hfg (σ x)))
  · rw [functionalPolarization_neg σ H f hx, functionalPolarization_neg σ H g hx,
      Real.dist_eq]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by simpa only [Real.dist_eq] using hfg x)
        (by simpa only [Real.dist_eq] using hfg (σ x)))

end PointwiseValues

/-- Actual one-step geometric data. No compactness or desired enlargement
conclusion is a field. Compact X will be a separate, genuine domain assumption. -/
structure PolarizationDatum (X : Type*) [MetricSpace X] where
  /-- The reflection: an involutive isometry of the space. -/
  sigma : X → X
  involutive : Function.Involutive sigma
  isometry : Isometry sigma
  /-- The continuous height function whose nonnegative part is the favored half. -/
  height : X → ℝ
  height_continuous : Continuous height
  half_cover : ∀ x, 0 ≤ height x ∨ 0 ≤ height (sigma x)
  boundary_fixed : ∀ x, height x = 0 → sigma x = x
  same_half_dist : ∀ x y, 0 ≤ height x → 0 ≤ height y →
    dist x y ≤ dist x (sigma y)

section Operators
variable {X : Type*} [MetricSpace X]

/-- Actual operator on continuous functions; boundary gluing is proved by the
retained functional library, not assumed as an arbitrary operator property. -/
def polarizeContinuous (d : PolarizationDatum X) (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨functionalPolarization d.sigma {x | 0 ≤ d.height x} f,
    continuous_functionalPolarization d.sigma d.isometry.continuous d.height
      d.height_continuous d.boundary_fixed f.continuous⟩

@[simp] theorem polarizeContinuous_apply (d : PolarizationDatum X) (f : C(X, ℝ)) (x : X) :
    polarizeContinuous d f x =
      functionalPolarization d.sigma {x | 0 ≤ d.height x} f x := rfl

theorem polarizeContinuous_preserves_lipschitz (d : PolarizationDatum X)
    {L : ℝ≥0} {f : C(X, ℝ)} (hf : LipschitzWith L f) :
    LipschitzWith L (polarizeContinuous d f) := by
  exact functionalPolarization_lipschitz d.sigma d.involutive d.isometry
    {x | 0 ≤ d.height x} d.half_cover d.same_half_dist hf

theorem polarizeContinuous_preserves_bound (d : PolarizationDatum X)
    {f : C(X, ℝ)} {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) :
    ∀ x, ‖polarizeContinuous d f x‖ ≤ M :=
  functionalPolarization_norm_bound d.sigma {x | 0 ≤ d.height x} f hf

variable [CompactSpace X]

/-- Supnorm nonexpansiveness, in the real continuous-map metric. -/
theorem polarizeContinuous_lipschitz (d : PolarizationDatum X) :
    LipschitzWith 1 (polarizeContinuous d) := by
  apply LipschitzWith.mk_one
  intro f g
  apply (ContinuousMap.dist_le dist_nonneg).2
  exact functionalPolarization_dist_bound d.sigma {x | 0 ≤ d.height x} f g
    (fun x => ContinuousMap.dist_apply_le_dist x)

theorem continuous_polarizeContinuous (d : PolarizationDatum X) :
    Continuous (polarizeContinuous d) := (polarizeContinuous_lipschitz d).continuous

end Operators

section FiniteOrbit
variable {X I : Type*} [MetricSpace X]

/-- All finite words, including the empty word. No direction selection or
convergence property is built into the definition. -/
def finitePolarizationOrbit (D : I → PolarizationDatum X) (f₀ : C(X, ℝ)) : Set C(X, ℝ) :=
  {f | ∃ w : List I, f = w.foldl (fun (g : C(X, ℝ)) i => polarizeContinuous (D i) g) f₀}

theorem initial_mem_finitePolarizationOrbit (D : I → PolarizationDatum X) (f₀ : C(X, ℝ)) :
    f₀ ∈ finitePolarizationOrbit D f₀ := ⟨[], rfl⟩

theorem finitePolarizationOrbit_nonempty (D : I → PolarizationDatum X) (f₀ : C(X, ℝ)) :
    (finitePolarizationOrbit D f₀).Nonempty :=
  ⟨f₀, initial_mem_finitePolarizationOrbit D f₀⟩

/-- Exact induction: every finite word preserves both bounds. -/
theorem foldl_polarization_invariants (D : I → PolarizationDatum X) (w : List I)
    {L : ℝ≥0} {M : ℝ} {f : C(X, ℝ)}
    (hfL : LipschitzWith L f) (hfM : ∀ x, ‖f x‖ ≤ M) :
    LipschitzWith L
      ((w.foldl (fun (g : C(X, ℝ)) i => polarizeContinuous (D i) g) f : C(X, ℝ)) : X → ℝ) ∧
      ∀ x, ‖(w.foldl (fun (g : C(X, ℝ)) i => polarizeContinuous (D i) g) f : C(X, ℝ)) x‖ ≤ M := by
  induction w generalizing f with
  | nil => exact ⟨hfL, hfM⟩
  | cons i w ih =>
    exact ih (polarizeContinuous_preserves_lipschitz (D i) hfL)
      (polarizeContinuous_preserves_bound (D i) hfM)

theorem finitePolarizationOrbit_stable (D : I → PolarizationDatum X) (f₀ : C(X, ℝ)) (i : I) :
    MapsTo (polarizeContinuous (D i)) (finitePolarizationOrbit D f₀)
      (finitePolarizationOrbit D f₀) := by
  rintro f ⟨w, rfl⟩
  refine ⟨w ++ [i], ?_⟩
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]

variable [CompactSpace X]

theorem finitePolarizationOrbit_subset_family (D : I → PolarizationDatum X)
    {L : ℝ≥0} (f₀ : C(X, ℝ)) (hf₀ : LipschitzWith L f₀) :
    finitePolarizationOrbit D f₀ ⊆ continuousLipschitzFamily L ‖f₀‖ := by
  rintro f ⟨w, rfl⟩
  exact foldl_polarization_invariants D w hf₀ (fun x => f₀.norm_coe_le_norm x)

/-- Compactness is derived from Ascoli and the actual finite-word invariants. -/
theorem isCompact_closure_finitePolarizationOrbit (D : I → PolarizationDatum X)
    {L : ℝ≥0} (f₀ : C(X, ℝ)) (hf₀ : LipschitzWith L f₀) :
    IsCompact (closure (finitePolarizationOrbit D f₀)) := by
  have hK := isCompact_continuousLipschitzFamily (X := X) L ‖f₀‖
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal (finitePolarizationOrbit_subset_family D f₀ hf₀) hK.isClosed)

theorem closure_finitePolarizationOrbit_subset_family (D : I → PolarizationDatum X)
    {L : ℝ≥0} (f₀ : C(X, ℝ)) (hf₀ : LipschitzWith L f₀) :
    closure (finitePolarizationOrbit D f₀) ⊆ continuousLipschitzFamily L ‖f₀‖ := by
  exact closure_minimal (finitePolarizationOrbit_subset_family D f₀ hf₀)
    (isCompact_continuousLipschitzFamily (X := X) L ‖f₀‖).isClosed

/-- Stability holds for each generator because that actual supnorm operator is
continuous, and finite words are closed under appending its index. -/
theorem closure_finitePolarizationOrbit_stable (D : I → PolarizationDatum X)
    (f₀ : C(X, ℝ)) (i : I) :
    MapsTo (polarizeContinuous (D i)) (closure (finitePolarizationOrbit D f₀))
      (closure (finitePolarizationOrbit D f₀)) :=
  (finitePolarizationOrbit_stable D f₀ i).closure (continuous_polarizeContinuous (D i))

omit [CompactSpace X] in
theorem closure_finitePolarizationOrbit_nonempty (D : I → PolarizationDatum X)
    (f₀ : C(X, ℝ)) : (closure (finitePolarizationOrbit D f₀)).Nonempty :=
  ⟨f₀, subset_closure (initial_mem_finitePolarizationOrbit D f₀)⟩

/-- The combined genuine compact stable orbit-closure conclusion. -/
theorem finitePolarizationOrbit_closure_data (D : I → PolarizationDatum X)
    {L : ℝ≥0} (f₀ : C(X, ℝ)) (hf₀ : LipschitzWith L f₀) :
    (closure (finitePolarizationOrbit D f₀)).Nonempty ∧
    IsCompact (closure (finitePolarizationOrbit D f₀)) ∧
    (∀ i, MapsTo (polarizeContinuous (D i)) (closure (finitePolarizationOrbit D f₀))
      (closure (finitePolarizationOrbit D f₀))) ∧
    closure (finitePolarizationOrbit D f₀) ⊆ continuousLipschitzFamily L ‖f₀‖ := by
  exact ⟨closure_finitePolarizationOrbit_nonempty D f₀,
    isCompact_closure_finitePolarizationOrbit D f₀ hf₀,
    closure_finitePolarizationOrbit_stable D f₀,
    closure_finitePolarizationOrbit_subset_family D f₀ hf₀⟩

end FiniteOrbit

section ActualSpheres
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every datum field is supplied by the actual reflection
geometry, including fixed equator points. -/
def spherePolarizationDatum (u : E) (hu : ‖u‖ = 1) (R : ℝ) :
    PolarizationDatum (RadiusSphere E R) where
  sigma := sphereReflection u hu R
  involutive := sphereReflection_involutive u hu R
  isometry := sphereReflection_isometry u hu R
  height := fun x => ⟪x.val, u⟫_ℝ
  height_continuous := continuous_subtype_val.inner continuous_const
  half_cover := fun x => reflection_half_cover u hu x.val
  boundary_fixed := sphereReflection_eq_self_of_inner_zero u hu R
  same_half_dist := fun x y hx hy => reflection_same_half_dist_le u hu x.val y.val hx hy

/-- Actual pole-favoring normals; it may be empty in the zero-dimensional case. -/
def PoleUnitNormals (p : E) := {u : E // ‖u‖ = 1 ∧ 0 ≤ ⟪p, u⟫_ℝ}

end ActualSpheres

section FiniteDimensionalEuclidean

/-- Actual compactness of the norm-level subtype for every dimension and radius.
No probability-law existence is inferred for an empty sphere. -/
instance euclideanRadiusSphereCompact (n : ℕ) (R : ℝ) :
    CompactSpace (RadiusSphere (Euclidean n) R) := by
  apply (isCompact_iff_compactSpace (s := {x : Euclidean n | ‖x‖ = R})).mp
  have h := isCompact_sphere (0 : Euclidean n) R
  simpa only [Metric.sphere, dist_eq_norm, sub_zero] using h

/-- For each pole-favoring unit normal `u`, the polarization datum on the Euclidean sphere of
radius `R` given by reflection across the hyperplane orthogonal to `u`. -/
def euclideanPoleData (n : ℕ) (R : ℝ) (p : Euclidean n) :
    PoleUnitNormals p → PolarizationDatum (RadiusSphere (Euclidean n) R) :=
  fun u => spherePolarizationDatum u.val u.property.1 R

/-- Concrete finite-dimensional sphere orbit closure: no requested compactness,
stability, invariant-limit or cap-minimality fact is left as an input. -/
theorem euclidean_pole_orbit_closure_data (n : ℕ) (R : ℝ) (p : Euclidean n)
    {L : ℝ≥0} (f₀ : C(RadiusSphere (Euclidean n) R, ℝ)) (hf₀ : LipschitzWith L f₀) :
    (closure (finitePolarizationOrbit (euclideanPoleData n R p) f₀)).Nonempty ∧
    IsCompact (closure (finitePolarizationOrbit (euclideanPoleData n R p) f₀)) ∧
    (∀ u, MapsTo (polarizeContinuous (euclideanPoleData n R p u))
      (closure (finitePolarizationOrbit (euclideanPoleData n R p) f₀))
      (closure (finitePolarizationOrbit (euclideanPoleData n R p) f₀))) ∧
    closure (finitePolarizationOrbit (euclideanPoleData n R p) f₀) ⊆
      continuousLipschitzFamily L ‖f₀‖ :=
  finitePolarizationOrbit_closure_data (euclideanPoleData n R p) f₀ hf₀

end FiniteDimensionalEuclidean
end NumStability.HDP.Metric.Sphere.PolarizationOrbit
