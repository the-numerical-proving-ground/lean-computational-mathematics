import ComputationalMathematics.HDP.Metric.Sphere.Defs
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The one-dimensional sphere and its canonical probability law

The real unit sphere in dimension one consists of two endpoints. Orthogonal
invariance of its canonical law gives mass one half to each endpoint. The
coordinate is continuous and injective, and every value between the endpoints
is a median. The results transport to the norm-level sphere at every positive
radius, including the square-root-dimension normalization.

The module also computes closed hemisphere neighborhoods and bounds the size
of pairwise epsilon-orthogonal families in dimension one.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

namespace NumStability.HDP.Metric.Sphere.TwoPoint

/-- The one-dimensional Euclidean space. -/
abbrev Line := EuclideanSpace ℝ (Fin 1)
/-- The unit sphere of the one-dimensional Euclidean space, consisting of two points. -/
abbrev UnitSphereOne := Metric.sphere (0 : Line) 1

/-- Positive endpoint in the actual Euclidean unit-sphere subtype. -/
def plus : UnitSphereOne :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Negative endpoint in the actual Euclidean unit-sphere subtype. -/
def minus : UnitSphereOne :=
  ⟨EuclideanSpace.single 0 (-1), by simp⟩

/-- The real identity coordinate on the one-dimensional unit sphere. -/
def coordinate (x : UnitSphereOne) : ℝ := (x : Line) 0

@[simp] theorem coordinate_plus : coordinate plus = 1 := by
  simp [coordinate, plus]

@[simp] theorem coordinate_minus : coordinate minus = -1 := by
  simp [coordinate, minus]

/-- Every unit vector has its only coordinate equal to one of the two endpoints. -/
theorem unit_coordinate_cases (x : Line) (hx : ‖x‖ = 1) :
    x 0 = 1 ∨ x 0 = -1 := by
  have hsq : (x 0) ^ 2 = 1 := by
    have h : ‖x‖ ^ 2 = 1 := by rw [hx]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] using h
  exact sq_eq_one_iff.mp hsq

/-- Geometry alone, with no probability-law premise. -/
theorem unit_vector_cases (x : Line) (hx : ‖x‖ = 1) :
    x = EuclideanSpace.single 0 1 ∨ x = EuclideanSpace.single 0 (-1) := by
  rcases unit_coordinate_cases x hx with hp | hm
  · left
    ext i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst i
    simpa using hp
  · right
    ext i
    have hi : i = (0 : Fin 1) := Fin.eq_zero i
    subst i
    simpa using hm

/-- There are exactly two points of the one-dimensional unit-sphere subtype. -/
theorem unit_sphere_cases (x : UnitSphereOne) : x = plus ∨ x = minus := by
  have hx : ‖(x : Line)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  rcases unit_vector_cases (x : Line) hx with hp | hm
  · exact Or.inl (Subtype.ext hp)
  · exact Or.inr (Subtype.ext hm)

theorem plus_ne_minus : plus ≠ minus := by
  intro h
  have hh := congrArg coordinate h
  norm_num at hh

theorem sphere_univ_eq_pair : (Set.univ : Set UnitSphereOne) = {plus} ∪ {minus} := by
  ext x
  simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, true_iff]
  exact unit_sphere_cases x

/-- The only coordinate has absolute value one for every ambient unit vector. -/
theorem unit_coordinate_abs (x : Line) (hx : ‖x‖ = 1) : |x 0| = 1 := by
  rcases unit_coordinate_cases x hx with h | h <;> simp [h]

/-- Every pair of ambient unit vectors in real dimension one has absolute inner product one. -/
theorem abs_inner_eq_one (x y : Line) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |inner ℝ x y| = 1 := by
  rcases unit_vector_cases x hx with h | h
  · rw [h, EuclideanSpace.inner_single_left (𝕜 := ℝ)]
    simpa using unit_coordinate_abs y hy
  · rw [h, EuclideanSpace.inner_single_left (𝕜 := ℝ)]
    simpa using unit_coordinate_abs y hy

/-- In particular, no two unit vectors satisfy the epsilon-orthogonality
condition when epsilon is below one (even if the vectors are allowed to coincide). -/
theorem no_epsilon_orthogonal_pair {ε : ℝ} (hε : ε < 1)
    (x y : Line) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ¬ |inner ℝ x y| ≤ ε := by
  rw [abs_inner_eq_one x y hx hy]
  exact not_le_of_gt hε

/-- A pairwise epsilon-orthogonal family of unit vectors in real dimension one
has at most one index. No sphere-concentration hypothesis is used. -/
theorem epsilon_orthogonal_family_subsingleton {ι : Type*} {ε : ℝ}
    (hε : ε < 1) (v : ι → Line) (hv : ∀ i, ‖v i‖ = 1)
    (hpair : ∀ i j, i ≠ j → |inner ℝ (v i) (v j)| ≤ ε) :
    Subsingleton ι := by
  refine ⟨fun i j => ?_⟩
  by_contra hij
  exact no_epsilon_orthogonal_pair hε (v i) (v j) (hv i) (hv j) (hpair i j hij)

/-- A finite pairwise epsilon-orthogonal family therefore has cardinality at most one. -/
theorem epsilon_orthogonal_family_card_le_one {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε : ε < 1) (v : ι → Line) (hv : ∀ i, ‖v i‖ = 1)
    (hpair : ∀ i j, i ≠ j → |inner ℝ (v i) (v j)| ≤ ε) :
    Fintype.card ι ≤ 1 := by
  exact Fintype.card_le_one_iff_subsingleton.mpr
    (epsilon_orthogonal_family_subsingleton hε v hv hpair)

/-- The canonical probability law, without replacing it by a two-point law. -/
abbrev sphereLaw : Measure UnitSphereOne :=
  @NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure 1

local instance : IsProbabilityMeasure sphereLaw :=
  NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure_isProbabilityMeasure
    (by decide : 0 < 1)

/-- The published Euclidean coordinate reflection acting on the sphere. -/
def flip : UnitSphereOne → UnitSphereOne :=
  NumStability.HDP.Vector.Spherical.unitSphereMap
    (NumStability.HDP.Vector.Spherical.coordinateSignFlip (0 : Fin 1))

@[simp] theorem flip_plus : flip plus = minus := by
  apply Subtype.ext
  ext i
  have hi : i = (0 : Fin 1) := Fin.eq_zero i
  subst i
  simp [flip, NumStability.HDP.Vector.Spherical.unitSphereMap, plus, minus,
    NumStability.HDP.Vector.Spherical.coordinateSignFlip_apply]

@[simp] theorem flip_minus : flip minus = plus := by
  apply Subtype.ext
  ext i
  have hi : i = (0 : Fin 1) := Fin.eq_zero i
  subst i
  simp [flip, NumStability.HDP.Vector.Spherical.unitSphereMap, plus, minus,
    NumStability.HDP.Vector.Spherical.coordinateSignFlip_apply]

theorem measurable_flip : Measurable flip :=
  NumStability.HDP.Vector.Spherical.measurable_unitSphereMap _

/-- Genuine invariance of the canonical law under the existing orthogonal reflection. -/
theorem map_sphereLaw_flip : Measure.map flip sphereLaw = sphereLaw :=
  NumStability.HDP.Vector.Spherical.map_uniformUnitSphereMeasure_unitSphereMap _

theorem flip_preimage_plus : flip ⁻¹' ({plus} : Set UnitSphereOne) = {minus} := by
  ext x
  rcases unit_sphere_cases x with rfl | rfl
  · simp [plus_ne_minus, plus_ne_minus.symm]
  · simp

/-- The equality of the two point masses follows from actual published invariance. -/
theorem endpoint_masses_equal : sphereLaw {plus} = sphereLaw {minus} := by
  have h := congrArg (fun μ : Measure UnitSphereOne => μ {plus}) map_sphereLaw_flip
  change (Measure.map flip sphereLaw) {plus} = sphereLaw {plus} at h
  rw [Measure.map_apply measurable_flip (measurableSet_singleton plus),
    flip_preimage_plus] at h
  exact h.symm

/-- Total mass one and reflection invariance determine the positive point mass. -/
theorem sphereLaw_plus : sphereLaw {plus} = (1 / 2 : ℝ≥0∞) := by
  have hd : Disjoint ({plus} : Set UnitSphereOne) {minus} :=
    Set.disjoint_singleton.mpr plus_ne_minus
  have hsum := measure_union (μ := sphereLaw) hd (measurableSet_singleton minus)
  rw [← sphere_univ_eq_pair, measure_univ, ← endpoint_masses_equal] at hsum
  apply (ENNReal.eq_div_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).2
  simpa only [two_mul] using hsum.symm

theorem sphereLaw_minus : sphereLaw {minus} = (1 / 2 : ℝ≥0∞) := by
  rw [← endpoint_masses_equal, sphereLaw_plus]

/-- The geometry gives a finite underlying subtype, independently of its measure. -/
theorem finite_unitSphereOne : Finite UnitSphereOne := by
  apply Finite.of_surjective (fun b : Bool => if b then plus else minus)
  intro x
  rcases unit_sphere_cases x with rfl | rfl
  · exact ⟨true, by simp⟩
  · exact ⟨false, by simp⟩

/-- Equality with the explicit two-point law is a conclusion, not a premise. -/
theorem sphereLaw_eq_half_dirac_add :
    sphereLaw = (1 / 2 : ℝ≥0∞) • Measure.dirac plus +
      (1 / 2 : ℝ≥0∞) • Measure.dirac minus := by
  let : Finite UnitSphereOne := finite_unitSphereOne
  apply Measure.ext_of_singleton
  intro x
  rcases unit_sphere_cases x with rfl | rfl
  · simp [add_apply, smul_apply, sphereLaw_plus, plus_ne_minus.symm]
  · simp [add_apply, smul_apply, sphereLaw_minus, plus_ne_minus]

/-- The source's two probability inequalities defining a median. -/
def IsCoordinateMedian (M : ℝ) : Prop :=
  (1 / 2 : ℝ≥0∞) ≤ sphereLaw {x | coordinate x ≤ M} ∧
    (1 / 2 : ℝ≥0∞) ≤ sphereLaw {x | M ≤ coordinate x}

/-- Every value between the two atoms is an actual median. -/
theorem isCoordinateMedian_of_mem_Icc {M : ℝ} (hM : M ∈ Set.Icc (-1 : ℝ) 1) :
    IsCoordinateMedian M := by
  constructor
  · rw [← sphereLaw_minus]
    apply measure_mono
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    simpa using hM.1
  · rw [← sphereLaw_plus]
    apply measure_mono
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    simpa using hM.2

/-- The complete median set is the interval [-1,1]. -/
theorem isCoordinateMedian_iff (M : ℝ) :
    IsCoordinateMedian M ↔ M ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · intro h
    constructor
    · by_contra hM
      have hlt : M < -1 := lt_of_not_ge hM
      have he : {x : UnitSphereOne | coordinate x ≤ M} = ∅ := by
        ext x
        rcases unit_sphere_cases x with rfl | rfl <;>
          simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            coordinate_plus, coordinate_minus] <;> linarith
      have hh := h.1
      rw [he, measure_empty] at hh
      norm_num at hh
    · by_contra hM
      have hlt : 1 < M := lt_of_not_ge hM
      have he : {x : UnitSphereOne | M ≤ coordinate x} = ∅ := by
        ext x
        rcases unit_sphere_cases x with rfl | rfl <;>
          simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            coordinate_plus, coordinate_minus] <;> linarith
      have hh := h.2
      rw [he, measure_empty] at hh
      norm_num at hh
  · exact isCoordinateMedian_of_mem_Icc

theorem coordinate_continuous : Continuous coordinate := by
  change Continuous (fun x : UnitSphereOne => (x : Line) 0)
  fun_prop

/-- The real coordinate pushforward of the genuine canonical law has masses one-half at ±1. -/
theorem map_coordinate_sphereLaw :
    Measure.map coordinate sphereLaw = (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) := by
  rw [sphereLaw_eq_half_dirac_add,
    Measure.map_add _ _ coordinate_continuous.measurable,
    Measure.map_smul _ coordinate_continuous.measurable.aemeasurable,
    Measure.map_smul _ coordinate_continuous.measurable.aemeasurable,
    Measure.map_dirac' coordinate_continuous.measurable,
    Measure.map_dirac' coordinate_continuous.measurable,
    coordinate_plus, coordinate_minus]

theorem coordinate_injective : Function.Injective coordinate := by
  intro x y h
  apply Subtype.ext
  ext i
  have hi : i = (0 : Fin 1) := Fin.eq_zero i
  subst i
  exact h

/-- Nonuniqueness uses the genuine probability law, for a continuous injective coordinate. -/
theorem coordinate_median_nonunique :
    ∃ M₁ M₂ : ℝ, M₁ ≠ M₂ ∧ IsCoordinateMedian M₁ ∧ IsCoordinateMedian M₂ := by
  refine ⟨0, 1, by norm_num, ?_, ?_⟩
  · exact isCoordinateMedian_of_mem_Icc (by constructor <;> norm_num)
  · exact isCoordinateMedian_of_mem_Icc (by constructor <;> norm_num)

/-- The literal closed hemisphere on the actual sphere subtype. -/
def hemisphere : Set UnitSphereOne := {x | coordinate x ≤ 0}

theorem hemisphere_eq_singleton : hemisphere = {minus} := by
  ext x
  rcases unit_sphere_cases x with rfl | rfl <;>
    norm_num [hemisphere, plus_ne_minus, plus_ne_minus.symm]

theorem sphereLaw_hemisphere : sphereLaw hemisphere = (1 / 2 : ℝ≥0∞) := by
  rw [hemisphere_eq_singleton, sphereLaw_minus]

/-- Exact witnessed closed-radius neighborhood. No infimum-distance thickening is used. -/
def witnessedNeighborhood (A : Set UnitSphereOne) (t : ℝ) : Set UnitSphereOne :=
  {x | ∃ y ∈ A, dist x y ≤ t}

theorem dist_plus_minus : dist plus minus = 2 := by
  change dist (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) = 2
  rw [PiLp.dist_single_same]
  norm_num [Real.dist_eq]

theorem mem_hemisphere_neighborhood_iff (x : UnitSphereOne) (t : ℝ) :
    x ∈ witnessedNeighborhood hemisphere t ↔ dist x minus ≤ t := by
  simp [witnessedNeighborhood, hemisphere_eq_singleton]

/-- Below the distance two, only the original hemisphere atom is present. -/
theorem hemisphere_neighborhood_eq_singleton {t : ℝ} (ht : 0 ≤ t) (ht2 : t < 2) :
    witnessedNeighborhood hemisphere t = {minus} := by
  ext x
  rcases unit_sphere_cases x with rfl | rfl
  · simp [mem_hemisphere_neighborhood_iff, dist_plus_minus,
      not_le_of_gt ht2, plus_ne_minus]
  · simp [mem_hemisphere_neighborhood_iff, ht]

/-- At distance two and beyond, the actual positive atom has the negative atom as witness. -/
theorem hemisphere_neighborhood_eq_univ {t : ℝ} (ht : 2 ≤ t) :
    witnessedNeighborhood hemisphere t = Set.univ := by
  ext x
  rcases unit_sphere_cases x with rfl | rfl
  · simp [mem_hemisphere_neighborhood_iff, dist_plus_minus, ht]
  · have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 2).trans ht
    simp [mem_hemisphere_neighborhood_iff, ht0]

/-- Exact canonical-law enlargement table, including t=0 and t=2. -/
theorem sphereLaw_hemisphere_neighborhood {t : ℝ} (ht : 0 ≤ t) :
    sphereLaw (witnessedNeighborhood hemisphere t) =
      if t < 2 then (1 / 2 : ℝ≥0∞) else 1 := by
  by_cases ht2 : t < 2
  · rw [ite_eq_left ht2, hemisphere_neighborhood_eq_singleton ht ht2, sphereLaw_minus]
  · rw [ite_eq_right ht2, hemisphere_neighborhood_eq_univ (le_of_not_gt ht2), measure_univ]


open NumStability.HDP.Metric.Sphere

/-- The unit sphere of the one-dimensional Euclidean space, as a norm sphere. -/
abbrev NormSphereOne := RadiusSphere (Euclidean 1) 1

/-- The single coordinate of a point of the one-dimensional unit sphere. -/
def normCoordinate (x : NormSphereOne) : ℝ := x.val 0

@[simp] theorem normCoordinate_metricToNorm (x : UnitSphereOne) :
    normCoordinate (metricToNormSphere 1 x) = coordinate x := by rfl

theorem normCoordinate_continuous : Continuous normCoordinate := by
  change Continuous (fun x : NormSphereOne => x.val 0)
  fun_prop

theorem normCoordinate_injective : Function.Injective normCoordinate := by
  intro x y h
  apply Subtype.ext
  ext i
  have hi : i = (0 : Fin 1) := Fin.eq_zero i
  subst i
  exact h

theorem area_one_eq_unitArea (n : ℕ) (h1 : (0 : ℝ) < 1) :
    area n 1 h1 = unitArea n := by
  unfold area
  have hmap : (radiusScale (1 : ℝ) h1 : RadiusSphere (Euclidean n) 1 →
      RadiusSphere (Euclidean n) 1) = id := by
    funext x
    apply Subtype.ext
    simp [radiusScale]
  rw [hmap, Measure.map_id]

theorem map_normCoordinate_unitArea :
    Measure.map normCoordinate (unitArea 1) = Measure.map coordinate sphereLaw := by
  let e : UnitSphereOne → NormSphereOne := fun x => metricToNormSphere 1 x
  have he : Measurable e := by fun_prop
  change Measure.map normCoordinate (Measure.map e sphereLaw) = _
  calc
    _ = Measure.map (normCoordinate ∘ e) sphereLaw :=
      Measure.map_map normCoordinate_continuous.measurable he
    _ = Measure.map coordinate sphereLaw := by congr 1

theorem norm_coordinate_median_real {M : ℝ} (hM : M ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ (unitArea 1).real {x | normCoordinate x ≤ M} ∧
      (1 / 2 : ℝ) ≤ (unitArea 1).real {x | M ≤ normCoordinate x} := by
  have hmed := isCoordinateMedian_of_mem_Icc hM
  have hleft := congrArg (fun μ : Measure ℝ => μ.real (Set.Iic M))
    map_normCoordinate_unitArea
  have hright := congrArg (fun μ : Measure ℝ => μ.real (Set.Ici M))
    map_normCoordinate_unitArea
  rw [map_measureReal_apply normCoordinate_continuous.measurable measurableSet_Iic,
    map_measureReal_apply coordinate_continuous.measurable measurableSet_Iic] at hleft
  rw [map_measureReal_apply normCoordinate_continuous.measurable measurableSet_Ici,
    map_measureReal_apply coordinate_continuous.measurable measurableSet_Ici] at hright
  constructor
  · change (1 / 2 : ℝ) ≤ (unitArea 1).real (normCoordinate ⁻¹' Set.Iic M)
    rw [hleft]
    have hh := ENNReal.toReal_mono (measure_ne_top sphereLaw _) hmed.1
    norm_num at hh
    exact hh
  · change (1 / 2 : ℝ) ≤ (unitArea 1).real (normCoordinate ⁻¹' Set.Ici M)
    rw [hright]
    have hh := ENNReal.toReal_mono (measure_ne_top sphereLaw _) hmed.2
    norm_num at hh
    exact hh

theorem norm_one_coordinate_counterexample :
    Continuous normCoordinate ∧ Function.Injective normCoordinate ∧
      ∃ M₁ M₂ : ℝ, M₁ ≠ M₂ ∧
        ((1 / 2 : ℝ) ≤ (unitArea 1).real {x | normCoordinate x ≤ M₁} ∧
          (1 / 2 : ℝ) ≤ (unitArea 1).real {x | M₁ ≤ normCoordinate x}) ∧
        ((1 / 2 : ℝ) ≤ (unitArea 1).real {x | normCoordinate x ≤ M₂} ∧
          (1 / 2 : ℝ) ≤ (unitArea 1).real {x | M₂ ≤ normCoordinate x}) := by
  refine ⟨normCoordinate_continuous, normCoordinate_injective, 0, 1, by norm_num, ?_, ?_⟩
  · exact norm_coordinate_median_real (by constructor <;> norm_num)
  · exact norm_coordinate_median_real (by constructor <;> norm_num)

/-- The single coordinate of a point of the one-dimensional sphere of radius `R`. -/
def scaledCoordinate (R : ℝ) (x : RadiusSphere (Euclidean 1) R) : ℝ := x.val 0

theorem scaledCoordinate_continuous (R : ℝ) : Continuous (scaledCoordinate R) := by
  change Continuous (fun x : RadiusSphere (Euclidean 1) R => x.val 0)
  fun_prop

theorem scaledCoordinate_injective (R : ℝ) : Function.Injective (scaledCoordinate R) := by
  intro x y h
  apply Subtype.ext
  ext i
  have hi : i = (0 : Fin 1) := Fin.eq_zero i
  subst i
  exact h

theorem scaled_coordinate_median_real (R : ℝ) (hR : 0 < R)
    {M : ℝ} (hM : M ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ (area 1 R hR).real {x | scaledCoordinate R x ≤ R * M} ∧
      (1 / 2 : ℝ) ≤ (area 1 R hR).real {x | R * M ≤ scaledCoordinate R x} := by
  have hmed := norm_coordinate_median_real hM
  let e : NormSphereOne → RadiusSphere (Euclidean 1) R := fun x => radiusScale R hR x
  have he : Measurable e := by fun_prop
  have hsetL : MeasurableSet {x | scaledCoordinate R x ≤ R * M} :=
    (isClosed_le (scaledCoordinate_continuous R) continuous_const).measurableSet
  have hsetR : MeasurableSet {x | R * M ≤ scaledCoordinate R x} :=
    (isClosed_le continuous_const (scaledCoordinate_continuous R)).measurableSet
  have hpreL : e ⁻¹' {x | scaledCoordinate R x ≤ R * M} =
      {x | normCoordinate x ≤ M} := by
    ext x
    change R * normCoordinate x ≤ R * M ↔ normCoordinate x ≤ M
    exact mul_le_mul_iff_right₀ hR
  have hpreR : e ⁻¹' {x | R * M ≤ scaledCoordinate R x} =
      {x | M ≤ normCoordinate x} := by
    ext x
    change R * M ≤ R * normCoordinate x ↔ M ≤ normCoordinate x
    exact mul_le_mul_iff_right₀ hR
  change (1 / 2 : ℝ) ≤ (Measure.map e (unitArea 1)).real {x | scaledCoordinate R x ≤ R * M} ∧
    (1 / 2 : ℝ) ≤ (Measure.map e (unitArea 1)).real {x | R * M ≤ scaledCoordinate R x}
  rw [map_measureReal_apply he hsetL, map_measureReal_apply he hsetR, hpreL, hpreR]
  exact hmed

theorem area_coordinate_counterexample (R : ℝ) (hR : 0 < R) :
    Continuous (scaledCoordinate R) ∧ Function.Injective (scaledCoordinate R) ∧
      ∃ M₁ M₂ : ℝ, M₁ ≠ M₂ ∧
        ((1 / 2 : ℝ) ≤ (area 1 R hR).real {x | scaledCoordinate R x ≤ M₁} ∧
          (1 / 2 : ℝ) ≤ (area 1 R hR).real {x | M₁ ≤ scaledCoordinate R x}) ∧
        ((1 / 2 : ℝ) ≤ (area 1 R hR).real {x | scaledCoordinate R x ≤ M₂} ∧
          (1 / 2 : ℝ) ≤ (area 1 R hR).real {x | M₂ ≤ scaledCoordinate R x}) := by
  refine ⟨scaledCoordinate_continuous R, scaledCoordinate_injective R, 0, R, hR.ne, ?_, ?_⟩
  · simpa only [mul_zero] using
      scaled_coordinate_median_real R hR (M := 0) (by constructor <;> norm_num)
  · simpa only [mul_one] using
      scaled_coordinate_median_real R hR (M := 1) (by constructor <;> norm_num)

theorem sqrt_dimension_one_coordinate_counterexample :
    let f : RadiusSphere (Euclidean 1) (Real.sqrt ((1 : ℕ) : ℝ)) → ℝ := fun x => x.val 0
    Continuous f ∧ Function.Injective f ∧
      ∃ M₁ M₂ : ℝ, M₁ ≠ M₂ ∧
        ((1 / 2 : ℝ) ≤ (sqrtDimensionArea 1 (by decide)).real {x | f x ≤ M₁} ∧
          (1 / 2 : ℝ) ≤ (sqrtDimensionArea 1 (by decide)).real {x | M₁ ≤ f x}) ∧
        ((1 / 2 : ℝ) ≤ (sqrtDimensionArea 1 (by decide)).real {x | f x ≤ M₂} ∧
          (1 / 2 : ℝ) ≤ (sqrtDimensionArea 1 (by decide)).real {x | M₂ ≤ f x}) := by
  dsimp only
  simpa only [sqrtDimensionArea, scaledCoordinate] using!
    area_coordinate_counterexample (Real.sqrt ((1 : ℕ) : ℝ)) (by positivity)

end NumStability.HDP.Metric.Sphere.TwoPoint
