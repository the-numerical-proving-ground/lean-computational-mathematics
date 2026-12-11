import ComputationalMathematics.HDP.Metric.Sphere.Defs
import ComputationalMathematics.Analysis.TestMatrices.Orthogonal.OrthogonalCoordinates
import Mathlib.Tactic

/-! Coordinate characterization of the complete canonical sphere probability.
Generic geometry and measure theory only: no source concentration theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Metric.Sphere.Coordinates
open NumStability
open NumStability.HDP.Metric.Sphere NumStability.HDP.Vector.Spherical
/-- Real coordinate vectors of length `n`. -/
abbrev Vec (n : ℕ) := Fin n → ℝ
/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
/-- The coordinate vector `x` has unit Euclidean length. -/
def Unit (n : ℕ) (x : Vec n) : Prop := (∑ i, x i ^ 2) = 1
/-- The Euclidean length of a coordinate vector. -/
def Length (n : ℕ) (x : Vec n) : ℝ := Real.sqrt (∑ i, x i ^ 2)
/-- The matrix-vector product of `Q` and `x`. -/
def Action (n : ℕ) (Q : Mat n) (x : Vec n) : Vec n :=
  fun i => ∑ j, Q i j * x j
/-- The columns of the matrix `Q` are orthonormal. -/
def Orthogonal (n : ℕ) (Q : Mat n) : Prop :=
  ∀ i j, (∑ k, Q k i * Q k j) = if i = j then 1 else 0
/-- The unit sphere of `ℝⁿ`, described as a metric sphere. -/
abbrev MSphere (n : ℕ) := NumStability.OrthogonalSphere n
/-- The unit sphere of `ℝⁿ`, described as a norm sphere. -/
abbrev NSphere (n : ℕ) := RadiusSphere (Euclidean n) 1

/-- The coordinate vector of a point of `ℝⁿ`. -/
def coordinates (n : ℕ) (x : Euclidean n) : Vec n := WithLp.ofLp x

theorem length_eq_norm (n : ℕ) (x : Vec n) :
    Length n x = ‖(WithLp.toLp 2 x : Euclidean n)‖ := by
  rw [Length, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

theorem normSphere_coordinates_unit (n : ℕ) (x : NSphere n) :
    Unit n (coordinates n x.val) := by
  have h := (EuclideanSpace.norm_sq_eq x.val).symm
  simpa only [coordinates, Unit, x.property, one_pow, Real.norm_eq_abs, sq_abs] using h

theorem metricSphere_coordinates_unit (n : ℕ) (x : MSphere n) :
    Unit n (coordinates n x.val) := by
  apply normSphere_coordinates_unit n ⟨x.val, ?_⟩
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

/-- A unit coordinate vector as a point of the metric unit sphere. -/
def toMetricSphere (n : ℕ) (x : Vec n) (hx : Unit n x) : MSphere n :=
  ⟨WithLp.toLp 2 x, by
    rw [Metric.mem_sphere, dist_zero_right, ← length_eq_norm]
    simp only [Length, Unit] at hx ⊢
    rw [hx, Real.sqrt_one]⟩

/-- A unit coordinate vector as a point of the norm unit sphere. -/
def toNormSphere (n : ℕ) (x : Vec n) (hx : Unit n x) : NSphere n :=
  metricToNormSphere n (toMetricSphere n x hx)

@[simp] theorem coordinates_toMetricSphere (n : ℕ) (x : Vec n) (hx : Unit n x) :
    coordinates n (toMetricSphere n x hx).val = x := rfl

@[simp] theorem coordinates_toNormSphere (n : ℕ) (x : Vec n) (hx : Unit n x) :
    coordinates n (toNormSphere n x hx).val = x := rfl

@[simp] theorem toNormSphere_coordinates (n : ℕ) (x : NSphere n) :
    toNormSphere n (coordinates n x.val) (normSphere_coordinates_unit n x) = x := by
  apply Subtype.ext
  exact WithLp.toLp_ofLp 2 x.val

theorem measurable_lift_metric {Ω : Type u} [MeasurableSpace Ω]
    (n : ℕ) (X : Ω → Vec n) (hX : Measurable X) (hunit : ∀ ω, Unit n (X ω)) :
    Measurable (fun ω => toMetricSphere n (X ω) (hunit ω)) := by
  apply Measurable.subtype_mk
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp hX

theorem measurable_lift_norm {Ω : Type u} [MeasurableSpace Ω]
    (n : ℕ) (X : Ω → Vec n) (hX : Measurable X) (hunit : ∀ ω, Unit n (X ω)) :
    Measurable (fun ω => toNormSphere n (X ω) (hunit ω)) :=
  (metricToNormSphere n).measurable.comp (measurable_lift_metric n X hX hunit)

theorem measurable_coordinates_norm (n : ℕ) :
    Measurable (fun x : NSphere n => coordinates n x.val) := by
  apply measurable_pi_iff.mpr
  intro i
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_subtype_val).measurable

theorem measurableEmbedding_coordinates_metric (n : ℕ) :
    MeasurableEmbedding (fun x : MSphere n => coordinates n x.val) := by
  exact (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe (Metric.isClosed_sphere.measurableSet))

theorem orthogonal_iff (n : ℕ) (Q : Mat n) :
    Orthogonal n Q ↔ Matrix.transpose (Q : Matrix (Fin n) (Fin n) ℝ) *
      (Q : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  constructor
  · intro h
    exact Matrix.ext h
  · intro h i j
    exact congrFun (congrFun h i) j

/-- The law of the random vector `X` under `μ` is invariant under every orthogonal matrix. -/
def Invariant {Ω : Type u} [MeasurableSpace Ω] (n : ℕ)
    (μ : Measure Ω) (X : Ω → Vec n) : Prop :=
  ∀ Q : Mat n, Orthogonal n Q → ∀ B : Set (Vec n), MeasurableSet B →
    μ {ω | X ω ∈ B} = μ {ω | Action n Q (X ω) ∈ B}

theorem coordinates_smul (n : ℕ) (U : RealOrthogonalGroup n) (x : MSphere n) :
    coordinates n (U • x).val = Action n (U : Mat n) (coordinates n x.val) := by
  ext i
  rfl

theorem uniform_sphere_invariant (n : ℕ) (U : RealOrthogonalGroup n) :
    Measure.map (fun x : MSphere n => U • x) (@uniformUnitSphereMeasure n) =
      @uniformUnitSphereMeasure n := by
  exact map_uniformUnitSphereMeasure_unitSphereMap
    (orthogonalGroupEuclideanLinearIsometryEquiv n U)

theorem measurable_action (n : ℕ) (Q : Mat n) : Measurable (Action n Q) := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun x : Vec n => ∑ j, Q i j * x j)
  fun_prop

theorem metric_lift_hasLaw_of_invariant {Ω : Type u} [MeasurableSpace Ω]
    (n : ℕ) (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Vec n) (hX : Measurable X) (hunit : ∀ ω, Unit n (X ω))
    (hInv : Invariant n μ X) :
    HasLaw (fun ω => toMetricSphere n (X ω) (hunit ω))
      (@uniformUnitSphereMeasure n) μ := by
  let F : Ω → MSphere n := fun ω => toMetricSphere n (X ω) (hunit ω)
  have hF : Measurable F := measurable_lift_metric n X hX hunit
  let ν : Measure (MSphere n) := Measure.map F μ
  let : IsProbabilityMeasure ν := inferInstance
  let : IsProbabilityMeasure (@uniformUnitSphereMeasure n) :=
    uniformUnitSphereMeasure_isProbabilityMeasure hn
  let : Nonempty (MSphere n) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩⟩
  have hν (U : RealOrthogonalGroup n) :
      Measure.map (fun x : MSphere n => U • x) ν = ν := by
    have hc := (measurableEmbedding_coordinates_metric n).measurable
    have hact : Measurable (fun x : MSphere n => U • x) := by fun_prop
    apply (measurableEmbedding_coordinates_metric n).map_injective
    change Measure.map (fun x : MSphere n => coordinates n x.val)
        (Measure.map (fun x : MSphere n => U • x) (Measure.map F μ)) =
      Measure.map (fun x : MSphere n => coordinates n x.val) (Measure.map F μ)
    rw [Measure.map_map hc hact, Measure.map_map (hc.comp hact) hF,
      Measure.map_map hc hF]
    have hleft : ((fun x : MSphere n => coordinates n x.val) ∘
        (fun x : MSphere n => U • x)) ∘ F = Action n (U : Mat n) ∘ X := by
      funext ω
      exact coordinates_smul n U (F ω)
    have hright : (fun x : MSphere n => coordinates n x.val) ∘ F = X := rfl
    rw [hleft, hright]
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply ((measurable_action n (U : Mat n)).comp hX) hB,
      Measure.map_apply hX hB]
    exact (hInv (U : Mat n)
      ((orthogonal_iff n (U : Mat n)).mpr
        ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.property)) B hB).symm
  refine ⟨hF.aemeasurable, ?_⟩
  exact measure_eq_of_invariant_probability_of_pretransitive
    (orthogonalGroup_action_pretransitive n) (normalizedOrthogonalHaar n)
    ν (@uniformUnitSphereMeasure n) hν (uniform_sphere_invariant n)

theorem norm_lift_hasLaw_of_invariant {Ω : Type u} [MeasurableSpace Ω]
    (n : ℕ) (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Vec n) (hX : Measurable X) (hunit : ∀ ω, Unit n (X ω))
    (hInv : Invariant n μ X) :
    HasLaw (fun ω => toNormSphere n (X ω) (hunit ω)) (unitArea n) μ := by
  have he : HasLaw (metricToNormSphere n) (unitArea n) (@uniformUnitSphereMeasure n) :=
    ⟨(metricToNormSphere n).measurable.aemeasurable, rfl⟩
  exact he.comp (metric_lift_hasLaw_of_invariant n hn μ X hX hunit hInv)

/-- The uniform law on the unit sphere, pushed forward to coordinate vectors. -/
def coordinateUniformLaw (n : ℕ) : Measure (Vec n) :=
  Measure.map (fun x : MSphere n => coordinates n x.val) (@uniformUnitSphereMeasure n)

theorem coordinate_uniform_invariant (n : ℕ) (Q : Mat n) (hQ : Orthogonal n Q) :
    Measure.map (Action n Q) (coordinateUniformLaw n) = coordinateUniformLaw n := by
  let U : RealOrthogonalGroup n :=
    ⟨Q, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr ((orthogonal_iff n Q).mp hQ)⟩
  have hc := (measurableEmbedding_coordinates_metric n).measurable
  have hact : Measurable (fun x : MSphere n => U • x) := by fun_prop
  rw [coordinateUniformLaw, Measure.map_map (measurable_action n Q) hc]
  have hcomp : Action n Q ∘ (fun x : MSphere n => coordinates n x.val) =
      (fun x : MSphere n => coordinates n x.val) ∘ (fun x : MSphere n => U • x) := by
    funext x
    exact (coordinates_smul n U x).symm
  rw [hcomp, ← Measure.map_map hc hact, uniform_sphere_invariant n U]

theorem coordinate_map_unitArea (n : ℕ) :
    Measure.map (fun x : NSphere n => coordinates n x.val) (unitArea n) =
      coordinateUniformLaw n := by
  rw [unitArea, Measure.map_map (measurable_coordinates_norm n) (metricToNormSphere n).measurable,
    coordinateUniformLaw]
  have hval (x : MSphere n) : ((metricToNormSphere n) x).val = x.val := WithLp.toLp_ofLp 2 x.val
  simp only [Function.comp_def, hval]

@[nolint unusedArguments]
theorem invariant_coordinates_of_hasLaw {Ω : Type u} [MeasurableSpace Ω]
    (n : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → NSphere n) (hX : Measurable X) (hLaw : HasLaw X (unitArea n) μ) :
    Invariant n μ (fun ω => coordinates n (X ω).val) := by
  let F : Ω → Vec n := fun ω => coordinates n (X ω).val
  have hF : Measurable F := (measurable_coordinates_norm n).comp hX
  have hc : HasLaw (fun x : NSphere n => coordinates n x.val) (coordinateUniformLaw n)
      (unitArea n) :=
    ⟨(measurable_coordinates_norm n).aemeasurable, coordinate_map_unitArea n⟩
  have hRaw : HasLaw F (coordinateUniformLaw n) μ := hc.comp hLaw
  intro Q hQ B hB
  have hinv : Measure.map (Action n Q) (Measure.map F μ) = Measure.map F μ := by
    rw [hRaw.map_eq]
    exact coordinate_uniform_invariant n Q hQ
  calc
    μ {ω | F ω ∈ B} = (Measure.map F μ) B := (Measure.map_apply hF hB).symm
    _ = (Measure.map (Action n Q) (Measure.map F μ)) B :=
      (congrArg (fun ν : Measure (Vec n) => ν B) hinv).symm
    _ = μ {ω | Action n Q (F ω) ∈ B} := by
      rw [Measure.map_apply (measurable_action n Q) hB,
        Measure.map_apply hF (hB.preimage (measurable_action n Q))]
      rfl

/-- Full coordinate-event invariance is equivalent to the entire prescribed
canonical probability law, in every positive dimension including one. -/
theorem invariant_iff_hasLaw {Ω : Type u} [MeasurableSpace Ω]
    (n : ℕ) (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Vec n) (hX : Measurable X) (hunit : ∀ ω, Unit n (X ω)) :
    Invariant n μ X ↔ HasLaw X (coordinateUniformLaw n) μ := by
  constructor
  · intro hInv
    have hF := metric_lift_hasLaw_of_invariant n hn μ X hX hunit hInv
    have hc : HasLaw (fun x : MSphere n => coordinates n x.val)
        (coordinateUniformLaw n) (@uniformUnitSphereMeasure n) :=
      ⟨(measurableEmbedding_coordinates_metric n).measurable.aemeasurable, rfl⟩
    exact hc.comp hF
  · intro hLaw Q hQ B hB
    have hinv : Measure.map (Action n Q) (Measure.map X μ) = Measure.map X μ := by
      rw [hLaw.map_eq]
      exact coordinate_uniform_invariant n Q hQ
    calc
      μ {ω | X ω ∈ B} = (Measure.map X μ) B := (Measure.map_apply hX hB).symm
      _ = (Measure.map (Action n Q) (Measure.map X μ)) B :=
        (congrArg (fun ν : Measure (Vec n) => ν B) hinv).symm
      _ = μ {ω | Action n Q (X ω) ∈ B} := by
        rw [Measure.map_apply (measurable_action n Q) hB,
          Measure.map_apply hX (hB.preimage (measurable_action n Q))]
        rfl

end NumStability.HDP.Metric.Sphere.Coordinates
