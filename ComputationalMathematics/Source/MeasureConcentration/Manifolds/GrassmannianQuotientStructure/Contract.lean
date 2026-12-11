import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianQuotientStructure.Signature
import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianBlockStabilizerQuotient.Contract
import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.Objects
import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.Action

/-!
# The Grassmannian as a quotient of `SO(n)`, in matrix coordinates: proof

The quotient statement for subspaces, `GrassmannianBlockStabilizerQuotient.Statement`, is
transported to projection matrices through the measurable bijection `fromOld`/`toOld`
between subspaces and their orthogonal projections. A matrix of `SO(n)` fixes the reference
projection under conjugation exactly when it commutes with the diagonal projection matrix,
that is, when it has no entries between the two coordinate blocks.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract.GrassmannianQuotientStructure

open NumStability.HDP.Geometry.Grassmannian.Coordinates
open NumStability.HDP.Geometry.SpecialOrthogonal NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
open NumStability.EuclideanProjection NumStability.RealProjection

/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance soMeas (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n

/-- The Grassmannian of `m`-dimensional subspaces of `ℝⁿ`, modelled by subspaces. -/
private abbrev SubspaceGrassmannian (n m : ℕ) := NumStability.HDP.RealSubspace.Grassmannian n m

/-- The Borel σ-algebra of the projection metric on the subspace Grassmannian. -/
local instance subspaceGrassmannianMeasurable (n m : ℕ) : MeasurableSpace (SubspaceGrassmannian n m) :=
  NumStability.HDP.RealSubspace.grassmannBorel n m

/-- The projection metric on the subspace Grassmannian. -/
local instance subspaceGrassmannianMetric (n m : ℕ) : MetricSpace (SubspaceGrassmannian n m) :=
  NumStability.HDP.RealSubspace.ProjectionMetric.grassmannMetric n m

/-- The reference projector is the diagonal mask of the first `m` coordinates. -/
theorem referencePlane_eq_diagonal (n m : ℕ) :
    (referencePlane n m : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i : Fin n => if (i : ℕ) < m then (1 : ℝ) else 0) := by
  funext i j
  by_cases hij : i = j
  · subst hij
    simp [referencePlane]
  · simp [referencePlane, hij]

theorem referencePlane_eq (n m : ℕ) (hmn : m ≤ n) :
    (referencePlane n m : Matrix (Fin n) (Fin n) ℝ) =
      coordinateProjectionMatrix (firstCoordinates n m hmn) := by
  rw [referencePlane_eq_diagonal]
  unfold coordinateProjectionMatrix
  congr 1
  funext i
  have hmem : i ∈ firstCoordinates n m hmn ↔ (i : ℕ) < m := by
    constructor
    · intro h
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
      exact a.isLt
    · intro h
      exact Finset.mem_image.mpr ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
  by_cases h : (i : ℕ) < m
  · rw [ite_eq_left h, ite_eq_left (hmem.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hmem.mp h'))]

theorem conjugate_eq_mul (n : ℕ) (Q A : Matrix (Fin n) (Fin n) ℝ) :
    (Conjugate n Q A : Matrix (Fin n) (Fin n) ℝ) = Q * A * Q.transpose :=
  rfl

/-- The projection matrix of the rotated reference subspace `A E₀` is the conjugate
`A P₀ Aᵀ` of the reference projection `P₀`. -/
theorem fromOld_act_val (n m : ℕ) (hmn : m ≤ n) (A : SpecialOrthogonal n) :
    (fromOld n m (NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit.act n m A
      (NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit.reference n m hmn))).val =
        Conjugate n A.val (referencePlane n m) := by
  change subspaceProjectionMatrix n (NumStability.HDP.RealSubspace.rotateSubspace n (toO n A)
    (NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit.reference n m hmn).val) = _
  rw [NumStability.HDP.ProjectorMatrixEquivalence.projection_rotate_eq_conjugate,
    NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit.reference_projection,
    conjugate_eq_mul, referencePlane_eq n m hmn]
  rfl

theorem special_mul_transpose (n : ℕ) (A : SpecialOrthogonal n) :
    A.val * A.val.transpose = 1 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1
  have h' := (_root_.Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp h
  exact h'

theorem special_transpose_mul (n : ℕ) (A : SpecialOrthogonal n) :
    A.val.transpose * A.val = 1 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1
  have h' := (_root_.Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp h
  exact h'

/-- An orthogonal matrix fixes the reference projector under conjugation exactly
when it has no entries between the two coordinate blocks. -/
theorem conjugate_reference_iff (n m : ℕ) (A : SpecialOrthogonal n) :
    Conjugate n A.val (referencePlane n m) = referencePlane n m ↔
      ∀ i j : Fin n, ((i : ℕ) < m ↔ ¬ (j : ℕ) < m) → A.val i j = 0 := by
  set d : Fin n → ℝ := fun i => if (i : ℕ) < m then 1 else 0 with hd
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d with hD
  have hP : (referencePlane n m : Matrix (Fin n) (Fin n) ℝ) = D := referencePlane_eq_diagonal n m
  have h1 := special_mul_transpose n A
  have h2 := special_transpose_mul n A
  have hconj : (Conjugate n A.val (referencePlane n m) : Matrix (Fin n) (Fin n) ℝ) =
      A.val * D * A.val.transpose := by
    rw [conjugate_eq_mul, hP]
  have hcomm : A.val * D * A.val.transpose = D ↔ A.val * D = D * A.val := by
    constructor
    · intro h
      calc A.val * D = A.val * D * (A.val.transpose * A.val) := by rw [h2, Matrix.mul_one]
        _ = (A.val * D * A.val.transpose) * A.val := by simp only [Matrix.mul_assoc]
        _ = D * A.val := by rw [h]
    · intro h
      rw [h, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hentry : A.val * D = D * A.val ↔
      ∀ i j : Fin n, ((i : ℕ) < m ↔ ¬ (j : ℕ) < m) → A.val i j = 0 := by
    constructor
    · intro h i j hij
      have hij' := congrFun (congrFun h i) j
      rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij'
      by_cases hi : (i : ℕ) < m
      · have hj : ¬ (j : ℕ) < m := hij.mp hi
        simp [hd, hi, hj] at hij'
        exact hij'.symm
      · have hj : (j : ℕ) < m := by
          by_contra hj
          exact hi (hij.mpr hj)
        simpa [hd, hi, hj] using hij'
    · intro h
      ext i j
      rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
      · simp [hd, hi, hj]
      · rw [h i j (iff_of_true hi hj)]
        simp
      · rw [h i j (iff_of_false hi (not_not.mpr hj))]
        simp
      · simp [hd, hi, hj]
  have key : Conjugate n A.val (referencePlane n m) = referencePlane n m ↔
      A.val * D * A.val.transpose = D := by
    constructor
    · intro h
      rw [← hconj, ← hP]
      exact h
    · intro h
      have h' : (Conjugate n A.val (referencePlane n m) : Matrix (Fin n) (Fin n) ℝ) =
          referencePlane n m := by rw [hconj, hP, h]
      exact h'
  exact key.trans (hcomm.trans hentry)

private theorem fromOld_injective (n m : ℕ) : Function.Injective (fromOld n m) := by
  intro E F h
  have := congrArg (toOld n m) h
  simpa only [to_fromOld] using this

/-- The coordinate pushforward of the canonical subspace law is the unique
orthogonally invariant probability on projector matrices. -/
private theorem coordinate_law (n m : ℕ) (hmn : m ≤ n) :
    let μ := (NumStability.HDP.RealSubspace.CanonicalLaw.intrinsicLaw n m hmn).map (fromOld n m)
    IsProbabilityMeasure μ ∧ Invariant n m μ id ∧
      ∀ η : Measure (Grassmannian n m), IsProbabilityMeasure η → Invariant n m η id → η = μ := by
  intro μ
  have hprob : IsProbabilityMeasure μ :=
    inferInstance
  have hback : μ.map (toOld n m) =
      NumStability.HDP.RealSubspace.CanonicalLaw.intrinsicLaw n m hmn := by
    simp only [μ]
    rw [Measure.map_map (measurable_toOld n m) (measurable_fromOld n m)]
    have : toOld n m ∘ fromOld n m = id := funext (to_fromOld n m)
    rw [this, Measure.map_id]
  refine ⟨hprob, ?_, ?_⟩
  · rw [invariant_iff_hasLaw n m hmn μ id measurable_id]
    exact ⟨(measurable_toOld n m).aemeasurable, hback⟩
  · intro η hη hInv
    have hLaw := (invariant_iff_hasLaw n m hmn η id measurable_id).mp hInv
    have hmap : η.map (toOld n m) =
        NumStability.HDP.RealSubspace.CanonicalLaw.intrinsicLaw n m hmn := hLaw.map_eq
    simp only [μ]
    rw [← hmap, Measure.map_map (measurable_fromOld n m) (measurable_toOld n m)]
    have : fromOld n m ∘ toOld n m = id := funext (from_toOld n m)
    rw [this, Measure.map_id]

theorem geometry : Geometry := by
  intro n hn m hmn
  obtain ⟨hOld, -, -⟩ := GrassmannianBlockStabilizerQuotient.contract.{0}
  obtain ⟨H, -, e, hVal, hSurj, hFib, -, -, hMeas, hLaw, hLip, -, -, -, -, hEnd⟩ := hOld n hn m hmn
  have hAct : ∀ A : SpecialOrthogonal n, e (QuotientGroup.mk A) =
      NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit.act n m A
        (NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit.reference n m hmn) := by
    intro A
    apply Subtype.ext
    exact (hVal A).trans (GrassmannianBlockStabilizerQuotient.orbit_span n m hmn A).symm
  set orbit : SpecialOrthogonal n → Grassmannian n m :=
    fun A => fromOld n m (e (QuotientGroup.mk A)) with horbit
  have hOrbitVal : ∀ A, (orbit A).val = Conjugate n A.val (referencePlane n m) := by
    intro A
    simp only [horbit, hAct]
    exact fromOld_act_val n m hmn A
  have hOrbitEq : ∀ A B, orbit A = orbit B ↔ A⁻¹ * B ∈ H := by
    intro A B
    rw [← hFib A B]
    exact (fromOld_injective n m).eq_iff
  have hOne : (orbit 1).val = referencePlane n m := by
    rw [hOrbitVal]
    show (Conjugate n (1 : Matrix (Fin n) (Fin n) ℝ) (referencePlane n m) :
      Matrix (Fin n) (Fin n) ℝ) = referencePlane n m
    rw [conjugate_eq_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hStab : ∀ A : SpecialOrthogonal n,
      A ∈ H ↔ Conjugate n A.val (referencePlane n m) = referencePlane n m := by
    intro A
    have h := hOrbitEq 1 A
    rw [inv_one, one_mul] at h
    rw [← h, ← hOrbitVal, ← hOne]
    exact ⟨fun h' => congrArg Subtype.val h'.symm, fun h' => (Subtype.ext h').symm⟩
  obtain ⟨μlaw, hμprob, hμinv, hμuniq⟩ :
      ∃ μ : Measure (Grassmannian n m), IsProbabilityMeasure μ ∧ Invariant n m μ id ∧
        ∀ η : Measure (Grassmannian n m), IsProbabilityMeasure η → Invariant n m η id → η = μ :=
    ⟨_, coordinate_law n m hmn⟩
  have hOrbitMeas : Measurable orbit := (measurable_fromOld n m).comp hMeas
  have hPush : (probabilityHaar n).map orbit =
      (NumStability.HDP.RealSubspace.CanonicalLaw.intrinsicLaw n m hmn).map (fromOld n m) := by
    rw [← hLaw, Measure.map_map (measurable_fromOld n m) hMeas]
    rfl
  obtain ⟨hPprob, hPinv, hPuniq⟩ := coordinate_law n m hmn
  refine ⟨Canonical.exists_operator_metric_borel n m, H, hStab, ?_, orbit, hOrbitVal, ?_, hOrbitEq,
    ⟨e.toEquiv.trans (equivalence n m).symm, fun A => rfl⟩, hOrbitMeas, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    rw [hStab A]
    exact conjugate_reference_iff n m A
  · intro Y
    obtain ⟨A, hA⟩ := hSurj (toOld n m Y)
    exact ⟨A, by simp only [horbit, hA, from_toOld]⟩
  · rw [hPush]; exact hPprob
  · rw [hPush]; exact hPinv
  · intro η hη hInv
    rw [hPush]; exact hPuniq η hη hInv
  · intro A B
    rw [distance_eq_old, to_fromOld, to_fromOld,
      NumStability.HDP.RealSubspace.ProjectionMetric.grassmannMetric_dist]
    exact hLip A B
  · intro hEnd'
    obtain ⟨hTop, hSingle, -⟩ := hEnd hEnd'
    refine ⟨hTop, fun E F => ?_⟩
    rw [← from_toOld n m E, ← from_toOld n m F, hSingle (toOld n m E) (toOld n m F)]

theorem squareBound_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : α → β}
    (hf : MeasurableEmbedding f) (μ : Measure α) (Z : β → ℝ) (b : ℝ) :
    SquareBound (μ.map f) Z b ↔ SquareBound μ (fun x => Z (f x)) b := by
  unfold SquareBound
  rw [hf.integrable_map_iff, hf.integral_map]
  constructor
  · rintro ⟨h0, hpos⟩
    exact ⟨fun hb => hf.ae_map_iff.mp (h0 hb), hpos⟩
  · rintro ⟨h0, hpos⟩
    exact ⟨fun hb => hf.ae_map_iff.mpr (h0 hb), hpos⟩

attribute [local instance] GrassmannianBlockStabilizerQuotient.soMetric

private theorem soAdmissible_eq (n : ℕ) (g : SpecialOrthogonal n → ℝ) :
    NumStability.HDP.Metric.LipschitzConstants.nonnegativeAdmissible g = SOAdmissible n g := by
  ext L
  simp only [NumStability.HDP.Metric.LipschitzConstants.nonnegativeAdmissible, SOAdmissible,
    Set.mem_ofPred_eq, Real.dist_eq]
  rfl

private theorem soProfile_canonical {C : ℝ} (hSO : SOProfile.{u} C) :
    GrassmannianBlockStabilizerQuotient.SOProfile C := by
  intro n hn g hg
  have : IsProbabilityMeasure (probabilityHaar n) := probabilityHaar_isProbability n
  have hemb : MeasurableEmbedding (ULift.up.{u} : SpecialOrthogonal n → ULift.{u} (SpecialOrthogonal n)) :=
    MeasurableEquiv.ulift.symm.measurableEmbedding
  have hdown : Measurable (ULift.down.{u} : ULift.{u} (SpecialOrthogonal n) → SpecialOrthogonal n) :=
    MeasurableEquiv.ulift.measurable
  let P : Measure (ULift.{u} (SpecialOrthogonal n)) := (probabilityHaar n).map ULift.up
  have : IsProbabilityMeasure P := inferInstance
  have hmap : P.map ULift.down = probabilityHaar n := by
    simp only [P]
    rw [Measure.map_map hdown hemb.measurable]
    exact Measure.map_id
  have hg' : (SOAdmissible n g).Nonempty := by rwa [← soAdmissible_eq]
  obtain ⟨hInt, hSq⟩ := hSO n hn (ULift.{u} (SpecialOrthogonal n)) P ULift.down hdown hmap g hg'
  have hMean : ∫ z, g z.down ∂P = ∫ z, g z ∂(probabilityHaar n) := hemb.integral_map _
  rw [hMean, squareBound_map hemb] at hSq
  refine ⟨hemb.integrable_map_iff.mp hInt, ?_⟩
  rw [soAdmissible_eq]
  exact hSq

theorem transfer (C : ℝ) (hC : 0 < C) (hSO : SOProfile.{u} C) : GrassmannProfile.{u} (2 * C) := by
  obtain ⟨-, -, hOld⟩ := GrassmannianBlockStabilizerQuotient.contract.{u}
  have hG := hOld C hC (soProfile_canonical hSO)
  intro n hn m hmn Ω _ P _ X hX hInv f hf
  have hLaw := (invariant_iff_hasLaw n m hmn P X hX).mp hInv
  have hf' : (NumStability.HDP.Metric.LipschitzConstants.nonnegativeAdmissible
      (fun E => f (fromOld n m E))).Nonempty := by
    rw [← admissible_eq_old]; exact hf
  obtain ⟨hInt, hSq⟩ := hG n hn m hmn Ω P (fun ω => toOld n m (X ω))
    ((measurable_toOld n m).comp hX) hLaw.map_eq (fun E => f (fromOld n m E)) hf'
  simp only [from_toOld] at hInt hSq
  rw [← admissible_eq_old] at hSq
  exact ⟨hInt, hSq⟩

/-- The quotient description of `G(n,m)` in matrix coordinates and the transfer of
concentration from `SO(n)` to `G(n,m)`. -/
theorem contract : Statement.{u} := ⟨geometry, transfer⟩

end NumStability.HDP.Contract.GrassmannianQuotientStructure
