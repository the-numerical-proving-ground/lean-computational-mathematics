import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.CanonicalLaw

/-!
# Orthogonal action on the matrix Grassmannian

Conjugation by an orthogonal matrix maps rank-`k` orthogonal projectors to rank-`k` orthogonal
projectors. This gives a continuous, measurable and transitive group action on the Grassmannian,
an operator-norm metric whose Borel structure is the given one, and the identification of the
canonical law with the orbit law of the normalized orthogonal Haar measure.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators
namespace NumStability.HDP.Geometry.Grassmannian.Coordinates.Canonical
open NumStability.RealProjection

lemma conjugate_projector (n k : ℕ) (U : NumStability.RealOrthogonalGroup n)
    (A : Grassmannian n k) : Projector n k (Conjugate n U A.val) := by
  apply (projector_iff n k _).mpr
  obtain ⟨hS, hI, hT⟩ := (projector_iff n k _).mp A.property
  have hU : (U : Matrix (Fin n) (Fin n) ℝ).transpose * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.property
  let Q : Matrix (Fin n) (Fin n) ℝ := U
  let P : Matrix (Fin n) (Fin n) ℝ := A.val
  change (Q * P * Q.transpose).transpose = Q * P * Q.transpose ∧
    (Q * P * Q.transpose) * (Q * P * Q.transpose) = Q * P * Q.transpose ∧
    Matrix.trace (Q * P * Q.transpose) = (k : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, show P.transpose = P from hS,
      Matrix.mul_assoc]
  · calc
      _ = Q * P * (Q.transpose * Q) * P * Q.transpose := by noncomm_ring
      _ = Q * (P * P) * Q.transpose := by rw [show Q.transpose * Q = 1 from hU]; noncomm_ring
      _ = _ := by rw [show P * P = P from hI]
  · rw [Matrix.trace_mul_cycle, show Q.transpose * Q = 1 from hU, Matrix.one_mul]
    exact hT

/-- The action of an orthogonal matrix `U` on the Grassmannian by conjugation `A ↦ U A Uᵀ`. -/
def action (n k : ℕ) (U : NumStability.RealOrthogonalGroup n)
    (A : Grassmannian n k) : Grassmannian n k :=
  ⟨Conjugate n U A.val, conjugate_projector n k U A⟩

@[simp] lemma action_val (n k : ℕ) (U : NumStability.RealOrthogonalGroup n)
    (A : Grassmannian n k) : (action n k U A).val = Conjugate n U A.val := rfl

@[simp] theorem action_one (n k : ℕ) (A : Grassmannian n k) : action n k 1 A = A := by
  apply Subtype.ext
  let P : Matrix (Fin n) (Fin n) ℝ := A.val
  change (1 : Matrix (Fin n) (Fin n) ℝ) * P * (1 : Matrix (Fin n) (Fin n) ℝ).transpose = P
  simp

theorem action_mul (n k : ℕ) (U V : NumStability.RealOrthogonalGroup n)
    (A : Grassmannian n k) : action n k (U * V) A = action n k U (action n k V A) := by
  apply Subtype.ext
  let Q : Matrix (Fin n) (Fin n) ℝ := U
  let R : Matrix (Fin n) (Fin n) ℝ := V
  let P : Matrix (Fin n) (Fin n) ℝ := A.val
  change (Q * R) * P * (Q * R).transpose = Q * (R * P * R.transpose) * Q.transpose
  rw [Matrix.transpose_mul]
  noncomm_ring

lemma continuous_action (n k : ℕ) : Continuous
    (fun z : NumStability.RealOrthogonalGroup n × Grassmannian n k => action n k z.1 z.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : NumStability.RealOrthogonalGroup n × Grassmannian n k =>
    fun i j => ∑ r, (∑ s, z.1.val i s * z.2.val s r) * z.1.val j r)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hQ (a b : Fin n) : Continuous (fun z : NumStability.RealOrthogonalGroup n × Grassmannian n k => z.1.val a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst))
  have hP (a b : Fin n) : Continuous (fun z : NumStability.RealOrthogonalGroup n × Grassmannian n k => z.2.val a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd))
  exact continuous_finsetSum Finset.univ fun r _ =>
    (continuous_finsetSum Finset.univ fun s _ => (hQ i s).mul (hP s r)).mul (hQ j r)

lemma measurable_action (n k : ℕ) : Measurable
    (fun z : NumStability.RealOrthogonalGroup n × Grassmannian n k => action n k z.1 z.2) := by
  apply measurable_comap_iff.mpr
  rw [← BorelSpace.measurable_eq]
  have hA := (measurable_val n k).comp
    (measurable_snd : Measurable (Prod.snd : NumStability.RealOrthogonalGroup n × Grassmannian n k → _))
  change Measurable (fun z : NumStability.RealOrthogonalGroup n × Grassmannian n k =>
    fun i j => ∑ r, (∑ s, z.1.val i s * z.2.val s r) * z.1.val j r)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hQ (a b : Fin n) : Measurable (fun z : NumStability.RealOrthogonalGroup n × Grassmannian n k => z.1.val a b) := by
    have h := (continuous_subtype_val : Continuous (Subtype.val : NumStability.RealOrthogonalGroup n → Matrix (Fin n) (Fin n) ℝ)).measurable.comp
      (measurable_fst : Measurable (Prod.fst : NumStability.RealOrthogonalGroup n × Grassmannian n k → _))
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h)
  exact Finset.measurable_sum Finset.univ fun r _ =>
    (Finset.measurable_sum Finset.univ fun s _ => (hQ i s).mul ((measurable_pi_apply r).comp ((measurable_pi_apply s).comp hA))).mul (hQ j r)

/-- Full O(n) acts transitively on the actual raw algebraic carrier, in all
finite dimensions and ranks for which points exist. -/
theorem action_transitive (n k : ℕ) (A B : Grassmannian n k) :
    ∃ U : NumStability.RealOrthogonalGroup n, action n k U A = B := by
  obtain ⟨U, hU⟩ := RealSubspace.SpecialOrthogonalOrbit.orthogonal_transitive n
    (toOld n k A).val (toOld n k B).val ((toOld n k A).property.trans (toOld n k B).property.symm)
  refine ⟨U, Subtype.ext ?_⟩
  have h := congrArg (subspaceProjectionMatrix n) hU
  rw [NumStability.HDP.ProjectorMatrixEquivalence.projection_rotate_eq_conjugate] at h
  have ha : subspaceProjectionMatrix n (toOld n k A).val = A.val :=
    NumStability.HDP.ProjectorMatrixEquivalence.projection_toOld n k _
  have hb : subspaceProjectionMatrix n (toOld n k B).val = B.val :=
    NumStability.HDP.ProjectorMatrixEquivalence.projection_toOld n k _
  rw [ha, hb] at h
  exact h

/-- The literal coordinate operator distance supplies an actual metric. -/
@[instance_reducible]
def operatorMetric (n k : ℕ) : MetricSpace (Grassmannian n k) :=
  MetricSpace.induced (toOld n k) (equivalence n k).injective
    (RealSubspace.ProjectionMetric.grassmannMetric n k)

theorem operatorMetric_dist (n k : ℕ) (A B : Grassmannian n k) :
    @dist _ (operatorMetric n k).toDist A B = Distance n A.val B.val :=
  (distance_eq_old n k A B).symm

/-- The actual operator-metric Borel structure is exactly the coordinate-event
sigma-algebra used in the raw theorem. -/
theorem operatorMetric_borel (n k : ℕ) :
    @borel (Grassmannian n k) (operatorMetric n k).toUniformSpace.toTopologicalSpace =
      rawMeasurableSpace n k := by
  change @borel (Grassmannian n k) (TopologicalSpace.induced (toOld n k)
    (RealSubspace.ProjectionMetric.grassmannMetric n k).toUniformSpace.toTopologicalSpace) = _
  rw [borel_comap, RealSubspace.ProjectionMetric.grassmannMetric_borel]
  rw [show toOld n k = NumStability.HDP.ProjectorMatrixEquivalence.toOld n k ∘ toProjector n k from rfl,
    ← MeasurableSpace.comap_comp, NumStability.HDP.ProjectorMatrixEquivalence.oldBorel_comap_toOld]
  rw [NumStability.HDP.ProjectorMatrixGrassmannian.grassmannBorel,
    NumStability.HDP.ProjectorMatrixGrassmannian.matrixBorel, MeasurableSpace.comap_comp]
  rfl

/-- The raw sampled value is the literal coordinate conjugation orbit. -/
theorem raw_sample_value (n k : ℕ) (hk : k ≤ n) (U : NumStability.RealOrthogonalGroup n) :
    (sample n k hk U).val = Conjugate n U
      (NumStability.EuclideanProjection.coordinateProjectionMatrix
        (NumStability.EuclideanProjection.firstCoordinates n k hk)) :=
  sample_val n k hk U

/-- Matrix observation of the full law is the actual forward Haar orbit. -/
theorem raw_law_matrix_orbit (n k : ℕ) (hk : k ≤ n) :
    (law n k hk).map Subtype.val = (NumStability.normalizedOrthogonalHaar n).map
      (fun U : NumStability.RealOrthogonalGroup n => Conjugate n U
        (NumStability.EuclideanProjection.coordinateProjectionMatrix
          (NumStability.EuclideanProjection.firstCoordinates n k hk))) :=
  law_map_val_eq_forward_orbit n k hk

theorem raw_law_probability (n k : ℕ) (hk : k ≤ n) :
    IsProbabilityMeasure (law n k hk) := inferInstance

theorem raw_conjugate_projector (n k : ℕ) (U : NumStability.RealOrthogonalGroup n)
    (A : Grassmannian n k) : Projector n k (Conjugate n U A.val) :=
  conjugate_projector n k U A

theorem raw_conjugate_one (n k : ℕ) (A : Grassmannian n k) :
    Conjugate n (1 : NumStability.RealOrthogonalGroup n) A.val = A.val :=
  congrArg Subtype.val (action_one n k A)

theorem raw_conjugate_mul (n k : ℕ) (U V : NumStability.RealOrthogonalGroup n)
    (A : Grassmannian n k) : Conjugate n (U * V) A.val =
      Conjugate n U (Conjugate n V A.val) :=
  congrArg Subtype.val (action_mul n k U V A)

theorem raw_conjugate_continuous (n k : ℕ) : Continuous
    (fun z : NumStability.RealOrthogonalGroup n × Grassmannian n k =>
      Conjugate n z.1 z.2.val) :=
  continuous_subtype_val.comp (continuous_action n k)

theorem raw_conjugate_measurable (n k : ℕ) : Measurable
    (fun z : NumStability.RealOrthogonalGroup n × Grassmannian n k =>
      Conjugate n z.1 z.2.val) :=
  (measurable_val n k).comp (measurable_action n k)

theorem raw_conjugate_transitive (n k : ℕ) (A B : Grassmannian n k) :
    ∃ U : NumStability.RealOrthogonalGroup n, Conjugate n U A.val = B.val := by
  obtain ⟨U, hU⟩ := action_transitive n k A B
  exact ⟨U, congrArg Subtype.val hU⟩

/-- The coordinate distance and measurable space come from one genuine metric. -/
theorem exists_operator_metric_borel (n k : ℕ) :
    ∃ d : MetricSpace (Grassmannian n k),
      (∀ A B, @dist _ d.toDist A B = Distance n A.val B.val) ∧
      @borel (Grassmannian n k) d.toUniformSpace.toTopologicalSpace = rawMeasurableSpace n k :=
  ⟨operatorMetric n k, operatorMetric_dist n k, operatorMetric_borel n k⟩

end NumStability.HDP.Geometry.Grassmannian.Coordinates.Canonical
