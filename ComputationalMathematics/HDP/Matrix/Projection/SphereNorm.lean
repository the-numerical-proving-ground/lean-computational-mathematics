import ComputationalMathematics.Analysis.InnerProductSpace.RealProjectionMatrices
import ComputationalMathematics.HDP.Matrix.Projection.HaarNorm
import Mathlib.Tactic

/-!
# Uniform-sphere norms of deterministic orthogonal projections

Every deterministic symmetric idempotent projection: rank-dependent sphere tail and exact moment/integrability.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Vector.Spherical NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Concentration

namespace NumStability.HDP.Matrix.Projection

/-- Every deterministic orthogonal projection has the same rank-dependent
uniform-sphere relative tail. The projection itself is arbitrary. -/
theorem exists_deterministic_projection_sphere_tail :
    ∃ c : ℝ, 0<c ∧ ∀ (d : ℕ)
      (P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ), P.transpose=P → P*P=P →
      ∀ ε : ℝ, 0<ε →
      (@uniformUnitSphereMeasure (d+1)).real
        {y | ‖Matrix.toEuclideanLin P y.val‖<(1-ε)*Real.sqrt ((P.rank:ℝ)/(d+1)) ∨
          (1+ε)*Real.sqrt ((P.rank:ℝ)/(d+1))<‖Matrix.toEuclideanLin P y.val‖}≤
        2*Real.exp (-(c*ε^2*(P.rank:ℝ))) := by
  obtain ⟨c,hc,htail⟩ := exists_haarProjection_unit_tail
  refine ⟨c,hc,?_⟩
  intro d P hSym hIdem ε hε
  obtain ⟨I,V,hRep,hCard⟩ := exists_coordinate_projection_representation P hSym hIdem
  rw [←hCard]
  let z:=orthogonalSphereBase d
  let EP : Set (OrthogonalSphere (d+1)) :=
    {y | ‖Matrix.toEuclideanLin P y.val‖<(1-ε)*Real.sqrt ((I.card:ℝ)/(d+1)) ∨
      (1+ε)*Real.sqrt ((I.card:ℝ)/(d+1))<‖Matrix.toEuclideanLin P y.val‖}
  let EI : Set (RealOrthogonalGroup (d+1)) :=
    {U | ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z.val‖<(1-ε)*Real.sqrt ((I.card:ℝ)/(d+1)) ∨
      (1+ε)*Real.sqrt ((I.card:ℝ)/(d+1))<‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z.val‖}
  have hPNorm : Continuous (fun y : OrthogonalSphere (d+1)=>‖Matrix.toEuclideanLin P y.val‖) :=
    ((Matrix.toEuclideanLin P).continuous_of_finiteDimensional.comp continuous_subtype_val).norm
  have hEP : MeasurableSet EP :=
    (measurableSet_lt hPNorm.measurable measurable_const).union
      (measurableSet_lt measurable_const hPNorm.measurable)
  have hEI : MeasurableSet EI :=
    (measurableSet_lt (continuous_haarProjection_norm I z.val).measurable measurable_const).union
      (measurableSet_lt measurable_const (continuous_haarProjection_norm I z.val).measurable)
  have hNorm (U : RealOrthogonalGroup (d+1)) :
      ‖Matrix.toEuclideanLin P (U • z).val‖=
        ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I (V*U)) z.val‖ := by
    rw [hRep,haarProjectionMatrix_action_norm_unit,haarProjectionMatrix_action_norm_unit]
    rw [mul_smul]
  have hOrbit : Measurable (fun U : RealOrthogonalGroup (d+1)=>U • z) := by fun_prop
  have hTransport : (@uniformUnitSphereMeasure (d+1)).real EP=
      (normalizedOrthogonalHaar (d+1)).real {U | (V*U)∈EI} := by
    rw [←(haar_unitOrbit_hasLaw d z).map_eq,map_measureReal_apply hOrbit hEP]
    congr 1
    ext U
    change (‖Matrix.toEuclideanLin P (U • z).val‖<_ ∨ _<‖Matrix.toEuclideanLin P (U • z).val‖)↔_
    rw [hNorm]
    rfl
  have hL : Measurable (fun U : RealOrthogonalGroup (d+1)=>V*U) := by fun_prop
  have hLeft : (normalizedOrthogonalHaar (d+1)).real {U | (V*U)∈EI}=
      (normalizedOrthogonalHaar (d+1)).real EI := by
    have hMap : (Measure.map (fun U : RealOrthogonalGroup (d+1)=>V*U)
        (normalizedOrthogonalHaar (d+1))).real EI=
        (normalizedOrthogonalHaar (d+1)).real EI := by
      rw [MeasureTheory.map_mul_left_eq_self]
    rw [map_measureReal_apply hL hEI] at hMap
    exact hMap
  change (@uniformUnitSphereMeasure (d+1)).real EP≤_
  rw [hTransport,hLeft]
  exact htail d I z ε hε

/-- Deterministic sphere second moment for every actual orthogonal projection;
its center is rank divided by ambient dimension, including rank zero. -/
lemma deterministic_projection_sphere_secondMoment (d : ℕ)
    (P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (hSym : P.transpose=P) (hIdem : P*P=P) :
    (∫ y : OrthogonalSphere (d+1),‖Matrix.toEuclideanLin P y.val‖^2
      ∂(@uniformUnitSphereMeasure (d+1)))=(P.rank:ℝ)/(d+1) := by
  classical
  obtain ⟨I,V,hRep,hCard⟩ := exists_coordinate_projection_representation P hSym hIdem
  let z:=orthogonalSphereBase d
  have hF : Measurable (fun y : OrthogonalSphere (d+1)=>‖Matrix.toEuclideanLin P y.val‖^2) :=
    (((Matrix.toEuclideanLin P).continuous_of_finiteDimensional.comp continuous_subtype_val).norm.pow 2).measurable
  have hOrbit := (haar_unitOrbit_hasLaw d z).integral_comp hF.aestronglyMeasurable
  have hNorm (U : RealOrthogonalGroup (d+1)) :
      ‖Matrix.toEuclideanLin P (U • z).val‖=
        ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I (V*U)) z.val‖ := by
    rw [hRep,haarProjectionMatrix_action_norm_unit,haarProjectionMatrix_action_norm_unit]
    rw [mul_smul]
  calc
    _ = ∫ U : RealOrthogonalGroup (d+1),‖Matrix.toEuclideanLin P (U • z).val‖^2
        ∂normalizedOrthogonalHaar (d+1) := by simpa only [Function.comp_def] using hOrbit.symm
    _ = ∫ U : RealOrthogonalGroup (d+1),
        ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I (V*U)) z.val‖^2
        ∂normalizedOrthogonalHaar (d+1) := by simp_rw [hNorm]
    _ = ∫ U : RealOrthogonalGroup (d+1),
        ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z.val‖^2
        ∂normalizedOrthogonalHaar (d+1) :=
      integral_mul_left_eq_self (fun U=>‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z.val‖^2) V
    _ = (I.card:ℝ)/(d+1) := haarProjectionMatrix_unit_secondMoment d I z
    _ = _ := by rw [hCard]

/-- The squared projected norm of a sphere point is integrable for every orthogonal projection. -/
lemma deterministic_projection_sphere_square_integrable (d : ℕ)
    (P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (hSym : P.transpose=P) (hIdem : P*P=P) :
    Integrable (fun y : OrthogonalSphere (d+1)=>‖Matrix.toEuclideanLin P y.val‖^2)
      (@uniformUnitSphereMeasure (d+1)) := by
  let : IsProbabilityMeasure (@uniformUnitSphereMeasure (d+1)) :=
    uniformUnitSphereMeasure_isProbabilityMeasure (by omega)
  obtain ⟨I,V,hRep,_⟩ := exists_coordinate_projection_representation P hSym hIdem
  apply Integrable.of_bound (C:=1)
    ((((Matrix.toEuclideanLin P).continuous_of_finiteDimensional.comp continuous_subtype_val).norm.pow 2).measurable.aestronglyMeasurable)
  filter_upwards [] with y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hy : ‖y.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using y.property
  have hCon := conjugatedCoordinateProjectionMatrix_norm_le I V y.val
  rw [←hRep,hy] at hCon
  change ‖Matrix.toEuclideanLin P y.val‖^2≤1
  nlinarith [norm_nonneg (Matrix.toEuclideanLin P y.val)]

end NumStability.HDP.Matrix.Projection

end
