import ComputationalMathematics.Analysis.InnerProductSpace.RealProjectionMatrices
import ComputationalMathematics.HDP.Matrix.Projection.HaarLaw
import ComputationalMathematics.HDP.Vector.OrthogonalSphere
import ComputationalMathematics.HDP.Metric.Sphere.CoordinateProjection
import Mathlib.Tactic

/-!
# Norms under Haar orthogonal projections

Actual Haar projected-vector norms: square integrability, exact moments/RMS, unit and arbitrary-vector tails.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Vector.Spherical NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Concentration

namespace NumStability.HDP.Matrix.Projection

/-- On unit vectors, the conjugated projection norm is the coordinate norm of the rotated sphere point. -/
lemma haarProjectionMatrix_action_norm_unit (d : ℕ) (I : Finset (Fin (d+1)))
    (U : RealOrthogonalGroup (d+1)) (x : OrthogonalSphere (d+1)) :
    ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖=‖coordinateMask I (U • x).val‖ :=
  conjugatedCoordinateProjectionMatrix_action_norm I U x.val

/-- The exact source second moment for every fixed unit vector under the
canonical genuine Haar-rotated rank-|I| orthogonal projection. -/
lemma haarProjectionMatrix_unit_secondMoment (d : ℕ) (I : Finset (Fin (d+1)))
    (x : OrthogonalSphere (d+1)) :
    (∫ U, ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖^2
      ∂(normalizedOrthogonalHaar (d+1)))=(I.card:ℝ)/(d+1) := by
  simp_rw [haarProjectionMatrix_action_norm_unit,coordinateMask_norm_sq]
  exact haar_unitOrbit_partial_coordinate_energy d x I

/-- Radial scaling multiplies the rotated coordinate projection norm by sqrt(n). -/
lemma scaledOrbit_projection_norm (d : ℕ) (I : Finset (Fin (d+1)))
    (x : OrthogonalSphere (d+1)) (U : RealOrthogonalGroup (d+1)) :
    ‖coordinateMask I (scaledUnitVector (d+1) (by omega) (U • x)).val‖=
      Real.sqrt (d+1:ℝ)*‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖ := by
  change ‖coordinateMask I (Real.sqrt ((d+1:ℕ):ℝ) • (U • x).val)‖=_
  simp only [Nat.cast_add,Nat.cast_one]
  rw [coordinateMask_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (show 0<Real.sqrt (d+1:ℝ) by positivity),haarProjectionMatrix_action_norm_unit]

/-- The actual canonical Haar rank-|I| orthogonal projection has the source's
one-vector relative norm tail for every deterministic unit vector. -/
theorem exists_haarProjection_unit_tail :
    ∃ c : ℝ, 0<c ∧ ∀ (d : ℕ) (I : Finset (Fin (d+1)))
      (x : OrthogonalSphere (d+1)) (ε : ℝ), 0<ε →
      (normalizedOrthogonalHaar (d+1)).real
        {U | ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖ <
            (1-ε)*Real.sqrt ((I.card:ℝ)/(d+1)) ∨
          (1+ε)*Real.sqrt ((I.card:ℝ)/(d+1)) <
            ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖} ≤
        2*Real.exp (-(c*ε^2*(I.card:ℝ))) := by
  obtain ⟨c,hc,htail⟩ := exists_coordinate_sphere_RMS_tail
  refine ⟨c,hc,?_⟩
  intro d I x ε hε
  let n := d+1
  have hn : 0<n := by dsimp [n]; omega
  let F : RealOrthogonalGroup n → RadiusSphere (Euclidean n) (Real.sqrt n) :=
    fun U=>scaledUnitVector n hn (U • x)
  have hF : Measurable F := by dsimp [F]; unfold scaledUnitVector; fun_prop
  have hLaw : HasLaw F (sqrtDimensionArea n hn) (normalizedOrthogonalHaar n) := by
    simpa only [Function.comp_def,F] using
      (scaledUnitVector_hasLaw n hn).fun_comp (haar_unitOrbit_hasLaw d x)
  let t := ε*Real.sqrt (I.card:ℝ)
  have ht : 0≤t := by dsimp [t]; positivity
  have htail' := htail n hn I t ht
  have hEvent : MeasurableSet
      {y : RadiusSphere (Euclidean n) (Real.sqrt n) |
        |‖coordinateMask I y.val‖-Real.sqrt (I.card:ℝ)|≥t} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((coordinateNorm_lipschitz I (Real.sqrt n)).continuous.measurable.sub_const _))
  rw [←hLaw.map_eq,map_measureReal_apply hF hEvent] at htail'
  change (normalizedOrthogonalHaar n).real
    {U | |‖coordinateMask I (F U).val‖-Real.sqrt (I.card:ℝ)|≥t}≤_ at htail'
  have hnorm (U : RealOrthogonalGroup n) :
      ‖coordinateMask I (F U).val‖=
        Real.sqrt (d+1:ℝ)*‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖ :=
    scaledOrbit_projection_norm d I x U
  simp_rw [hnorm] at htail'
  have hroot : Real.sqrt ((I.card:ℝ)/(d+1))=
      Real.sqrt (I.card:ℝ)/Real.sqrt (d+1:ℝ) := Real.sqrt_div (by positivity) _
  have hsqrt : 0<Real.sqrt (d+1:ℝ) := by positivity
  have hsub : {U | ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖ <
          (1-ε)*Real.sqrt ((I.card:ℝ)/(d+1)) ∨
        (1+ε)*Real.sqrt ((I.card:ℝ)/(d+1)) <
          ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖} ⊆
      {U | |Real.sqrt (d+1:ℝ)*‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖-
        Real.sqrt (I.card:ℝ)|≥t} := by
    intro U hU
    change _∨_ at hU
    rw [hroot] at hU
    change t≤|Real.sqrt (d+1:ℝ)*‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖-
      Real.sqrt (I.card:ℝ)|
    have hcancel (a : ℝ) :
        Real.sqrt (d+1:ℝ)*(a*(Real.sqrt (I.card:ℝ)/Real.sqrt (d+1:ℝ)))=
          a*Real.sqrt (I.card:ℝ) := by field_simp
    rcases hU with hlo|hhi
    · have hmul := mul_lt_mul_of_pos_left hlo hsqrt
      rw [hcancel] at hmul
      dsimp [t]
      nlinarith [neg_le_abs (Real.sqrt (d+1:ℝ)*
        ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖-Real.sqrt (I.card:ℝ))]
    · have hmul := mul_lt_mul_of_pos_left hhi hsqrt
      rw [hcancel] at hmul
      dsimp [t]
      nlinarith [le_abs_self (Real.sqrt (d+1:ℝ)*
        ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖-Real.sqrt (I.card:ℝ))]
  have hexponent : c*t^2=c*ε^2*(I.card:ℝ) := by
    dsimp [t]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  exact (measureReal_mono hsub).trans (by simpa only [hexponent] using htail')

/-- The same genuine Haar projection guarantee for every deterministic vector,
including zero, with no unit-vector or nonzero restriction retained. -/
theorem exists_haarProjection_fixedVector_tail :
    ∃ c : ℝ, 0<c ∧ ∀ (d : ℕ) (I : Finset (Fin (d+1)))
      (z : Euclidean (d+1)) (ε : ℝ), 0<ε →
      (normalizedOrthogonalHaar (d+1)).real
        {U | ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖ <
            (1-ε)*Real.sqrt ((I.card:ℝ)/(d+1))*‖z‖ ∨
          (1+ε)*Real.sqrt ((I.card:ℝ)/(d+1))*‖z‖ <
            ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖} ≤
        2*Real.exp (-(c*ε^2*(I.card:ℝ))) := by
  obtain ⟨c,hc,htail⟩ := exists_haarProjection_unit_tail
  refine ⟨c,hc,?_⟩
  intro d I z ε hε
  by_cases hz : z=0
  · subst z
    simp only [map_zero,norm_zero,mul_zero,lt_self_iff_false,or_self,Set.ofPred_false,measureReal_empty]
    positivity
  have hzpos : 0<‖z‖ := norm_pos_iff.mpr hz
  let x : OrthogonalSphere (d+1) := ⟨‖z‖⁻¹ • z,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hzpos),inv_mul_cancel₀ hzpos.ne']⟩
  have hscaled : ‖z‖ • x.val=z := by
    change ‖z‖ • (‖z‖⁻¹ • z)=z
    rw [smul_smul,mul_inv_cancel₀ hzpos.ne',one_smul]
  have hnorm (U : RealOrthogonalGroup (d+1)) :
      ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖=
        ‖z‖*‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖ := by
    calc
      _ = ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) (‖z‖ • x.val)‖ := by rw [hscaled]
      _ = _ := by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hzpos]
  have hsub : {U | ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖ <
          (1-ε)*Real.sqrt ((I.card:ℝ)/(d+1))*‖z‖ ∨
        (1+ε)*Real.sqrt ((I.card:ℝ)/(d+1))*‖z‖ <
          ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖} ⊆
      {U | ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖ <
          (1-ε)*Real.sqrt ((I.card:ℝ)/(d+1)) ∨
        (1+ε)*Real.sqrt ((I.card:ℝ)/(d+1)) <
          ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖} := by
    intro U hU
    change _∨_ at hU ⊢
    rw [hnorm] at hU
    rcases hU with hlo|hhi
    · left
      by_contra hnot
      have hnonneg := mul_nonneg hzpos.le (sub_nonneg.mpr (le_of_not_gt hnot))
      nlinarith
    · right
      by_contra hnot
      have hnonneg := mul_nonneg hzpos.le (sub_nonneg.mpr (le_of_not_gt hnot))
      nlinarith
  exact (measureReal_mono hsub).trans (htail d I x ε hε)

/-- The squared projected norm is integrable under orthogonal Haar probability. -/
lemma haarProjectionMatrix_square_integrable {n : ℕ} (I : Finset (Fin n)) (z : Euclidean n) :
    Integrable (fun U=>‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖^2)
      (normalizedOrthogonalHaar n) := by
  apply Integrable.of_bound (C:=‖z‖^2)
    ((continuous_haarProjection_norm I z).measurable.pow_const 2).aestronglyMeasurable
  filter_upwards [] with U
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [conjugatedCoordinateProjectionMatrix_norm_le I U z,
    norm_nonneg (Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z),norm_nonneg z]

/-- Exact source second moment for every deterministic vector under the
canonical Haar law, including zero and empty/full coordinate blocks. -/
lemma haarProjectionMatrix_fixedVector_secondMoment (d : ℕ) (I : Finset (Fin (d+1)))
    (z : Euclidean (d+1)) :
    (∫ U,‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖^2
      ∂normalizedOrthogonalHaar (d+1))=((I.card:ℝ)/(d+1))*‖z‖^2 := by
  by_cases hz : z=0
  · subst z
    simp
  have hzpos : 0<‖z‖ := norm_pos_iff.mpr hz
  let x : OrthogonalSphere (d+1) := ⟨‖z‖⁻¹ • z,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hzpos),inv_mul_cancel₀ hzpos.ne']⟩
  have hscaled : ‖z‖ • x.val=z := by
    change ‖z‖ • (‖z‖⁻¹ • z)=z
    rw [smul_smul,mul_inv_cancel₀ hzpos.ne',one_smul]
  have hnorm (U : RealOrthogonalGroup (d+1)) :
      ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖=
        ‖z‖*‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖ := by
    calc
      _ = ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) (‖z‖ • x.val)‖ := by rw [hscaled]
      _ = _ := by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hzpos]
  calc
    _ = ‖z‖^2*(∫ U,‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) x.val‖^2
        ∂normalizedOrthogonalHaar (d+1)) := by
      simp_rw [hnorm,mul_pow]
      rw [integral_const_mul]
    _ = _ := by rw [haarProjectionMatrix_unit_secondMoment]; ring

/-- Literal root-second-moment form of the source random-projection identity. -/
lemma haarProjectionMatrix_fixedVector_RMS (d : ℕ) (I : Finset (Fin (d+1)))
    (z : Euclidean (d+1)) :
    Real.sqrt (∫ U,‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖^2
      ∂normalizedOrthogonalHaar (d+1))=Real.sqrt ((I.card:ℝ)/(d+1))*‖z‖ := by
  rw [haarProjectionMatrix_fixedVector_secondMoment,
    Real.sqrt_mul (show 0≤(I.card:ℝ)/(d+1) by positivity),
    Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg z)]

end NumStability.HDP.Matrix.Projection

end
