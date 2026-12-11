import ComputationalMathematics.Analysis.InnerProductSpace.RealProjectionMatrices
import ComputationalMathematics.HDP.Matrix.Projection.InvariantAveraging
import ComputationalMathematics.HDP.Matrix.Projection.SphereNorm
import Mathlib.Tactic

/-!
# Norm concentration and moments for invariant projection laws

Every invariant rank-m projection matrix law: all-vector tail and exact moments/RMS, including m0 helpers.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Vector.Spherical NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Concentration

namespace NumStability.HDP.Matrix.Projection

/-- Uniform one-vector concentration for every actual conjugation-invariant
matrix probability law supported on rank-m orthogonal projections. The law is
arbitrary; no desired concentration estimate is among the assumptions. -/
theorem exists_invariant_projection_unit_tail :
    ∃ c : ℝ, 0<c ∧ ∀ (d m : ℕ)
      (ν : Measure (Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) [IsProbabilityMeasure ν],
      (∀ U : RealOrthogonalGroup (d+1), Measure.map
        (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
          (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*(U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) ν=ν) →
      (∀ᵐ P ∂ν,P.transpose=P ∧ P*P=P ∧ P.rank=m) →
      ∀ (z : OrthogonalSphere (d+1)) (ε : ℝ), 0<ε →
        ν.real {P | ‖Matrix.toEuclideanLin P z.val‖<(1-ε)*Real.sqrt ((m:ℝ)/(d+1)) ∨
          (1+ε)*Real.sqrt ((m:ℝ)/(d+1))<‖Matrix.toEuclideanLin P z.val‖}≤
          2*Real.exp (-(c*ε^2*(m:ℝ))) := by
  obtain ⟨c,hc,hDet⟩ := exists_deterministic_projection_sphere_tail
  refine ⟨c,hc,?_⟩
  intro d m ν _ hInv hSupport z ε hε
  let : IsProbabilityMeasure (@uniformUnitSphereMeasure (d+1)) :=
    uniformUnitSphereMeasure_isProbabilityMeasure (by omega)
  let p:=2*Real.exp (-(c*ε^2*(m:ℝ)))
  let B : Set (Matrix (Fin (d+1)) (Fin (d+1)) ℝ × OrthogonalSphere (d+1)) :=
    {w | ‖Matrix.toEuclideanLin w.1 w.2.val‖<(1-ε)*Real.sqrt ((m:ℝ)/(d+1)) ∨
      (1+ε)*Real.sqrt ((m:ℝ)/(d+1))<‖Matrix.toEuclideanLin w.1 w.2.val‖}
  have hVec : Continuous (fun w : Matrix (Fin (d+1)) (Fin (d+1)) ℝ × OrthogonalSphere (d+1)=>
      WithLp.ofLp w.2.val) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin (d+1)=>ℝ)).comp
      (continuous_subtype_val.comp continuous_snd)
  have hNorm : Continuous (fun w : Matrix (Fin (d+1)) (Fin (d+1)) ℝ × OrthogonalSphere (d+1)=>
      ‖Matrix.toEuclideanLin w.1 w.2.val‖) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin (d+1)=>ℝ)).comp
      (continuous_fst.matrix_mulVec hVec)).norm
  have hB : MeasurableSet B :=
    (measurableSet_lt hNorm.measurable measurable_const).union
      (measurableSet_lt measurable_const hNorm.measurable)
  have hCov : ∀ (U : RealOrthogonalGroup (d+1)) P,
      ((U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*P*(U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ),z)∈B ↔ (P,U • z)∈B := by
    intro U P
    change (‖Matrix.toEuclideanLin ((U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*P*(U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) z.val‖<_ ∨
      _<‖Matrix.toEuclideanLin ((U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*P*(U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) z.val‖)↔_
    rw [orthogonal_conjugation_norm_action]
    rfl
  have hAvg := conjugation_invariant_event_haar_average d ν hInv z B hB hCov
  have hEach : ∀ᵐ P ∂ν,(@uniformUnitSphereMeasure (d+1)) {y | (P,y)∈B}≤ENNReal.ofReal p := by
    filter_upwards [hSupport] with P hP
    have h := hDet d P hP.1 hP.2.1 ε hε
    rw [hP.2.2] at h
    rw [←ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h
  have hBound : ν {P | (P,z)∈B}≤ENNReal.ofReal p := by
    rw [hAvg]
    calc
      _ ≤ ∫⁻ _P,ENNReal.ofReal p ∂ν := lintegral_mono_ae hEach
      _ = _ := by simp
  change (ν {P | (P,z)∈B}).toReal≤p
  exact ENNReal.toReal_le_of_le_ofReal (by dsimp [p]; positivity) hBound

/-- The uniform relative projection tail holds for every fixed vector, including zero. -/
theorem exists_invariant_projection_fixedVector_tail :
    ∃ c : ℝ, 0<c ∧ ∀ (d m : ℕ)
      (ν : Measure (Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) [IsProbabilityMeasure ν],
      (∀ U : RealOrthogonalGroup (d+1), Measure.map
        (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
          (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*(U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) ν=ν) →
      (∀ᵐ P ∂ν,P.transpose=P ∧ P*P=P ∧ P.rank=m) →
      ∀ (z : Euclidean (d+1)) (ε : ℝ), 0<ε →
        ν.real {P | ‖Matrix.toEuclideanLin P z‖<(1-ε)*Real.sqrt ((m:ℝ)/(d+1))*‖z‖ ∨
          (1+ε)*Real.sqrt ((m:ℝ)/(d+1))*‖z‖<‖Matrix.toEuclideanLin P z‖}≤
          2*Real.exp (-(c*ε^2*(m:ℝ))) := by
  obtain ⟨c,hc,htail⟩ := exists_invariant_projection_unit_tail
  refine ⟨c,hc,?_⟩
  intro d m ν _ hInv hSupport z ε hε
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
  have hnorm (P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :
      ‖Matrix.toEuclideanLin P z‖=‖z‖*‖Matrix.toEuclideanLin P x.val‖ := by
    calc
      _ = ‖Matrix.toEuclideanLin P (‖z‖ • x.val)‖ := by rw [hscaled]
      _ = _ := by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hzpos]
  have hsub : {P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ | ‖Matrix.toEuclideanLin P z‖<(1-ε)*Real.sqrt ((m:ℝ)/(d+1))*‖z‖ ∨
        (1+ε)*Real.sqrt ((m:ℝ)/(d+1))*‖z‖<‖Matrix.toEuclideanLin P z‖} ⊆
      {P | ‖Matrix.toEuclideanLin P x.val‖<(1-ε)*Real.sqrt ((m:ℝ)/(d+1)) ∨
        (1+ε)*Real.sqrt ((m:ℝ)/(d+1))<‖Matrix.toEuclideanLin P x.val‖} := by
    intro P hP
    change _∨_ at hP ⊢
    rw [hnorm] at hP
    rcases hP with hlo|hhi
    · left
      by_contra hnot
      have hnonneg := mul_nonneg hzpos.le (sub_nonneg.mpr (le_of_not_gt hnot))
      nlinarith
    · right
      by_contra hnot
      have hnonneg := mul_nonneg hzpos.le (sub_nonneg.mpr (le_of_not_gt hnot))
      nlinarith
  exact (measureReal_mono hsub).trans (htail d m ν hInv hSupport x ε hε)

/-- The actual root-second-moment center holds for every conjugation-invariant
probability law supported on rank-m orthogonal projections. This is a derived
identity, with no isotropy or second-moment premise. -/
lemma invariant_projection_unit_secondMoment (d m : ℕ)
    (ν : Measure (Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) [IsProbabilityMeasure ν]
    (hInv : ∀ U : RealOrthogonalGroup (d+1), Measure.map
      (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
        (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U) ν=ν)
    (hSupport : ∀ᵐ P ∂ν,P.transpose=P ∧ P*P=P ∧ P.rank=m)
    (z : OrthogonalSphere (d+1)) :
    (∫ P,‖Matrix.toEuclideanLin P z.val‖^2 ∂ν)=(m:ℝ)/(d+1) := by
  let F : Matrix (Fin (d+1)) (Fin (d+1)) ℝ × OrthogonalSphere (d+1)→ℝ≥0∞ :=
    fun w=>ENNReal.ofReal (‖Matrix.toEuclideanLin w.1 w.2.val‖^2)
  have hVec : Continuous (fun w : Matrix (Fin (d+1)) (Fin (d+1)) ℝ × OrthogonalSphere (d+1)=>
      WithLp.ofLp w.2.val) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin (d+1)=>ℝ)).comp
      (continuous_subtype_val.comp continuous_snd)
  have hNorm : Continuous (fun w : Matrix (Fin (d+1)) (Fin (d+1)) ℝ × OrthogonalSphere (d+1)=>
      ‖Matrix.toEuclideanLin w.1 w.2.val‖) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin (d+1)=>ℝ)).comp
      (continuous_fst.matrix_mulVec hVec)).norm
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (hNorm.pow 2).measurable
  have hCov : ∀ (U : RealOrthogonalGroup (d+1)) P,
      F ((U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*P*U,z)=F (P,U • z) := by
    intro U P
    dsimp [F]
    rw [orthogonal_conjugation_norm_action]
    rfl
  have hAvg := conjugation_invariant_function_haar_average d ν hInv z F hF hCov
  have hEach : ∀ᵐ P ∂ν,(∫⁻ y,F (P,y) ∂(@uniformUnitSphereMeasure (d+1)))=
      ENNReal.ofReal ((m:ℝ)/(d+1)) := by
    filter_upwards [hSupport] with P hP
    change (∫⁻ y,ENNReal.ofReal (‖Matrix.toEuclideanLin P y.val‖^2)
      ∂(@uniformUnitSphereMeasure (d+1)))=_
    rw [←ofReal_integral_eq_lintegral_ofReal
      (deterministic_projection_sphere_square_integrable d P hP.1 hP.2.1)
      (Filter.Eventually.of_forall (fun _=>sq_nonneg _)),
      deterministic_projection_sphere_secondMoment d P hP.1 hP.2.1,hP.2.2]
  have hE : (∫⁻ P,ENNReal.ofReal (‖Matrix.toEuclideanLin P z.val‖^2) ∂ν)=
      ENNReal.ofReal ((m:ℝ)/(d+1)) := by
    change (∫⁻ P,F (P,z) ∂ν)=_
    rw [hAvg,lintegral_congr_ae hEach]
    simp
  have hMeas : Measurable (fun P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
      ‖Matrix.toEuclideanLin P z.val‖^2) := by
    change Measurable (fun P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
      ‖WithLp.toLp 2 (P.mulVec (WithLp.ofLp z.val))‖^2)
    exact (((PiLp.continuous_toLp 2 (fun _ : Fin (d+1)=>ℝ)).comp
      (continuous_id.matrix_mulVec continuous_const)).norm.pow 2).measurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) hMeas.aestronglyMeasurable,hE,
    ENNReal.toReal_ofReal (by positivity)]

/-- The exact projected second moment under any invariant rank-m projection law is (m/n) times the squared vector norm. -/
lemma invariant_projection_fixedVector_secondMoment (d m : ℕ)
    (ν : Measure (Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) [IsProbabilityMeasure ν]
    (hInv : ∀ U : RealOrthogonalGroup (d+1), Measure.map
      (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
        (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U) ν=ν)
    (hSupport : ∀ᵐ P ∂ν,P.transpose=P ∧ P*P=P ∧ P.rank=m)
    (z : Euclidean (d+1)) :
    (∫ P,‖Matrix.toEuclideanLin P z‖^2 ∂ν)=((m:ℝ)/(d+1))*‖z‖^2 := by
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
  have hnorm (P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :
      ‖Matrix.toEuclideanLin P z‖=‖z‖*‖Matrix.toEuclideanLin P x.val‖ := by
    calc
      _ = ‖Matrix.toEuclideanLin P (‖z‖ • x.val)‖ := by rw [hscaled]
      _ = _ := by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hzpos]
  calc
    _ = ‖z‖^2*(∫ P,‖Matrix.toEuclideanLin P x.val‖^2 ∂ν) := by
      simp_rw [hnorm,mul_pow]
      rw [integral_const_mul]
    _ = _ := by rw [invariant_projection_unit_secondMoment d m ν hInv hSupport]; ring

/-- The literal root second moment is sqrt(m/n) times the fixed-vector norm. -/
lemma invariant_projection_fixedVector_RMS (d m : ℕ)
    (ν : Measure (Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) [IsProbabilityMeasure ν]
    (hInv : ∀ U : RealOrthogonalGroup (d+1), Measure.map
      (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
        (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*U) ν=ν)
    (hSupport : ∀ᵐ P ∂ν,P.transpose=P ∧ P*P=P ∧ P.rank=m)
    (z : Euclidean (d+1)) :
    Real.sqrt (∫ P,‖Matrix.toEuclideanLin P z‖^2 ∂ν)=
      Real.sqrt ((m:ℝ)/(d+1))*‖z‖ := by
  rw [invariant_projection_fixedVector_secondMoment d m ν hInv hSupport,
    Real.sqrt_mul (show 0≤(m:ℝ)/(d+1) by positivity),
    Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg z)]

end NumStability.HDP.Matrix.Projection

end
