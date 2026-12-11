import ComputationalMathematics.Source.MeasureConcentration.Manifolds.SphereRicciCurvature.Signature
import ComputationalMathematics.HDP.Geometry.RiemannianPlainCompact
import ComputationalMathematics.HDP.Metric.Sphere.RicciConcentration
import ComputationalMathematics.HDP.Scalar.SubGaussian.SquareExponential

/-!
# Ricci curvature of the round sphere and concentration on the sphere: proof

The round metric is unique, so it is the metric `RoundMetric.roundMetric`, whose unit Ricci
values are all `d - 1` (`RoundRicci.ricci_of_unit`). The concentration bounds come from the
`ψ₂` estimates `sphere_mean_psiTwo_full_law` (great-circle distance) and
`chord_mean_psiTwo_full_law` (chordal distance) of
`NumStability.HDP.Metric.Sphere.RicciConcentration`, rewritten as square-exponential bounds.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u

open Set MeasureTheory ProbabilityTheory Bundle
open scoped ContDiff Manifold ENNReal

namespace NumStability.HDP.Contract.SphereRicciCurvature

open NumStability.HDP.Geometry.RiemannianPlain
open NumStability.Geometry.Manifold NumStability.Geometry.Sphere
open NumStability.HDP.Metric.LipschitzConstants NumStability.HDP.Scalar.SubGaussian

/-- The round metric `RoundMetric.roundMetric` of the sphere, at the types `Model d` and
`Sphere d`. -/
abbrev rm (d : ℕ) : Metric (Model d) (Sphere d) := RoundMetric.roundMetric (V := Ambient d) (d := d)

theorem metric_ext {d : ℕ} {g h : Metric (Model d) (Sphere d)}
    (hi : ∀ p v w, metricAt g p v w = metricAt h p v w) : g = h := by
  cases g
  cases h
  congr
  funext p
  ext v w
  exact hi p v w

theorem ambientVector_eq {d : ℕ} (p : Sphere d) (v : Model d) :
    ambientVector p v = RoundMetric.tangentEmbedding (V := Ambient d) (d := d) p v := by
  have hdiff : MDifferentiableAt (𝓡 d) 𝓘(ℝ, Ambient d)
      (Subtype.val : Sphere d → Ambient d) p :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  unfold RoundMetric.tangentEmbedding ambientVector
  rw [hdiff.mfderiv]
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
    modelWithCornersSelf_coe_symm, Function.comp_def, id_eq]
  rfl

theorem rm_isRound (d : ℕ) : IsRoundMetric (rm d) := by
  intro p v w
  rw [ambientVector_eq, ambientVector_eq]
  rfl

theorem sphere_nonempty (d : ℕ) (hd : 0 < d) : Nonempty (Sphere d) :=
  RoundRicci.nonempty_unitSphere (V := Ambient d) (by
    rw [(ambientDimension d).out]; omega)

theorem sphere_connected (d : ℕ) (hd : 0 < d) : ConnectedSpace (Sphere d) :=
  haveI := sphere_nonempty d hd
  haveI : PreconnectedSpace (Sphere d) :=
    NumStability.HDP.Metric.Sphere.RicciConcentration.sphere_preconnected d hd
  ⟨inferInstance⟩

theorem modelFinrank (d : ℕ) : Module.finrank ℝ (Model d) = d :=
  finrank_euclideanSpace_fin

theorem geometry : Geometry := by
  intro d hd
  have := sphere_nonempty d hd
  have := sphere_connected d hd
  refine ⟨⟨rm d, rm_isRound d⟩, fun g hg => ?_⟩
  have hg' : g = rm d := metric_ext fun p v w => by rw [hg, rm_isRound d]
  subst hg'
  refine ⟨⟨_, isLeviCivita_riemannianConnection (rm d)⟩, fun D hD => ⟨?_, ?_⟩⟩
  · rw [unitRicciValues_eq_of_isLeviCivita (rm d) D hD]
    apply Set.eq_singleton_iff_nonempty_unique_mem.mpr
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := FiniteModelUnitTangentCompactness.metricUnitTangents_nonempty (rm d)
        (by rw [modelFinrank]; exact hd)
      exact ⟨_, z, hz, rfl⟩
    · rintro r ⟨z, hz, rfl⟩
      exact RoundRicci.ricci_of_unit (V := Ambient d) (d := d) z.proj z.2 hz
  · rw [ricciConstant_eq_completedRicciLowerConstant (rm d) D hD]
    exact RoundRicci.completedRicciLowerConstant_eq (V := Ambient d) (d := d) hd

theorem uniformLaw_eq (d : ℕ) :
    uniformLaw d = @NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure (d + 1) := by
  unfold uniformLaw NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure
  rw [ProbabilityTheory.cond, Measure.restrict_univ]

theorem angleConstants_eq {d : ℕ} (f : Sphere d → ℝ) :
    angleConstants f = NumStability.HDP.Metric.Sphere.RicciConcentration.angularAdmissible f := by
  ext L
  simp only [angleConstants, NumStability.HDP.Metric.Sphere.RicciConcentration.angularAdmissible,
    Set.mem_ofPred_eq, Real.dist_eq]

theorem chordConstants_eq {d : ℕ} (f : Sphere d → ℝ) :
    chordConstants f = nonnegativeAdmissible f := by
  ext L
  simp only [chordConstants, nonnegativeAdmissible, Set.mem_ofPred_eq, Real.dist_eq,
    Subtype.dist_eq]

theorem concentration : Concentration.{u} := by
  refine ⟨NumStability.HDP.Metric.Sphere.RicciConcentration.spherePsiTwoConstant,
    NumStability.HDP.Metric.Sphere.RicciConcentration.spherePsiTwoConstant_pos, ?_⟩
  intro d hd Ω _ P _ X hX hmap
  have hlaw : HasLaw X (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure (d + 1)) P :=
    ⟨hX.aemeasurable, by rw [hmap, uniformLaw_eq]⟩
  have hC := NumStability.HDP.Metric.Sphere.RicciConcentration.spherePsiTwoConstant_pos
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [angleConstants_eq] at hf ⊢
    obtain ⟨hInt, hSub, hNorm⟩ :=
      NumStability.HDP.Metric.Sphere.RicciConcentration.sphere_mean_psiTwo_full_law d hd P X hX
        hlaw f hf
    have hb := div_nonneg (mul_nonneg hC.le (le_csInf hf fun _ h => h.1))
      (Real.sqrt_nonneg (((d + 1 : ℕ) : ℝ)))
    exact ⟨hInt, (psiTwoNorm_le_ofReal_iff_squareExponential P _ hSub.1 _ hb).mp hNorm⟩
  · rw [chordConstants_eq] at hf ⊢
    obtain ⟨hInt, hSub, hNorm⟩ :=
      NumStability.HDP.Metric.Sphere.RicciConcentration.chord_mean_psiTwo_full_law d hd P X hX
        hlaw f hf
    have hb := div_nonneg (mul_nonneg hC.le (le_csInf hf fun _ h => h.1))
      (Real.sqrt_nonneg (((d + 1 : ℕ) : ℝ)))
    exact ⟨hInt, (psiTwoNorm_le_ofReal_iff_squareExponential P _ hSub.1 _ hb).mp hNorm⟩

theorem contract : Statement.{u} := ⟨geometry, concentration⟩

end NumStability.HDP.Contract.SphereRicciCurvature
