import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianLineInvariance.Signature
import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianLineCanonicalProfile.Contract
import ComputationalMathematics.HDP.Scalar.SubGaussian.SquareExponential
import ComputationalMathematics.HDP.Geometry.Grassmannian.IntrinsicInvariance

/-!
# Lines in `ℝⁿ` as the sphere modulo antipodes, with explicit distances and invariant law: proof

The explicit Lipschitz sets agree with those of the metric spaces; the law of a uniform
random line is the canonical law of `G(n,1)`, which is invariant and is the only invariant
probability; and square-exponential concentration at scale `b ≥ 0` is equivalent to the
`ψ₂` bound `‖F - E F‖_{ψ₂} ≤ b`. The statement therefore follows from
`GrassmannianLineCanonicalProfile.Statement`, and conversely implies it.
-/

noncomputable section

open MeasureTheory
open NumStability.HDP.RealSubspace
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
open NumStability.EuclideanProjection
open NumStability.HDP.Contract.GrassmannianLineCanonicalProfile (UnitSphere opposite lineOf)
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract.GrassmannianLineInvariance

/-- The Borel σ-algebra on subspaces of `ℝⁿ`. -/
local instance (n : ℕ) : MeasurableSpace (Subspace n) := subspaceBorel n
/-- The Borel σ-algebra of the projection metric on the Grassmannian of lines. -/
local instance (n : ℕ) : MeasurableSpace (Grassmannian n 1) := grassmannBorel n 1
/-- The projection metric on the Grassmannian of lines. -/
local instance (n : ℕ) : MetricSpace (Grassmannian n 1) := ProjectionMetric.grassmannMetric n 1
/-- The projection metric generates the σ-algebra of the Grassmannian of lines. -/
local instance (n : ℕ) : BorelSpace (Grassmannian n 1) :=
  ⟨(ProjectionMetric.grassmannMetric_borel n 1).symm⟩

private theorem line_admissible {n : ℕ} (F : Grassmannian n 1 → ℝ) :
    admissible lineDistance F = nonnegativeAdmissible F := by
  ext c
  simp [admissible, nonnegativeAdmissible, lineDistance, Real.dist_eq,
    ProjectionMetric.grassmannMetric_dist]

private theorem chord_admissible {n : ℕ} (f : UnitSphere n → ℝ) :
    admissible chordDistance f = nonnegativeAdmissible f := by
  ext c
  simp [admissible, nonnegativeAdmissible, chordDistance, Subtype.dist_eq,
    dist_eq_norm]

private theorem lineLaw_eq {n : ℕ} (hn : 0 < n) :
    lineLaw n = CanonicalLaw.intrinsicLaw n 1 (Nat.succ_le_of_lt hn) := by
  obtain ⟨geometry, _⟩ := GrassmannianLineCanonicalProfile.contract
  exact (geometry n hn).2.2.2.2.2.1

private theorem invariant_intrinsic {n : ℕ} (hn : 0 < n) :
    IsInvariant n (CanonicalLaw.intrinsicLaw n 1 (Nat.succ_le_of_lt hn)) := by
  intro Q
  apply (CanonicalLaw.rotateGrassmannian_map_eq_iff n 1 Q _).mpr
  rw [CanonicalLaw.intrinsic_map_val]
  exact canonicalHaarSubspaceLaw_invariant _ Q

private theorem invariant_unique {n : ℕ} (hn : 0 < n) (μ : Measure (Grassmannian n 1))
    [IsProbabilityMeasure μ] (hInv : IsInvariant n μ) : μ = lineLaw n := by
  rw [lineLaw_eq hn]
  apply CanonicalLaw.intrinsic_unique
  have hMeas := (CanonicalLaw.measurableEmbedding_val n 1).measurable
  let : IsProbabilityMeasure (μ.map Subtype.val) :=
    inferInstance
  apply CanonicalLaw.ambient_unique
  · exact fun Q => (CanonicalLaw.rotateGrassmannian_map_eq_iff n 1 Q μ).mp (hInv Q)
  · apply (ae_map_iff hMeas.aemeasurable (CanonicalLaw.measurable_rank_stratum n 1)).mpr
    exact Filter.Eventually.of_forall fun E => E.property

private theorem centered_iff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ) (hf : Measurable f) (b : ℝ) (hb : 0 ≤ b) :
    CenteredBound μ f b ↔
      Integrable f μ ∧ PsiTwoNorm μ (fun x => f x - ∫ y, f y ∂μ) ≤ ENNReal.ofReal b := by
  exact and_congr_right fun _ =>
    (psiTwoNorm_le_ofReal_iff_squareExponential μ _ (hf.sub measurable_const) b hb).symm

/-- The antipodal quotient statement with explicit distances and invariant law; the law of a
uniform random line is identified through the uniqueness of invariant probabilities. -/
theorem contract : Statement := by
  obtain ⟨geometry, singleton, profile⟩ := GrassmannianLineCanonicalProfile.contract
  refine ⟨?_, singleton, ?_⟩
  · intro n hn
    obtain ⟨span, onto, quotient, fibers, hMeas, _, even, pull, descend, pullInf, descendInf⟩ :=
      geometry n hn
    refine ⟨span, onto, quotient, fibers, hMeas, ?_, ?_, ?_, even, ?_, ?_, ?_, ?_⟩
    · rw [lineLaw_eq hn]
      infer_instance
    · rw [lineLaw_eq hn]
      exact invariant_intrinsic hn
    · intro μ hμ hInv
      let := hμ
      exact invariant_unique hn μ hInv
    · intro c F hc
      rw [line_admissible] at hc
      let k : ℝ≥0 := NNReal.mk c hc.1
      have h := pull k F ((mem_nonnegativeAdmissible_iff_lipschitzWith F c hc.1).mp hc)
      refine ⟨?_, h.2⟩
      rw [chord_admissible]
      exact ⟨mul_nonneg (by norm_num) hc.1, by simpa [k] using h.1.dist_le_mul⟩
    · intro c f hc hEven
      rw [chord_admissible] at hc
      let k : ℝ≥0 := NNReal.mk c hc.1
      obtain ⟨F, hF, hLip⟩ := descend k f
        ((mem_nonnegativeAdmissible_iff_lipschitzWith f c hc.1).mp hc) hEven
      refine ⟨F, hF, ?_⟩
      rw [line_admissible]
      exact ⟨mul_nonneg (by norm_num) hc.1, by simpa [k] using hLip.dist_le_mul⟩
    · simpa only [line_admissible, chord_admissible] using pullInf
    · simpa only [line_admissible, chord_admissible] using descendInf
  · intro C hC hG n hn f hf hEven
    rw [chord_admissible] at hf ⊢
    let := NumStability.HDP.Metric.Sphere.CanonicalLaw.unitArea_probability hn
    have hfM := (lipschitzWith_sInf_nonnegativeAdmissible f hf).continuous.measurable
    apply (centered_iff _ f hfM _ ?_).mpr
    · refine profile C hC ?_ n hn f hf hEven
      intro k hk F hF
      have h := hG k hk F (by simpa only [line_admissible] using hF)
      rw [line_admissible, lineLaw_eq hk] at h
      have hFM := (lipschitzWith_sInf_nonnegativeAdmissible F hF).continuous.measurable
      exact (centered_iff _ F hFM _
        (div_nonneg (mul_nonneg hC.le (sInf_nonnegativeAdmissible_nonneg F hF))
          (Real.sqrt_nonneg ↑k))).mp h
    · exact div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hC.le) (sInf_nonnegativeAdmissible_nonneg f hf))
        (Real.sqrt_nonneg ↑n)


/-- The formulation with explicit distances and invariant law implies the formulation on the
canonical probability spaces. -/
theorem canonical_of_invariant (h : Statement) : GrassmannianLineCanonicalProfile.Statement := by
  obtain ⟨geometry, singleton, profile⟩ := h
  refine ⟨?_, singleton, ?_⟩
  · intro n hn
    obtain ⟨span, onto, quotient, fibers, hMeas, _, _, unique, even, pull, descend,
      pullInf, descendInf⟩ := geometry n hn
    have hLaw : lineLaw n = CanonicalLaw.intrinsicLaw n 1 (Nat.succ_le_of_lt hn) :=
      (unique _ inferInstance (invariant_intrinsic hn)).symm
    refine ⟨span, onto, quotient, fibers, hMeas, hLaw, even, ?_, ?_, ?_, ?_⟩
    · intro L F hF
      have hL : (L : ℝ) ∈ admissible lineDistance F := by
        rw [line_admissible]
        exact ⟨L.2, hF.dist_le_mul⟩
      obtain ⟨hP, hEven⟩ := pull L F hL
      rw [chord_admissible] at hP
      exact ⟨LipschitzWith.of_dist_le_mul (by simpa using hP.2), hEven⟩
    · intro L f hf hEven
      have hL : (L : ℝ) ∈ admissible chordDistance f := by
        rw [chord_admissible]
        exact ⟨L.2, hf.dist_le_mul⟩
      obtain ⟨F, hF, hP⟩ := descend L f hL hEven
      rw [line_admissible] at hP
      exact ⟨F, hF, LipschitzWith.of_dist_le_mul (by simpa using hP.2)⟩
    · simpa only [line_admissible, chord_admissible] using pullInf
    · simpa only [line_admissible, chord_admissible] using descendInf
  · intro C hC hGrass n hn f hf hEven
    have h := profile C hC ?_ n hn f (by simpa only [chord_admissible] using hf) hEven
    · rw [chord_admissible] at h
      let := NumStability.HDP.Metric.Sphere.CanonicalLaw.unitArea_probability hn
      exact (centered_iff _ f (lipschitzWith_sInf_nonnegativeAdmissible f hf).continuous.measurable _
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le)
          (sInf_nonnegativeAdmissible_nonneg f hf)) (Real.sqrt_nonneg ↑n))).mp h
    · intro k hk F hF
      rw [line_admissible] at hF ⊢
      rw [lineLaw_eq hk]
      exact (centered_iff _ F (lipschitzWith_sInf_nonnegativeAdmissible F hF).continuous.measurable _
        (div_nonneg (mul_nonneg hC.le (sInf_nonnegativeAdmissible_nonneg F hF))
          (Real.sqrt_nonneg ↑k))).mpr (hGrass k hk F hF)

end NumStability.HDP.Contract.GrassmannianLineInvariance
