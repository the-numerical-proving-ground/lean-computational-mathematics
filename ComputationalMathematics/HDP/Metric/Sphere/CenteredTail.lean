import ComputationalMathematics.HDP.Metric.Sphere.GeodesicConcentration
import ComputationalMathematics.HDP.Metric.Lipschitz.ZeroTail
import ComputationalMathematics.HDP.Scalar.SubGaussian.RMSRecentering

/-!
# Mean-centered spherical tails at exact nonnegative Lipschitz scale

The existing intrinsic spherical gauge bounds and scalar gauge-to-tail adapter
supply the positive-scale estimates. Radial transport retains the full canonical
law on every positive-radius sphere. Angular claims are exposed as shortest-arc
claims only in ambient dimension at least two. Zero-scale tails are separate
exact equalities; no exponential quotient is interpreted at zero scale.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Geodesic
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
open scoped NNReal ENNReal

namespace NumStability.HDP.Metric.Sphere.CenteredTail

/-- Nonnegative real constants for the literal angular distance. -/
def nonnegativeAngularAdmissible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} (f : RadiusSphere E R → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ x y, dist (f x) (f y) ≤ L * angularDistance R x y}

private def toSqrt (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 < R) :
    RadiusSphere (Euclidean n) R ≃ₜ RadiusSphere (Euclidean n) (Real.sqrt n) :=
  (radiusScale R hR).symm.trans
    (radiusScale (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn))

private lemma toSqrt_hasLaw (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 < R) :
    HasLaw (toSqrt n hn R hR) (sqrtDimensionArea n hn) (area n R hR) := by
  refine ⟨(toSqrt n hn R hR).continuous.measurable.aemeasurable, ?_⟩
  change Measure.map (toSqrt n hn R hR)
    (Measure.map (radiusScale R hR) (unitArea n)) = _
  rw [Measure.map_map (toSqrt n hn R hR).continuous.measurable
    (radiusScale R hR).continuous.measurable]
  have hcomp : (toSqrt n hn R hR) ∘ (radiusScale R hR) =
      radiusScale (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn) := by
    funext x
    simp [toSqrt]
  rw [hcomp]
  rfl

private lemma toSqrt_symm_dist (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 < R)
    (x y : RadiusSphere (Euclidean n) (Real.sqrt n)) :
    dist ((toSqrt n hn R hR).symm x) ((toSqrt n hn R hR).symm y) =
      (R / Real.sqrt n) * dist x y := by
  let s := radiusScale (E := Euclidean n) (Real.sqrt n)
    (RadialScaling.sqrt_dimension_pos hn)
  have hs := RadialScaling.radiusScale_dist (Real.sqrt n)
    (RadialScaling.sqrt_dimension_pos hn) (s.symm x) (s.symm y)
  change dist (s (s.symm x)) (s (s.symm y)) = _ at hs
  simp only [Homeomorph.apply_symm_apply] at hs
  change dist (radiusScale R hR (s.symm x)) (radiusScale R hR (s.symm y)) = _
  rw [RadialScaling.radiusScale_dist]
  rw [hs]
  rw [← mul_assoc, div_mul_cancel₀ _ (RadialScaling.sqrt_dimension_pos hn).ne']

private lemma toSqrt_symm_angular (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 < R)
    (x y : RadiusSphere (Euclidean n) (Real.sqrt n)) :
    angularDistance R ((toSqrt n hn R hR).symm x) ((toSqrt n hn R hR).symm y) =
      (R / Real.sqrt n) * angularDistance (Real.sqrt n) x y := by
  change R * InnerProductGeometry.angle
    (R • ((Real.sqrt (n : ℝ))⁻¹ • x.val))
    (R • ((Real.sqrt (n : ℝ))⁻¹ • y.val)) = _
  simp only [smul_smul]
  rw [InnerProductGeometry.angle_smul_smul
    (mul_ne_zero hR.ne' (inv_ne_zero (RadialScaling.sqrt_dimension_pos hn).ne'))]
  unfold angularDistance
  rw [← mul_assoc, div_mul_cancel₀ _ (RadialScaling.sqrt_dimension_pos hn).ne']

/-- Full-law mean gauge bound on every positive-radius sphere, at its exact
nonnegative optimal chord Lipschitz constant. -/
theorem radius_mean_psiTwo_nonnegative :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 0 < n) (R : ℝ) (hR : 0 < R)
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → RadiusSphere (Euclidean n) R),
      Measurable X → HasLaw X (area n R hR) P →
      ∀ f : RadiusSphere (Euclidean n) R → ℝ,
      (nonnegativeAdmissible f).Nonempty →
        Integrable (fun ω => f (X ω)) P ∧
        PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
          ENNReal.ofReal (C * R * sInf (nonnegativeAdmissible f) / Real.sqrt n) := by
  obtain ⟨C, hC, hbound⟩ :=
    Concentration.sphere_mean_psiTwo_sInf_all_realizations
  refine ⟨C, hC, ?_⟩
  intro n hn R hR Ω _ P _ X hX hLaw f hf
  let e := toSqrt n hn R hR
  let Y : Ω → RadiusSphere (Euclidean n) (Real.sqrt n) := fun ω => e (X ω)
  let g : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ := fun x => f (e.symm x)
  let L := sInf (nonnegativeAdmissible f)
  have hL : 0 ≤ L := sInf_nonnegativeAdmissible_nonneg f hf
  have hfLip := lipschitzWith_sInf_nonnegativeAdmissible f hf
  have hg : ∀ x y, dist (g x) (g y) ≤ ((R / Real.sqrt n) * L) * dist x y := by
    intro x y
    calc
      dist (g x) (g y) ≤ L * dist (e.symm x) (e.symm y) := hfLip.dist_le_mul (e.symm x) (e.symm y)
      _ = ((R / Real.sqrt n) * L) * dist x y := by
        rw [toSqrt_symm_dist]
        ring
  have hgReal : ((R / Real.sqrt n) * L) ∈
      NumStability.HDP.Metric.Concentration.realLipschitzConstants g := hg
  have hY : Measurable Y := e.continuous.measurable.comp hX
  have hYLaw : HasLaw Y (sqrtDimensionArea n hn) P :=
    (toSqrt_hasLaw n hn R hR).fun_comp hLaw
  obtain ⟨hi, hb⟩ := hbound n hn Ω P Y hY hYLaw g ⟨_, hgReal⟩
  let := Concentration.radiusSphere_nontrivial n hn (Real.sqrt n)
    (RadialScaling.sqrt_dimension_pos hn)
  have hinf : sInf (NumStability.HDP.Metric.Concentration.realLipschitzConstants g) ≤
      (R / Real.sqrt n) * L :=
    csInf_le ⟨0, fun a ha => NumStability.HDP.Metric.Concentration.realLipschitzConstant_nonneg ha⟩ hgReal
  have hfg : ∀ ω, g (Y ω) = f (X ω) := by intro ω; simp [g, Y]
  simp_rw [hfg] at hi hb
  refine ⟨hi, hb.trans (ENNReal.ofReal_mono ?_)⟩
  calc
    C * sInf (NumStability.HDP.Metric.Concentration.realLipschitzConstants g) ≤
        C * ((R / Real.sqrt n) * L) := mul_le_mul_of_nonneg_left hinf hC.le
    _ = C * R * sInf (nonnegativeAdmissible f) / Real.sqrt n := by dsimp [L]; ring

/-- Full-law mean gauge bound at the exact nonnegative angular Lipschitz
infimum. Shortest-arc interpretation uses n>=2. -/
theorem radius_angular_mean_psiTwo_nonnegative :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 0 < n) (R : ℝ) (hR : 0 < R)
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → RadiusSphere (Euclidean n) R),
      Measurable X → HasLaw X (area n R hR) P →
      ∀ f : RadiusSphere (Euclidean n) R → ℝ,
      (nonnegativeAngularAdmissible f).Nonempty →
        Integrable (fun ω => f (X ω)) P ∧
        PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
          ENNReal.ofReal (C * R * sInf (nonnegativeAngularAdmissible f) / Real.sqrt n) := by
  obtain ⟨C, hC, hbound⟩ :=
    Concentration.sphere_angular_mean_psiTwo_sInf_all_realizations
  refine ⟨C, hC, ?_⟩
  intro n hn R hR Ω _ P _ X hX hLaw f hf
  let e := toSqrt n hn R hR
  let Y : Ω → RadiusSphere (Euclidean n) (Real.sqrt n) := fun ω => e (X ω)
  let g : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ := fun x => f (e.symm x)
  have hY : Measurable Y := e.continuous.measurable.comp hX
  have hYLaw : HasLaw Y (sqrtDimensionArea n hn) P :=
    (toSqrt_hasLaw n hn R hR).fun_comp hLaw
  let := Concentration.radiusSphere_nontrivial n hn (Real.sqrt n)
    (RadialScaling.sqrt_dimension_pos hn)
  have hscales (L : ℝ) (hL : L ∈ nonnegativeAngularAdmissible f) :
      Integrable (fun ω => f (X ω)) P ∧
      PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
        ENNReal.ofReal ((C * R / Real.sqrt n) * L) := by
    have hg : ((R / Real.sqrt n) * L) ∈ angularLipschitzConstants g := by
      intro x y
      calc
        dist (g x) (g y) ≤ L * angularDistance R (e.symm x) (e.symm y) := hL.2 _ _
        _ = ((R / Real.sqrt n) * L) * angularDistance (Real.sqrt n) x y := by
          rw [toSqrt_symm_angular]
          ring
    obtain ⟨hi, hb⟩ := hbound n hn Ω P Y hY hYLaw g ⟨_, hg⟩
    have hinf : sInf (angularLipschitzConstants g) ≤ (R / Real.sqrt n) * L :=
      csInf_le ⟨0, fun a ha => angularLipschitzConstants_nonneg
        (RadialScaling.sqrt_dimension_pos hn) ha⟩ hg
    have hfg : ∀ ω, g (Y ω) = f (X ω) := by intro ω; simp [g, Y]
    simp_rw [hfg] at hi hb
    refine ⟨hi, hb.trans (ENNReal.ofReal_mono ?_)⟩
    calc
      C * sInf (angularLipschitzConstants g) ≤ C * ((R / Real.sqrt n) * L) :=
        mul_le_mul_of_nonneg_left hinf hC.le
      _ = (C * R / Real.sqrt n) * L := by ring
  obtain ⟨L, hL⟩ := hf
  refine ⟨(hscales L hL).1, ?_⟩
  have hb := NumStability.HDP.Metric.Concentration.ennreal_bound_at_real_sInf
    ⟨L, hL⟩ (fun a ha => ha.1)
    (div_pos (mul_pos hC hR) (RadialScaling.sqrt_dimension_pos hn))
    (fun a ha => (hscales a ha).2)
  have he : (C * R / Real.sqrt n) * sInf (nonnegativeAngularAdmissible f) =
      C * R * sInf (nonnegativeAngularAdmissible f) / Real.sqrt n := by ring
  rwa [he] at hb

/-- The optimal nonnegative angular constant is nonnegative. -/
theorem angular_sInf_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} (f : RadiusSphere E R → ℝ)
    (hf : (nonnegativeAngularAdmissible f).Nonempty) :
    0 ≤ sInf (nonnegativeAngularAdmissible f) :=
  le_csInf hf (fun _ hL => hL.1)

private theorem chord_of_angular {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} (hR : 0 < R) (f : RadiusSphere E R → ℝ)
    {L : ℝ} (hL : L ∈ nonnegativeAngularAdmissible f) :
    (Real.pi / 2) * L ∈ nonnegativeAdmissible f := by
  refine ⟨mul_nonneg (by positivity) hL.1, ?_⟩
  intro x y
  calc
    dist (f x) (f y) ≤ L * angularDistance R x y := hL.2 x y
    _ ≤ L * ((Real.pi / 2) * dist x y) :=
      mul_le_mul_of_nonneg_left (angularDistance_le_pi_half_dist hR x y) hL.1
    _ = ((Real.pi / 2) * L) * dist x y := by ring

/-- Angular admissibility supplies chord admissibility without changing the
observable or the underlying sphere. -/
theorem chord_admissible_of_angular {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} (hR : 0 < R) (f : RadiusSphere E R → ℝ)
    (hf : (nonnegativeAngularAdmissible f).Nonempty) :
    (nonnegativeAdmissible f).Nonempty := by
  obtain ⟨L, hL⟩ := hf
  exact ⟨_, chord_of_angular hR f hL⟩

private theorem chord_sInf_le_angular {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} (hR : 0 < R) (f : RadiusSphere E R → ℝ)
    (hf : (nonnegativeAngularAdmissible f).Nonempty) :
    sInf (nonnegativeAdmissible f) ≤ (Real.pi / 2) *
      sInf (nonnegativeAngularAdmissible f) := by
  have hp : 0 < Real.pi / 2 := by positivity
  have hinf : sInf (nonnegativeAdmissible f) / (Real.pi / 2) ≤
      sInf (nonnegativeAngularAdmissible f) := by
    apply le_csInf hf
    intro L hL
    apply (div_le_iff₀ hp).2
    simpa only [mul_comm] using
      sInf_nonnegativeAdmissible_le (chord_of_angular hR f hL)
  exact (div_le_iff₀ hp).1 hinf |>.trans_eq (mul_comm _ _)

/-- At zero optimal chord constant the centered closed tail has its exact
endpoint value, for every realization (a law hypothesis is unnecessary here). -/
theorem radius_chord_zero_tail (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 < R)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → RadiusSphere (Euclidean n) R) (f : RadiusSphere (Euclidean n) R → ℝ)
    (hf : (nonnegativeAdmissible f).Nonempty)
    (hz : sInf (nonnegativeAdmissible f) = 0) (t : ℝ) :
    P.real {ω | t ≤ |f (X ω) - ∫ z, f (X z) ∂P|} =
      if t ≤ 0 then 1 else 0 := by
  let := Concentration.radiusSphere_nontrivial n hn R hR
  exact centered_closed_tail_of_zero_optimal_constant P X f hf hz t

/-- Exact zero-optimum angular tail. The n>=2 hypothesis keeps the exposed
angular result in the shortest-arc domain. -/
theorem radius_angular_zero_tail (n : ℕ) (hn : 2 ≤ n) (R : ℝ) (hR : 0 < R)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → RadiusSphere (Euclidean n) R) (f : RadiusSphere (Euclidean n) R → ℝ)
    (hf : (nonnegativeAngularAdmissible f).Nonempty)
    (hz : sInf (nonnegativeAngularAdmissible f) = 0) (t : ℝ) :
    P.real {ω | t ≤ |f (X ω) - ∫ z, f (X z) ∂P|} =
      if t ≤ 0 then 1 else 0 := by
  have hc := chord_admissible_of_angular hR f hf
  have hzero : sInf (nonnegativeAdmissible f) = 0 := by
    apply le_antisymm
    · simpa only [hz, mul_zero] using chord_sInf_le_angular hR f hf
    · exact sInf_nonnegativeAdmissible_nonneg f hc
  exact radius_chord_zero_tail n (by omega) R hR Ω P X f hc hzero t

private lemma normalize_tail_scale (C R L t : ℝ) (n : ℕ) :
    -t ^ 2 / (2 * (C * R * L / Real.sqrt n)) ^ 2 =
      -(((2 * C) ^ 2)⁻¹ * (n : ℝ) * t ^ 2) / (R ^ 2 * L ^ 2) := by
  have hden : 2 * (C * R * L / Real.sqrt n) =
      ((2 * C) * R * L) / Real.sqrt n := by ring
  rw [hden, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_inv]
  ring

/-- One absolute constant controls both intrinsic mean-centered closed tails
under the actual canonical uniform law, at every positive radius. Chord distance
includes ambient dimension one; shortest-arc distance starts at dimension two.
The optimizer is the literal infimum of nonnegative admissible constants. -/
theorem radius_mean_closed_tail :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (_hn : 0 < n) (R : ℝ) (hR : 0 < R)
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → RadiusSphere (Euclidean n) R),
      Measurable X → HasLaw X (area n R hR) P →
      (∀ (f : RadiusSphere (Euclidean n) R → ℝ),
        (nonnegativeAdmissible f).Nonempty →
        0 < sInf (nonnegativeAdmissible f) → ∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ |f (X ω) - ∫ z, f (X z) ∂P|} ≤
          2 * Real.exp (-(c * (n : ℝ) * t ^ 2) /
            (R ^ 2 * sInf (nonnegativeAdmissible f) ^ 2))) ∧
      (2 ≤ n → ∀ (f : RadiusSphere (Euclidean n) R → ℝ),
        (nonnegativeAngularAdmissible f).Nonempty →
        0 < sInf (nonnegativeAngularAdmissible f) → ∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ |f (X ω) - ∫ z, f (X z) ∂P|} ≤
          2 * Real.exp (-(c * (n : ℝ) * t ^ 2) /
            (R ^ 2 * sInf (nonnegativeAngularAdmissible f) ^ 2))) := by
  obtain ⟨Cc, hCc, hc⟩ := radius_mean_psiTwo_nonnegative
  obtain ⟨Ca, hCa, ha⟩ := radius_angular_mean_psiTwo_nonnegative
  let C := Cc + Ca
  have hC : 0 < C := add_pos hCc hCa
  refine ⟨((2 * C) ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos (by positivity)), ?_⟩
  intro n hn R hR Ω _ P _ X hX hLaw
  constructor
  · intro f hf hL t ht
    have hb := (hc n hn R hR Ω P X hX hLaw f hf).2
    have hscale : Cc * R * sInf (nonnegativeAdmissible f) / Real.sqrt n ≤
        C * R * sInf (nonnegativeAdmissible f) / Real.sqrt n := by
      apply div_le_div_of_nonneg_right _ (RadialScaling.sqrt_dimension_pos hn).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hR.le) hL.le
    have hb' := hb.trans (ENNReal.ofReal_mono hscale)
    have hout := tail_of_gauge_le
      (div_pos (mul_pos (mul_pos hC hR) hL) (RadialScaling.sqrt_dimension_pos hn))
      hb' ht
    rw [normalize_tail_scale C R _ t n] at hout
    exact hout
  · intro _ f hf hL t ht
    have hb := (ha n hn R hR Ω P X hX hLaw f hf).2
    have hscale : Ca * R * sInf (nonnegativeAngularAdmissible f) / Real.sqrt n ≤
        C * R * sInf (nonnegativeAngularAdmissible f) / Real.sqrt n := by
      apply div_le_div_of_nonneg_right _ (RadialScaling.sqrt_dimension_pos hn).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hR.le) hL.le
    have hb' := hb.trans (ENNReal.ofReal_mono hscale)
    have hout := tail_of_gauge_le
      (div_pos (mul_pos (mul_pos hC hR) hL) (RadialScaling.sqrt_dimension_pos hn))
      hb' ht
    rw [normalize_tail_scale C R _ t n] at hout
    exact hout

private lemma area_one (n : ℕ) : area n 1 zero_lt_one = unitArea n := by
  unfold area
  have he : (radiusScale (E := Euclidean n) 1 zero_lt_one :
      RadiusSphere (Euclidean n) 1 → RadiusSphere (Euclidean n) 1) = id := by
    funext x
    apply Subtype.ext
    change (1 : ℝ) • x.val = x.val
    simp only [one_smul]
  rw [he, Measure.map_id]

private lemma normalize_sqrt_scale (c L t : ℝ) (n : ℕ) (hn : 0 < n) :
    -(c * (n : ℝ) * t ^ 2) / ((Real.sqrt n) ^ 2 * L ^ 2) =
      -(c * t ^ 2) / L ^ 2 := by
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp [(Nat.cast_pos.mpr hn).ne']

/-- The radius-sqrt(n) and unit-radius forms share the very same universal
constant, for both metrics and every full-law realization. -/
theorem sqrt_and_unit_mean_closed_tail :
    ∃ c : ℝ, 0 < c ∧
      (∀ (n : ℕ) (hn : 0 < n)
        (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
        Measurable X → HasLaw X (sqrtDimensionArea n hn) P →
        (∀ (f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ),
          (nonnegativeAdmissible f).Nonempty →
          0 < sInf (nonnegativeAdmissible f) → ∀ t : ℝ, 0 ≤ t →
          P.real {ω | t ≤ |f (X ω) - ∫ z, f (X z) ∂P|} ≤
            2 * Real.exp (-(c * t ^ 2) / sInf (nonnegativeAdmissible f) ^ 2)) ∧
        (2 ≤ n → ∀ (f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ),
          (nonnegativeAngularAdmissible f).Nonempty →
          0 < sInf (nonnegativeAngularAdmissible f) → ∀ t : ℝ, 0 ≤ t →
          P.real {ω | t ≤ |f (X ω) - ∫ z, f (X z) ∂P|} ≤
            2 * Real.exp (-(c * t ^ 2) / sInf (nonnegativeAngularAdmissible f) ^ 2))) ∧
      (∀ (n : ℕ) (_hn : 0 < n)
        (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → RadiusSphere (Euclidean n) 1),
        Measurable X → HasLaw X (unitArea n) P →
        (∀ (f : RadiusSphere (Euclidean n) 1 → ℝ),
          (nonnegativeAdmissible f).Nonempty →
          0 < sInf (nonnegativeAdmissible f) → ∀ t : ℝ, 0 ≤ t →
          P.real {ω | t ≤ |f (X ω) - ∫ z, f (X z) ∂P|} ≤
            2 * Real.exp (-(c * (n : ℝ) * t ^ 2) / sInf (nonnegativeAdmissible f) ^ 2)) ∧
        (2 ≤ n → ∀ (f : RadiusSphere (Euclidean n) 1 → ℝ),
          (nonnegativeAngularAdmissible f).Nonempty →
          0 < sInf (nonnegativeAngularAdmissible f) → ∀ t : ℝ, 0 ≤ t →
          P.real {ω | t ≤ |f (X ω) - ∫ z, f (X z) ∂P|} ≤
            2 * Real.exp (-(c * (n : ℝ) * t ^ 2) / sInf (nonnegativeAngularAdmissible f) ^ 2))) := by
  obtain ⟨c, hc, hb⟩ := radius_mean_closed_tail
  refine ⟨c, hc, ?_, ?_⟩
  · intro n hn Ω _ P _ X hX hLaw
    have h := hb n hn (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn)
      Ω P X hX hLaw
    constructor
    · intro f hf hL t ht
      simpa only [normalize_sqrt_scale c _ t n hn] using h.1 f hf hL t ht
    · intro hn2 f hf hL t ht
      simpa only [normalize_sqrt_scale c _ t n hn] using h.2 hn2 f hf hL t ht
  · intro n hn Ω _ P _ X hX hLaw
    have hLaw' : HasLaw X (area n 1 zero_lt_one) P := by
      simpa only [area_one] using hLaw
    have h := hb n hn 1 zero_lt_one Ω P X hX hLaw'
    constructor
    · intro f hf hL t ht
      simpa only [one_pow, one_mul] using h.1 f hf hL t ht
    · intro hn2 f hf hL t ht
      simpa only [one_pow, one_mul] using h.2 hn2 f hf hL t ht

end NumStability.HDP.Metric.Sphere.CenteredTail
