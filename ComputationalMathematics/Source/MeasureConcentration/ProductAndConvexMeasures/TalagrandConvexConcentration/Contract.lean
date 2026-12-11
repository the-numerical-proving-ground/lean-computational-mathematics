import ComputationalMathematics.Source.MeasureConcentration.ProductAndConvexMeasures.TalagrandConvexConcentration.Signature
import ComputationalMathematics.HDP.Probability.ConvexDistance.FiniteIndependent
import ComputationalMathematics.HDP.Metric.BoundedCoordinateQuantization
import ComputationalMathematics.HDP.Metric.IntrinsicDomainExtension
import ComputationalMathematics.HDP.Scalar.SubGaussian.CenteredLimits
import Mathlib.Topology.Constructions
import Mathlib.Tactic

/-!
# Talagrand's concentration inequality for convex Lipschitz functions: proof

For coordinates taking finitely many values, the convex-distance moment bound for product
measures gives the estimate. General coordinates bounded by `1` are approximated by
measurable quantizations with finitely many values; the quantized functions converge almost
surely, and a Fatou argument passes the `ψ₂` bound to the limit with the same universal
constant. A function with Lipschitz constant zero is constant.
-/

noncomputable section
open scoped NNReal
open MeasureTheory
open NumStability.HDP.Metric.IntrinsicDomainExtension
open NumStability.HDP.Contract.TalagrandConvexConcentration
open NumStability.HDP.Metric.LipschitzConstants

namespace NumStability.HDP.Contract.TalagrandConvexConcentration.ProofSupport

theorem cubeSet_convex (n : ℕ) : Convex ℝ (cubeSet n) := by
  intro x hx y hy a b ha hb hab i
  change |a * x i + b * y i| ≤ 1
  calc
    |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add
      (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = 1 := by simpa only [mul_one] using hab

theorem cubeSet_compact (n : ℕ) : IsCompact (cubeSet n) := by
  have heq : cubeSet n =
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.ofLp x, ?_, by simp⟩
      intro i hi
      exact abs_le.mp (hx i)
    · rintro ⟨y, hy, rfl⟩
      intro i
      exact abs_le.mpr (hy i (Set.mem_univ _))
  rw [heq]
  exact (isCompact_univ_pi fun _ : Fin n => isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))

theorem intrinsic_convex_extension {n : ℕ} {f : Cube n → ℝ}
    (hf : IntrinsicConvex f) : ConvexOn ℝ (cubeSet n) (extendOnD f) := by
  apply convexOn_extendOnD (cubeSet_convex n)
  exact hf

theorem intrinsic_lipschitz_extension {n : ℕ} {f : Cube n → ℝ}
    (hne : (nonnegativeAdmissible f).Nonempty) :
    LipschitzOnWith
      (⟨sInf (nonnegativeAdmissible f), sInf_nonnegativeAdmissible_nonneg f hne⟩ : ℝ≥0)
      (extendOnD f) (cubeSet n) :=
  lipschitzOnWith_extendOnD (lipschitzWith_sInf_nonnegativeAdmissible f hne)

theorem clipVector_eq_of_mem {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ cubeSet n) : clipVector x = x := by
  ext i
  have hi := abs_le.mp (hx i)
  change min 1 (max (-1) (x i)) = x i
  rw [max_eq_right hi.1, min_eq_right hi.2]

theorem clipCube_coe_eq_of_mem {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ cubeSet n) : (clipCube x : EuclideanSpace ℝ (Fin n)) = x :=
  clipVector_eq_of_mem hx

theorem continuous_clipVector {n : ℕ} :
    Continuous (clipVector (n := n)) := by
  unfold clipVector
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
  apply continuous_pi
  intro i
  exact continuous_const.min (continuous_const.max (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i))

theorem continuous_clipCube {n : ℕ} : Continuous (clipCube (n := n)) := by
  apply Continuous.subtype_mk
  exact continuous_clipVector

theorem measurable_raw_vector {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω => WithLp.toLp 2 (fun i => X i ω) : Ω → EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
    (Measurable.of_eval hX)

theorem clipCube_coe_ae_eq_raw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) :
    ∀ᵐ ω ∂μ,
      (clipCube (WithLp.toLp 2 (fun i => X i ω)) : EuclideanSpace ℝ (Fin n)) =
        WithLp.toLp 2 (fun i => X i ω) := by
  have hall : ∀ᵐ ω ∂μ, ∀ i, |X i ω| ≤ 1 := ae_all_iff.mpr hX
  filter_upwards [hall] with ω hω
  exact clipCube_coe_eq_of_mem hω

theorem integrable_clipped_scalar {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : Measurable Z) {f : Cube n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) : Integrable (fun ω => f (clipCube (Z ω))) μ :=
  integrable_comp_of_compact_domain (cubeSet_compact n) hf.continuous
    (continuous_clipCube.measurable.comp hZ)

/-- Clipping leaves the coordinate vector unchanged almost surely, and the clipped function
    is integrable; neither conclusion needs independence or convexity. -/
theorem clipping_and_integrability {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hXbound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1)
    (f : Cube n → ℝ) (hne : (nonnegativeAdmissible f).Nonempty) :
    (∀ᵐ ω ∂μ,
      (clipCube (WithLp.toLp 2 (fun i => X i ω)) : EuclideanSpace ℝ (Fin n)) =
        WithLp.toLp 2 (fun i => X i ω)) ∧
      Integrable (fun ω => f (clipCube (WithLp.toLp 2 (fun i => X i ω)))) μ := by
  refine ⟨clipCube_coe_ae_eq_raw μ hXbound, ?_⟩
  exact integrable_clipped_scalar μ (measurable_raw_vector hX)
    (lipschitzWith_sInf_nonnegativeAdmissible f hne)

end NumStability.HDP.Contract.TalagrandConvexConcentration.ProofSupport

noncomputable section

universe u

namespace NumStability.HDP.Contract.TalagrandConvexConcentration.ProofSupport

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Topology
open NumStability.HDP.Contract.TalagrandConvexConcentration
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
open NumStability.HDP.Metric.IntrinsicDomainExtension NumStability.HDP.Contract.TalagrandConvexConcentration.ProofSupport
open NumStability.HDP.Probability.ConvexDistance.Geometry NumStability.HDP.Probability.ConvexDistance.FiniteCube NumStability.HDP.Metric.BoundedCoordinateQuantization

theorem integral_mem_Icc_of_norm_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (M : ℝ) (hZI : Integrable Z μ) (hZB : ∀ ω, ‖Z ω‖ ≤ M) :
    (∫ ω, Z ω ∂μ) ∈ Set.Icc (-M) M := by
  have hAbs : |∫ ω, Z ω ∂μ| ≤ M := by
    calc
      |∫ ω, Z ω ∂μ| ≤ ∫ ω, ‖Z ω‖ ∂μ := norm_integral_le_integral_norm Z
      _ ≤ ∫ _ : Ω, M ∂μ := integral_mono hZI.norm (integrable_const M) hZB
      _ = M := by simp
  exact abs_le.mp hAbs

theorem quantized_observable_eq {n : ℕ} (k : ℕ) (hk : 0 < k)
    (f : Cube n → ℝ) (x : Vector n) :
    observable (value k) (extendOnD f) (fun i => index k (x i)) =
      f ⟨vector n k x, vector_in_cube n k hk x⟩ := by
  change extendOnD f (vector n k x) = _
  exact extendOnD_of_mem f (vector_in_cube n k hk x)

/-- Talagrand's inequality, from the bounds for finitely-valued coordinates and measurable
coordinate approximation. -/
theorem talagrand_convex_concentration : talagrandConvexConcentrationStatement.{u} := by
  obtain ⟨Cfinite, hCfinite, hFinite⟩ :=
    NumStability.HDP.Probability.ConvexDistance.FiniteIndependent.finite_independent_centered_psiTwo_uniform
  let C : ℝ := 2 * (1 + 32 * Real.exp 1) * Cfinite
  unfold talagrandConvexConcentrationStatement
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n _hn Ω _ μ _ X hX hind hXbound f hf hne
  let raw : Ω → Vector n := fun ω => WithLp.toLp 2 (fun i => X i ω)
  let Y : Ω → ℝ := fun ω => f (clipCube (raw ω))
  change (∀ᵐ ω ∂μ, (clipCube (raw ω) : Vector n) = raw ω) ∧
    Integrable Y μ ∧
      PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
        ENNReal.ofReal (C * sInf (nonnegativeAdmissible f))
  have hClipInt := clipping_and_integrability μ X hX hXbound f hne
  refine ⟨hClipInt.1, hClipInt.2, ?_⟩
  let L : ℝ≥0 :=
    ⟨sInf (nonnegativeAdmissible f), sInf_nonnegativeAdmissible_nonneg f hne⟩
  have hLip : LipschitzWith L f := lipschitzWith_sInf_nonnegativeAdmissible f hne
  change PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
    ENNReal.ofReal (C * (L : ℝ))
  by_cases hLzero : (L : ℝ) = 0
  · have hConst : ∀ x y : Cube n, f x = f y := by
      intro x y
      apply dist_le_zero.mp
      have h := hLip.dist_le_mul x y
      simpa only [hLzero, zero_mul] using h
    let c : ℝ := f (clipCube (0 : Vector n))
    have hYconst : Y = (fun _ : Ω => c) := by
      funext ω
      exact hConst (clipCube (raw ω)) (clipCube (0 : Vector n))
    have hCenterZero : (fun ω => Y ω - ∫ η, Y η ∂μ) = (fun _ : Ω => 0) := by
      rw [hYconst]
      simp
    rw [hCenterZero, hLzero]
    simp only [PsiTwoNorm, psiTwoGauge_zero, mul_zero, ENNReal.ofReal_zero, le_refl]
  · have hLpos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg (Ne.symm hLzero)
    have hConv : ConvexOn ℝ (cubeSet n) (extendOnD f) :=
      intrinsic_convex_extension hf
    have hLipOn : LipschitzOnWith L (extendOnD f) (cubeSet n) :=
      intrinsic_lipschitz_extension hne
    let Xq : (k : ℕ) → Fin n → Ω → Alphabet (k + 1) :=
      fun k i ω => index (k + 1) (X i ω)
    have hXq : ∀ k i, Measurable (Xq k i) :=
      fun k i => (measurable_index (k + 1)).comp (hX i)
    have hIndq : ∀ k, iIndepFun (Xq k) μ := by
      intro k
      exact hind.comp (fun _ => index (k + 1)) (fun _ => measurable_index (k + 1))
    let Q : ℕ → Ω → Vector n := fun k ω => vector n (k + 1) (raw ω)
    let R : ℕ → Ω → Cube n := fun k ω =>
      ⟨Q k ω, vector_in_cube n (k + 1) (Nat.zero_lt_succ k) (raw ω)⟩
    let Zq : ℕ → Ω → ℝ := fun k ω => f (R k ω)
    have hObsEq : ∀ k,
        (fun ω => observable (value (k + 1)) (extendOnD f) (fun i => Xq k i ω)) =
          Zq k := by
      intro k
      funext ω
      exact quantized_observable_eq (k + 1) (Nat.zero_lt_succ k) f (raw ω)
    have hDomain : ∀ k, ∀ x : Fin n → Alphabet (k + 1),
        point (realTuple (value (k + 1)) x) ∈ cubeSet n := by
      intro k x i
      exact value_in_cube (k + 1) (Nat.zero_lt_succ k) (x i)
    have hApprox : ∀ k, Integrable (Zq k) μ ∧
        PsiTwoNorm μ (fun ω => Zq k ω - ∫ η, Zq k η ∂μ) ≤
          ENNReal.ofReal (Cfinite * (L : ℝ)) := by
      intro k
      have h := hFinite μ (Xq k) (hXq k) (hIndq k) (value (k + 1))
        (value_injective (k + 1) (Nat.zero_lt_succ k))
        (value_in_cube (k + 1) (Nat.zero_lt_succ k))
        hConv hLipOn (hDomain k) hLpos
      rw [hObsEq k] at h
      have hpoint : ∀ ω : Ω,
          observable (value (k + 1)) (extendOnD f) (fun i => Xq k i ω) = Zq k ω :=
        fun ω => congrFun (hObsEq k) ω
      simp only [hpoint] at h
      exact h
    have hZqMeas : ∀ k, Measurable (Zq k) := by
      intro k
      have hTuple : Measurable (fun ω i => Xq k i ω) := Measurable.of_eval (hXq k)
      have hObs : Measurable
          (observable (value (k + 1)) (extendOnD f) : (Fin n → Alphabet (k + 1)) → ℝ) :=
        measurable_of_finite _
      have h := hObs.comp hTuple
      change Measurable
        (fun ω => observable (value (k + 1)) (extendOnD f) (fun i => Xq k i ω)) at h
      rw [hObsEq k] at h
      exact h
    have hRawMeas : Measurable raw := measurable_raw_vector hX
    have hYMeas : Measurable Y :=
      hLip.continuous.measurable.comp (continuous_clipCube.measurable.comp hRawMeas)
    have hLimit : ∀ᵐ ω ∂μ, Tendsto (fun k => Zq k ω) atTop (𝓝 (Y ω)) := by
      have hall : ∀ᵐ ω ∂μ, ∀ i, |X i ω| ≤ 1 := ae_all_iff.mpr hXbound
      filter_upwards [hall] with ω hω
      have hRawCube : raw ω ∈ cubeSet n := hω
      have hQ : Tendsto (fun k => Q k ω) atTop (𝓝 (raw ω)) :=
        vector_tendsto n (raw ω) hω
      have hR : Tendsto (fun k => R k ω) atTop (𝓝 (clipCube (raw ω))) := by
        apply tendsto_subtype_rng.mpr
        change Tendsto (fun k => Q k ω) atTop (𝓝 (clipCube (raw ω) : Vector n))
        rw [clipCube_coe_eq_of_mem hRawCube]
        exact hQ
      exact (hLip.continuous.tendsto (clipCube (raw ω))).comp hR
    let : CompactSpace (Cube n) := isCompact_iff_compactSpace.mp (cubeSet_compact n)
    obtain ⟨M, hM⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (Cube n))).exists_bound_of_continuousOn
        hLip.continuous.continuousOn
    have hCenters : ∀ k, (∫ ω, Zq k ω ∂μ) ∈ Set.Icc (-M) M := by
      intro k
      apply integral_mem_Icc_of_norm_bound μ (Zq k) M (hApprox k).1
      intro ω
      exact hM (R k ω) (Set.mem_univ _)
    have hBound := NumStability.HDP.Scalar.SubGaussian.CenteredLimits.centered_gauge_ae_limit
      μ Zq Y M (Cfinite * (L : ℝ)) (mul_pos hCfinite hLpos) hZqMeas
      (fun k => (hApprox k).1) hYMeas hClipInt.2 hLimit hCenters
      (fun k => (hApprox k).2)
    calc
      PsiTwoNorm μ (fun ω => Y ω - ∫ η, Y η ∂μ) ≤
          ENNReal.ofReal (2 * (1 + 32 * Real.exp 1) * (Cfinite * (L : ℝ))) := hBound
      _ = ENNReal.ofReal (C * (L : ℝ)) := by
        congr 1
        dsimp [C]
        ring

end NumStability.HDP.Contract.TalagrandConvexConcentration.ProofSupport

end

namespace NumStability.HDP.Contract.TalagrandConvexConcentration

/-- Talagrand's concentration inequality for convex Lipschitz functions on the cube, at the
optimal Lipschitz constant. -/
theorem contract : talagrandConvexConcentrationStatement.{u} :=
  ProofSupport.talagrand_convex_concentration

end NumStability.HDP.Contract.TalagrandConvexConcentration
