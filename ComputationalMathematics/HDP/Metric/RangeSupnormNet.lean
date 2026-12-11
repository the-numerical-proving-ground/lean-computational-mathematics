import ComputationalMathematics.HDP.Metric.EuclideanBallCovering
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Actual finite nets in a linear range with its inherited supremum norm

A finite-dimensional real normed space has an actual radius-1/32 net of its
unit ball with at most 65 to the dimension points. Scaling this net in the
range of a map into a finite real function space gives a radius-eta net of
the radius-32eta ball. The range keeps its original inherited Pi supremum
norm throughout; no Euclidean coordinate norm replaces it.

This constructs a net from the existing volumetric theorem. It does not
assume an encoder, a net cardinality profile, or a JL lower bound.
-/

noncomputable section
set_option autoImplicit false
open Set Module
open scoped NNReal

namespace NumStability.HDP.Metric.RangeSupnormNet

/-- The existing generic volumetric estimate produces actual finite centers,
not merely an upper bound conditional on a supplied cover. -/
theorem exists_unit_net_radius_inv32
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ C : Finset V,
      (C.card : ℝ) ≤ (65 : ℝ) ^ finrank ℝ V ∧
      (∀ z ∈ C, ‖z‖ ≤ 1) ∧
      ∀ x : V, ‖x‖ ≤ 1 → ∃ z ∈ C, ‖x - z‖ ≤ (1 : ℝ) / 32 := by
  classical
  let K : Set V := Metric.closedBall 0 1
  let r : ℝ≥0 := 1 / 32
  have hr : r ≠ 0 := by norm_num [r]
  have hcompact : IsCompact K := isCompact_closedBall 0 1
  obtain ⟨D, hDK, hDfinite, hDcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact (s := K) hr hcompact
  have hfinite : Metric.coveringNumber r K ≠ ⊤ :=
    ne_of_lt ((hDcover.coveringNumber_le_encard hDK).trans_lt hDfinite.encard_lt_top)
  obtain ⟨C, hCK, hCfinite, hCcover, hCcard⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hfinite
  let U : Finset V := hCfinite.toFinset
  have hcardCast : (U.card : ℕ∞) = Metric.coveringNumber r K := by
    calc
      (U.card : ℕ∞) = C.encard := by
        rw [← hCfinite.cast_ncard_eq]
        exact congrArg (fun n : ℕ => (n : ℕ∞))
          (Set.ncard_eq_toFinset_card C hCfinite).symm
      _ = Metric.coveringNumber r K := hCcard
  have hcard : U.card = (Metric.coveringNumber r K).toNat := by
    simpa only [ENat.toNat_natCast] using congrArg ENat.toNat hcardCast
  have hbound :=
    NumStability.HDP.Metric.coveringNumber_toNat_le_two_div_add_one_pow_of_compact_unit_subset
      K hcompact (show K ⊆ Metric.closedBall (0 : V) 1 from subset_rfl)
      (r := r) (by norm_num [r])
  norm_num [r] at hbound
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [hcard]
    convert hbound using 1
  · intro z hz
    have hzC : z ∈ C := by simpa only [U, Set.Finite.mem_toFinset] using hz
    have hzK := hCK hzC
    simpa only [K, Metric.mem_closedBall, dist_zero_right] using hzK
  · intro x hx
    have hxK : x ∈ K := by
      simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
    have hxUnion := (Metric.isCover_iff_subset_iUnion_closedBall.mp hCcover) hxK
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hxUnion
    obtain ⟨hzC, hxz⟩ := Set.mem_iUnion.mp hz
    have hnear : ‖x - z‖ ≤ (r : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hxz
    refine ⟨z, ?_, ?_⟩
    · simpa only [U, Set.Finite.mem_toFinset] using hzC
    · simpa only [r, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hnear

/-- The actual linear range has dimension at most the Euclidean source
dimension; its norm remains the inherited target Pi supremum norm. -/
theorem range_finrank_le {m Δ : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin Δ → ℝ)) :
    finrank ℝ (LinearMap.range A.toLinearMap) ≤ m := by
  simpa only [finrank_euclideanSpace_fin] using A.toLinearMap.finrank_range_le

/-- Positive eta gives an actual eta-net of the radius-32eta ball in the
original supremum-norm range, with at most 65^m centers. Zero dimensions are
retained. No cover or cardinal estimate is supplied as a hypothesis. -/
theorem exists_range_ball_net {m Δ : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin Δ → ℝ))
    (η : ℝ) (hη : 0 < η) :
    ∃ C : Finset (LinearMap.range A.toLinearMap),
      (C.card : ℝ) ≤ (65 : ℝ) ^ m ∧
      (∀ c ∈ C, ‖c‖ ≤ 32 * η) ∧
      ∀ z : LinearMap.range A.toLinearMap, ‖z‖ ≤ 32 * η →
        ∃ c ∈ C, ‖z - c‖ ≤ η := by
  classical
  let W := LinearMap.range A.toLinearMap
  obtain ⟨U, hUcard, hUunit, hUnet⟩ := exists_unit_net_radius_inv32 (V := W)
  let t : ℝ := 32 * η
  have ht : 0 < t := by dsimp [t]; positivity
  let C : Finset W := U.image (fun z => t • z)
  have hcard : (C.card : ℝ) ≤ (65 : ℝ) ^ m := by
    have hImage : C.card ≤ U.card := Finset.card_image_le
    calc
      (C.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hImage
      _ ≤ (65 : ℝ) ^ finrank ℝ W := hUcard
      _ ≤ (65 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (range_finrank_le A)
  refine ⟨C, hcard, ?_, ?_⟩
  · intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    calc
      ‖t • u‖ = t * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (hUunit u hu) ht.le
      _ = 32 * η := by dsimp [t]; ring
  · intro z hz
    let x : W := t⁻¹ • z
    have hx : ‖x‖ ≤ 1 := by
      calc
        ‖x‖ = t⁻¹ * ‖z‖ := by
          dsimp [x]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
        _ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ht.le)
        _ = 1 := inv_mul_cancel₀ ht.ne'
    obtain ⟨u, hu, hnear⟩ := hUnet x hx
    have hback : t • x = z := by
      dsimp [x]
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    refine ⟨t • u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
    calc
      ‖z - t • u‖ = ‖t • (x - u)‖ := by rw [smul_sub, hback]
      _ = t * ‖x - u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ ≤ t * ((1 : ℝ) / 32) := mul_le_mul_of_nonneg_left hnear ht.le
      _ = η := by dsimp [t]; ring

end NumStability.HDP.Metric.RangeSupnormNet
