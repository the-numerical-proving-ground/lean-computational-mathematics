import ComputationalMathematics.HDP.Metric.RangeSupnormNet
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Fintype.BigOperators

/-!
# Actual dependent finite code spaces for the two-net construction

The anchor alphabet is a chosen finite net of the actual Euclidean radius-two
ball. Each anchor code determines an actual linear map and its supremum-norm
range. An actual finite range net supplies that anchor code's data alphabet.
The resulting dependent finite code space has a quantitative cardinal bound.

No net, encoder, decoder or cardinality profile is assumed. Encoding actual
distorted sparse inputs and proving injectivity remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
open Set Module
open scoped BigOperators NNReal InnerProductSpace

namespace NumStability.HDP.Metric.RoundedCodeSpace

/-- The actual finite minimal cover of the Euclidean unit ball. -/
def unitCover (m : ℕ) (r : ℝ≥0) : Finset (EuclideanSpace ℝ (Fin m)) :=
  (Metric.finite_minimalCover (ε := r)
    (A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)).toFinset

private theorem unitCover_spec (m : ℕ) (r : ℝ≥0) (hr : 0 < r) :
    ((unitCover m r).card : ℝ) ≤ (2 / (r : ℝ) + 1) ^ m ∧
      (∀ z ∈ unitCover m r, ‖z‖ ≤ 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 →
        ∃ z ∈ unitCover m r, ‖x - z‖ ≤ (r : ℝ) := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 1
  have hcompact : IsCompact K := isCompact_closedBall 0 1
  obtain ⟨D, hDK, hDfinite, hDcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact (s := K) hr.ne' hcompact
  have hfinite : Metric.coveringNumber r K ≠ ⊤ :=
    ne_of_lt ((hDcover.coveringNumber_le_encard hDK).trans_lt hDfinite.encard_lt_top)
  let C := Metric.minimalCover r K
  have hCfinite : C.Finite := Metric.finite_minimalCover
  have hCcard : (unitCover m r).card = (Metric.coveringNumber r K).toNat := by
    have hcast : ((unitCover m r).card : ℕ∞) = Metric.coveringNumber r K := by
      calc
        ((unitCover m r).card : ℕ∞) = C.encard := by
          rw [← hCfinite.cast_ncard_eq]
          exact congrArg (fun n : ℕ => (n : ℕ∞))
            (Set.ncard_eq_toFinset_card C hCfinite).symm
        _ = Metric.coveringNumber r K := Metric.encard_minimalCover hfinite
    simpa only [ENat.toNat_natCast] using congrArg ENat.toNat hcast
  have hbound :=
    NumStability.HDP.Metric.coveringNumber_toNat_le_two_div_add_one_pow_of_compact_unit_subset
      K hcompact (show K ⊆ Metric.closedBall 0 1 from subset_rfl) hr
  refine ⟨?_, ?_, ?_⟩
  · rw [hCcard]
    simpa only [finrank_euclideanSpace_fin] using hbound
  · intro z hz
    have hzC : z ∈ C := by simpa only [unitCover, Set.Finite.mem_toFinset] using hz
    have hzK : z ∈ K := Metric.minimalCover_subset hzC
    simpa only [K, Metric.mem_closedBall, dist_zero_right] using hzK
  · intro x hx
    have hxK : x ∈ K := by
      simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
    have hcover := Metric.isCover_minimalCover hfinite
    have hu := (Metric.isCover_iff_subset_iUnion_closedBall.mp hcover) hxK
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hu
    obtain ⟨hzC, hxz⟩ := Set.mem_iUnion.mp hz
    refine ⟨z, ?_, ?_⟩
    · simpa only [unitCover, Set.Finite.mem_toFinset] using hzC
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using hxz

/-- Actual radius-two anchor alphabet at precision eta. -/
def anchorNet (m : ℕ) (η : ℝ) : Finset (EuclideanSpace ℝ (Fin m)) := by
  classical
  exact (unitCover m (Real.toNNReal (η / 2))).image (fun z => (2 : ℝ) • z)

/-- The anchor alphabet is constructed, with its actual volume bound and
covering property; no cover/cardinality assumption is supplied. -/
theorem anchorNet_spec (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ((anchorNet m η).card : ℝ) ≤ (1 + 4 / η) ^ m ∧
      (∀ a ∈ anchorNet m η, ‖a‖ ≤ 2) ∧
      ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ ≤ 2 →
        ∃ a ∈ anchorNet m η, ‖u - a‖ ≤ η := by
  classical
  let r : ℝ≥0 := Real.toNNReal (η / 2)
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hrReal : (r : ℝ) = η / 2 := Real.coe_toNNReal (η / 2) (by positivity)
  obtain ⟨hcard, hunit, hcover⟩ := unitCover_spec m r hr
  have hbase : 2 / (r : ℝ) + 1 = 1 + 4 / η := by
    rw [hrReal, div_div_eq_mul_div]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hImage : (anchorNet m η).card ≤ (unitCover m r).card := Finset.card_image_le
    calc
      ((anchorNet m η).card : ℝ) ≤ ((unitCover m r).card : ℝ) := by exact_mod_cast hImage
      _ ≤ (2 / (r : ℝ) + 1) ^ m := hcard
      _ = (1 + 4 / η) ^ m := congrArg (fun t : ℝ => t ^ m) hbase
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    calc
      ‖(2 : ℝ) • z‖ = 2 * ‖z‖ := by rw [norm_smul]; norm_num
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (hunit z hz) (by norm_num)
      _ = 2 := by norm_num
  · intro u hu
    let x := (1 / 2 : ℝ) • u
    have hx : ‖x‖ ≤ 1 := by
      dsimp [x]
      rw [norm_smul]
      norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [hu]
    obtain ⟨z, hz, hnear⟩ := hcover x hx
    have hback : (2 : ℝ) • x = u := by
      dsimp [x]
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    refine ⟨(2 : ℝ) • z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
    calc
      ‖u - (2 : ℝ) • z‖ = ‖(2 : ℝ) • (x - z)‖ := by rw [smul_sub, hback]
      _ = 2 * ‖x - z‖ := by rw [norm_smul]; norm_num
      _ ≤ 2 * (r : ℝ) := mul_le_mul_of_nonneg_left hnear (by norm_num)
      _ = η := by rw [hrReal]; ring

/-- A finite code for the rounded anchor rows. -/
abbrev AnchorCode (m Δ : ℕ) (η : ℝ) := Fin Δ → anchorNet m η

/-- The actual row-inner-product map determined by an anchor code. Its
codomain has the original Pi supremum norm. -/
def anchorMatrix {m Δ : ℕ} {η : ℝ} (a : AnchorCode m Δ η) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin Δ → ℝ) :=
  ContinuousLinearMap.pi (fun j => innerSL ℝ (a j).val)

@[simp] theorem anchorMatrix_apply {m Δ : ℕ} {η : ℝ}
    (a : AnchorCode m Δ η) (v : EuclideanSpace ℝ (Fin m)) (j : Fin Δ) :
    anchorMatrix a v j = ⟪(a j).val, v⟫_ℝ := by
  simp only [anchorMatrix, ContinuousLinearMap.pi_apply, innerSL_apply_apply]

/-- Each anchor code determines its own actual finite range net. -/
def dataNet {m Δ : ℕ} {η : ℝ} (hη : 0 < η) (a : AnchorCode m Δ η) :
    Finset (LinearMap.range (anchorMatrix a).toLinearMap) :=
  (RangeSupnormNet.exists_range_ball_net (anchorMatrix a) η hη).choose

/-- The actual dependent data alphabet has the proved cardinality and
covering properties in the inherited supremum-norm range. -/
theorem dataNet_spec {m Δ : ℕ} {η : ℝ} (hη : 0 < η) (a : AnchorCode m Δ η) :
    ((dataNet hη a).card : ℝ) ≤ (65 : ℝ) ^ m ∧
      (∀ c ∈ dataNet hη a, ‖c‖ ≤ 32 * η) ∧
      ∀ z : LinearMap.range (anchorMatrix a).toLinearMap, ‖z‖ ≤ 32 * η →
        ∃ c ∈ dataNet hη a, ‖z - c‖ ≤ η :=
  (RangeSupnormNet.exists_range_ball_net (anchorMatrix a) η hη).choose_spec

/-- The data alphabet is the actual finite set of range centers. -/
abbrev DataCode {m Δ : ℕ} {η : ℝ} (hη : 0 < η) (a : AnchorCode m Δ η) :=
  ↥(dataNet hη a)

/-- An actual finite dependent code space: the anchor code determines the
data alphabet, and Q labels retain the order of the encoded sparse vectors. -/
abbrev CodeSpace (m Δ Q : ℕ) (η : ℝ) (hη : 0 < η) :=
  Σ a : AnchorCode m Δ η, Fin Q → DataCode hη a

/-- Quantitative cardinality of the actual constructed dependent code type.
No encoder, injectivity or cardinality estimate is an input hypothesis. -/
theorem card_CodeSpace_le (m Δ Q : ℕ) (η : ℝ) (hη : 0 < η) :
    (Fintype.card (CodeSpace m Δ Q η hη) : ℝ) ≤
      (1 + 4 / η) ^ (m * Δ) * (65 : ℝ) ^ (m * Q) := by
  classical
  have hanchor := (anchorNet_spec m η hη).1
  calc
    (Fintype.card (CodeSpace m Δ Q η hη) : ℝ) =
        ∑ a : AnchorCode m Δ η, ((dataNet hη a).card : ℝ) ^ Q := by
      simp only [CodeSpace, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, Nat.cast_sum, Nat.cast_pow]
    _ ≤ ∑ _a : AnchorCode m Δ η, ((65 : ℝ) ^ m) ^ Q := by
      apply Finset.sum_le_sum
      intro a _
      exact pow_le_pow_left₀ (by positivity) (dataNet_spec hη a).1 Q
    _ = ((anchorNet m η).card : ℝ) ^ Δ * (65 : ℝ) ^ (m * Q) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, AnchorCode,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, ← pow_mul]
    _ ≤ ((1 + 4 / η) ^ m) ^ Δ * (65 : ℝ) ^ (m * Q) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hanchor Δ) (by positivity)
    _ = (1 + 4 / η) ^ (m * Δ) * (65 : ℝ) ^ (m * Q) :=
      congrArg (fun t : ℝ => t * (65 : ℝ) ^ (m * Q)) (pow_mul (1 + 4 / η) m Δ).symm

end NumStability.HDP.Metric.RoundedCodeSpace
