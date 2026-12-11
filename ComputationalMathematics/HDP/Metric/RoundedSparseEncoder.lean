import ComputationalMathematics.HDP.Metric.RoundedCodeSpace
import ComputationalMathematics.HDP.Metric.SparseVectorSignal

/-!
# Encoding actual distorted sparse inputs in the constructed finite code space

The input is a map on an actual finite canonical sparse-point realization,
with its genuine squared-distance inequalities. Nearby anchors are selected
from the constructed Euclidean net. Their actual range images are proved
bounded in the inherited supremum norm, so the constructed range nets supply
the data code. The literal threshold decoder recovers the ordered supports.

No encoder, decoder, source signal or cardinality profile is a hypothesis.
The full hard-family count, padding, ambient-dimension and scalar lower-bound
arguments remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace NumStability.HDP.Metric.RoundedSparseEncoder

open FloorSignalDecode SparseVectorSignal RoundedCodeSpace

/-- Decode the ordered support tuple from the actual dependent data alphabet. -/
def decodeCode {m Δ Q : ℕ} {η : ℝ} (hη : 0 < η)
    (c : CodeSpace m Δ Q η hη) : Fin Q → Finset (Fin Δ) :=
  fun i => decodedSupport η ((c.2 i).val.val)

/-- Actual squared-distortion data on the canonical finite source points
produce a code in the constructed finite code space whose explicit decoder
recovers every ordered support. -/
theorem exists_code_decoding_canonical_sparse
    {m Δ Q : ℕ} (η : ℝ) (hη : 0 < η) (hη32 : η ≤ 1 / 32)
    (S : Fin Q → Finset (Fin Δ)) (hcard : ∀ i, (S i).card = sparseSize η)
    (T : Finset (EuclideanSpace ℝ (Fin Δ)))
    (f : T → EuclideanSpace ℝ (Fin m))
    (hDist : ∀ p q : T,
      (1 - η) * ‖(p : EuclideanSpace ℝ (Fin Δ)) - (q : EuclideanSpace ℝ (Fin Δ))‖ ^ 2 ≤
        ‖f p - f q‖ ^ 2 ∧
      ‖f p - f q‖ ^ 2 ≤ (1 + η) *
        ‖(p : EuclideanSpace ℝ (Fin Δ)) - (q : EuclideanSpace ℝ (Fin Δ))‖ ^ 2)
    (b : T) (x : Fin Δ → T) (y : Fin Q → T)
    (hb : (b : EuclideanSpace ℝ (Fin Δ)) = 0)
    (hx : ∀ j, (x j : EuclideanSpace ℝ (Fin Δ)) = EuclideanSpace.single j 1)
    (hy : ∀ i, (y i : EuclideanSpace ℝ (Fin Δ)) = sparseVector (S i)) :
    ∃ c : CodeSpace m Δ Q η hη, decodeCode hη c = S := by
  classical
  have hη1 : η ≤ 1 := by linarith only [hη32]
  have hxunit (j : Fin Δ) :
      ‖(x j : EuclideanSpace ℝ (Fin Δ)) - (b : EuclideanSpace ℝ (Fin Δ))‖ = 1 := by
    rw [hx j, hb, sub_zero]
    simp only [PiLp.norm_single, norm_one]
  have hyunit (i : Fin Q) :
      ‖(y i : EuclideanSpace ℝ (Fin Δ)) - (b : EuclideanSpace ℝ (Fin Δ))‖ = 1 := by
    rw [hy i, hb, sub_zero]
    apply sparseVector_unit
    rw [hcard i]
    exact Nat.zero_lt_one.trans_le (sparseSize_floor_bounds η hη hη32).1
  have hAnchorNorm (j : Fin Δ) : ‖f (x j) - f b‖ ≤ 2 := by
    have h := (hDist (x j) b).2
    rw [hxunit j] at h
    nlinarith only [h, hη1, norm_nonneg (f (x j) - f b)]
  have hAnchorExists (j : Fin Δ) :
      ∃ a : anchorNet m η, ‖a.val - (f (x j) - f b)‖ ≤ η := by
    obtain ⟨a, ha, hnear⟩ :=
      (anchorNet_spec m η hη).2.2 (f (x j) - f b) (hAnchorNorm j)
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [norm_sub_rev]
    exact hnear
  choose a ha using hAnchorExists
  have hRounded (i : Fin Q) (j : Fin Δ) :
      |⟪(a j).val, f (y i) - f b⟫_ℝ -
        (if j ∈ S i then 1 / Real.sqrt (sparseSize η : ℝ) else 0)| ≤ 6 * η := by
    have h := RoundedAnchor.finiteMap_rounded_anchor_inner_error_le_six
      T f η hη.le hη1 hDist b (x j) (y i) (hxunit j) (hyunit i) (a j).val (ha j)
    simpa only [hx j, hy i, hb, sub_zero, single_inner_sparseVector, hcard i] using h
  have hCoordinateBound (i : Fin Q) (j : Fin Δ) :
      |⟪(a j).val, f (y i) - f b⟫_ℝ| ≤ 32 * η := by
    let s : ℝ := if j ∈ S i then 1 / Real.sqrt (sparseSize η : ℝ) else 0
    have hs0 : 0 ≤ s := by dsimp [s]; split_ifs <;> positivity
    have hs23 : s ≤ 23 * η := by
      dsimp [s]
      split_ifs
      · exact (sparseSize_signal_bounds η hη hη32).2.le
      · positivity
    have herr : |⟪(a j).val, f (y i) - f b⟫_ℝ - s| ≤ 6 * η := hRounded i j
    rcases abs_le.mp herr with ⟨hlo, hhi⟩
    apply abs_le.mpr
    constructor <;> linarith only [hlo, hhi, hs0, hs23, hη]
  let z (i : Fin Q) : LinearMap.range (anchorMatrix a).toLinearMap :=
    ⟨anchorMatrix a (f (y i) - f b), ⟨f (y i) - f b, rfl⟩⟩
  have hz (i : Fin Q) : ‖z i‖ ≤ 32 * η := by
    change ‖anchorMatrix a (f (y i) - f b)‖ ≤ 32 * η
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 32 * η)).mpr
    intro j
    simpa only [anchorMatrix_apply, Real.norm_eq_abs] using hCoordinateBound i j
  have hDataExists (i : Fin Q) :
      ∃ c : DataCode hη a, ‖z i - c.val‖ ≤ η := by
    obtain ⟨c, hc, hnear⟩ := (dataNet_spec hη a).2.2 (z i) (hz i)
    exact ⟨⟨c, hc⟩, hnear⟩
  choose c hc using hDataExists
  refine ⟨⟨a, c⟩, ?_⟩
  funext i
  change decodedSupport η ((c i).val.val) = S i
  apply finiteMap_canonical_sparse_decodedSupport_eq T f (S i) η hη hη32 (hcard i)
    hDist b (y i) x hb hx (hy i) (fun j => (a j).val) ha
  intro j
  have hnear : ‖(z i).val - (c i).val.val‖ ≤ η := hc i
  have hcoord :=
    (norm_le_pi_norm ((z i).val - (c i).val.val) j).trans hnear
  simpa only [Pi.sub_apply, Real.norm_eq_abs, z, anchorMatrix_apply, abs_sub_comm] using hcoord

end NumStability.HDP.Metric.RoundedSparseEncoder
