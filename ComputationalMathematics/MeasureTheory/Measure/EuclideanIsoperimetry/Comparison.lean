import ComputationalMathematics.MeasureTheory.Measure.EuclideanIsoperimetry.Compact
import ComputationalMathematics.MeasureTheory.Measure.EuclideanIsoperimetry.Outer

/-!
# Unconditional outer-volume Euclidean ball comparison

Every positive Euclidean dimension has the compact comparison via an actual orthonormal frame. The outer reduction compares arbitrary finite-outer-volume sets, including unbounded and nonmeasurable sets. A single empty-or-positive-ball comparator is chosen before every positive radius.
-/

noncomputable section

namespace NumStability.MeasureTheory.EuclideanIsoperimetry
open _root_.MeasureTheory Metric Set Filter Module
open scoped Topology ENNReal InnerProductSpace
open NumStability.HDP.Metric
open NumStability.Geometry.Sphere.Stereographic
open NumStability.MeasureTheory.EuclideanIsoperimetry



set_option backward.isDefEq.respectTransparency false in
/-- The actual linear isometry transports every original neighborhood witness,
without requiring the set to be measurable or closed. -/
theorem frame_preimage_neighborhood {m n : ℕ}
    (p : EuclideanSpace ℝ (Fin m))
    (b : OrthonormalBasis (Fin n) ℝ (ℝ ∙ p)ᗮ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    closedRadiusNeighborhood (b.repr ⁻¹' K) t =
      b.repr ⁻¹' NumStability.HDP.Metric.closedRadiusNeighborhood K t := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨b.repr y, hy, ?_⟩
    calc
      dist (b.repr x) (b.repr y) = dist (b.repr x) (b.repr y) := rfl
      _ = dist x y := b.repr.isometry.dist_eq x y
      _ ≤ t := hxy
  · rintro ⟨a, ha, hxa⟩
    refine ⟨b.repr.symm a, ?_, ?_⟩
    · change b.repr (b.repr.symm a) ∈ K
      simpa only [LinearIsometryEquiv.apply_symm_apply] using ha
    · calc
        dist x (b.repr.symm a) = dist (b.repr x) (b.repr (b.repr.symm a)) :=
          (b.repr.isometry.dist_eq x (b.repr.symm a)).symm
        _ = dist (b.repr x) a := by rw [LinearIsometryEquiv.apply_symm_apply]
        _ ≤ t := hxa

set_option backward.isDefEq.respectTransparency false in
/-- Every ordinary Euclidean dimension n>=1 now has the UNCONDITIONAL compact
strict-ball comparison consumed by the existing outer-measure reduction. -/
theorem compactComparison_all_dimensions {n : ℕ} (hn : 1 ≤ n) :
    NumStability.MeasureTheory.EuclideanIsoperimetry.CompactComparison n := by
  let p : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hp : ‖p‖ = 1 := by simp [p]
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
  let : BorelSpace (ℝ ∙ p)ᗮ := ⟨rfl⟩
  let b := canonicalFrame n p hp
  let e : Fin (n + 1) ≃ Unit ⊕ Fin n := Fintype.equivOfCardEq (by simp [Nat.add_comm])
  let c : OrthonormalBasis (Unit ⊕ Fin n) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).reindex e
  have hm := actual_frame_measurePreserving p b
  intro K hK s hs hstrict t ht
  let L : Set (ℝ ∙ p)ᗮ := b.repr ⁻¹' K
  have hL : IsCompact L := b.repr.toHomeomorph.isCompact_preimage.mpr hK
  have hmass : perpendicularVolume p L = volume K :=
    hm.measure_preimage hK.measurableSet.nullMeasurableSet
  have hstrictL : perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) s) <
      perpendicularVolume p L := by
    rw [perpendicular_ball_mass p b s, hmass]
    exact hstrict
  have hc := compact_strict_ball_comparison p (Nat.succ_pos n) hp b c hn
    L hL s hs hstrictL t ht
  rw [perpendicular_ball_mass p b (s + t)] at hc
  have hNt : MeasurableSet (NumStability.HDP.Metric.closedRadiusNeighborhood K t) := by
    rw [closedRadiusNeighborhood_eq_cthickening_of_isCompact hK ht.le]
    exact isClosed_cthickening.measurableSet
  have hN := hm.measure_preimage hNt.nullMeasurableSet
  have hpre : closedRadiusNeighborhood L t =
      b.repr ⁻¹' NumStability.HDP.Metric.closedRadiusNeighborhood K t :=
    frame_preimage_neighborhood p b K t
  rw [hpre, hN] at hc
  exact hc

/-- The existing outer-set theorem now has its actual compact premise proved.
ANY fixed equal-volume positive ball is compared at every positive radius. -/
theorem arbitrary_equal_volume_ball_all_dimensions {n : ℕ} (hn : 1 ≤ n)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hfinite : volume A ≠ ∞)
    (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hbase : volume (closedBall z r) = volume A) :
    ∀ t : ℝ, 0 < t →
      volume (NumStability.HDP.Metric.closedRadiusNeighborhood (closedBall z r) t) ≤
        volume (NumStability.HDP.Metric.closedRadiusNeighborhood A t) := by
  exact NumStability.MeasureTheory.EuclideanIsoperimetry.arbitrary_equal_volume_closedBall hn
    (compactComparison_all_dimensions hn) A hfinite z hr hbase

/-- The actual empty-or-positive-closed-ball witness is fixed BEFORE every
positive radius. Only finite outer volume is assumed on arbitrary A. -/
theorem exists_fixed_ball_or_empty_outer_comparator {n : ℕ} (hn : 1 ≤ n)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hfinite : volume A ≠ ∞) :
    ∃ B : Set (EuclideanSpace ℝ (Fin n)),
      (B = ∅ ∨ ∃ r : ℝ, 0 < r ∧ B = closedBall 0 r) ∧ MeasurableSet B ∧
      volume B = volume A ∧ ∀ t : ℝ, 0 < t →
        volume (closedRadiusNeighborhood B t) ≤ volume (closedRadiusNeighborhood A t) := by
  by_cases hzero : volume A = 0
  · refine ⟨∅, Or.inl rfl, MeasurableSet.empty, ?_, ?_⟩
    · simpa only [measure_empty] using hzero.symm
    · intro t ht
      simpa only [dist_eq_norm] using
        NumStability.MeasureTheory.EuclideanIsoperimetry.empty_comparator n A t
  · obtain ⟨r, hr, hball⟩ :=
      NumStability.MeasureTheory.EuclideanBall.exists_positive_radius_equal_outer_volume hn A hzero hfinite
    refine ⟨closedBall 0 r, Or.inr ⟨r, hr, rfl⟩, isClosed_closedBall.measurableSet, hball, ?_⟩
    intro t ht
    simpa only [dist_eq_norm] using
      arbitrary_equal_volume_ball_all_dimensions hn A hfinite 0 hr hball t ht

end NumStability.MeasureTheory.EuclideanIsoperimetry
