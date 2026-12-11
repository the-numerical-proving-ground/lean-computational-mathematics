import ComputationalMathematics.HDP.Metric.DistortionPolarization

/-!
# Rounded anchors preserve the actual inner-product signal

The three squared-distortion inequalities and a nearby target anchor imply
the six-times-distortion inner-product error bound. The finite-set version
centers at an arbitrary basepoint and requires no ambient extension of the map.
This is a local estimate, not a dimension lower bound or an encoder hypothesis.
-/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace NumStability.HDP.Metric.RoundedAnchor

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Actual unit-vector squared distortion and an actual nearby anchor give
the rounded-anchor estimate used in the primary two-net argument. -/
theorem rounded_anchor_inner_error_le_six (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (x y : E) (u v a : F) (hxunit : ‖x‖ = 1) (hyunit : ‖y‖ = 1)
    (hx : (1 - η) * ‖x‖ ^ 2 ≤ ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ (1 + η) * ‖x‖ ^ 2)
    (hy : (1 - η) * ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ (1 + η) * ‖y‖ ^ 2)
    (hxy : (1 - η) * ‖x - y‖ ^ 2 ≤ ‖u - v‖ ^ 2 ∧
      ‖u - v‖ ^ 2 ≤ (1 + η) * ‖x - y‖ ^ 2)
    (ha : ‖a - u‖ ≤ η) :
    |⟪a, v⟫_ℝ - ⟪x, y⟫_ℝ| ≤ 6 * η := by
  have hv : ‖v‖ ≤ 2 := by
    have h := hy.2
    rw [hyunit] at h
    nlinarith only [h, hη1, norm_nonneg v]
  have hdist : ‖x - y‖ ≤ 2 := by
    calc
      ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ = 2 := by rw [hxunit, hyunit]; norm_num
  have hsum : ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 8 := by
    rw [hxunit, hyunit]
    nlinarith only [hdist, norm_nonneg (x - y)]
  have hbase : |⟪u, v⟫_ℝ - ⟪x, y⟫_ℝ| ≤ 4 * η := by
    calc
      _ ≤ (η / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖x - y‖ ^ 2) :=
        DistortionPolarization.inner_error_le_of_squared_distortion η hη x y u v hx hy hxy
      _ ≤ (η / 2) * 8 :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg hη (by norm_num))
      _ = 4 * η := by ring
  have hround : |⟪a, v⟫_ℝ - ⟪u, v⟫_ℝ| ≤ 2 * η := by
    calc
      _ = |⟪a - u, v⟫_ℝ| := by rw [inner_sub_left]
      _ ≤ ‖a - u‖ * ‖v‖ := abs_real_inner_le_norm (a - u) v
      _ ≤ η * 2 := mul_le_mul ha hv (norm_nonneg v) hη
      _ = 2 * η := mul_comm η 2
  calc
    _ = |(⟪a, v⟫_ℝ - ⟪u, v⟫_ℝ) + (⟪u, v⟫_ℝ - ⟪x, y⟫_ℝ)| := by
      congr 1
      ring
    _ ≤ |⟪a, v⟫_ℝ - ⟪u, v⟫_ℝ| + |⟪u, v⟫_ℝ - ⟪x, y⟫_ℝ| := abs_add_le _ _
    _ ≤ 2 * η + 4 * η := add_le_add hround hbase
    _ = 6 * η := by ring

/-- A rounded anchor for a map defined only on the actual finite set has the
same error at every basepoint whose two source displacements are unit vectors. -/
theorem finiteMap_rounded_anchor_inner_error_le_six (S : Finset E) (f : S → F)
    (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hDist : ∀ p q : S,
      (1 - η) * ‖(p : E) - (q : E)‖ ^ 2 ≤ ‖f p - f q‖ ^ 2 ∧
      ‖f p - f q‖ ^ 2 ≤ (1 + η) * ‖(p : E) - (q : E)‖ ^ 2)
    (b x y : S) (hxunit : ‖(x : E) - (b : E)‖ = 1)
    (hyunit : ‖(y : E) - (b : E)‖ = 1)
    (a : F) (ha : ‖a - (f x - f b)‖ ≤ η) :
    |⟪a, f y - f b⟫_ℝ - ⟪(x : E) - (b : E), (y : E) - (b : E)⟫_ℝ| ≤
      6 * η := by
  have hsource : ((x : E) - (b : E)) - ((y : E) - (b : E)) =
      (x : E) - (y : E) := by abel
  have htarget : (f x - f b) - (f y - f b) = f x - f y := by abel
  have hpairs :
      (1 - η) * ‖((x : E) - (b : E)) - ((y : E) - (b : E))‖ ^ 2 ≤
          ‖(f x - f b) - (f y - f b)‖ ^ 2 ∧
        ‖(f x - f b) - (f y - f b)‖ ^ 2 ≤
          (1 + η) * ‖((x : E) - (b : E)) - ((y : E) - (b : E))‖ ^ 2 := by
    simpa only [hsource, htarget] using hDist x y
  exact rounded_anchor_inner_error_le_six η hη hη1
    ((x : E) - (b : E)) ((y : E) - (b : E)) (f x - f b) (f y - f b) a
    hxunit hyunit (hDist x b) (hDist y b) hpairs ha

end NumStability.HDP.Metric.RoundedAnchor
