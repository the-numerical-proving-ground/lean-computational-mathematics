import ComputationalMathematics.HDP.Metric.FiniteJLPreembedding
import ComputationalMathematics.HDP.Metric.CanonicalSparseFamily
import ComputationalMathematics.HDP.Metric.ExactCardinalityObstruction
import ComputationalMathematics.HDP.Metric.CommonTargetDimension
import ComputationalMathematics.HDP.Metric.DistanceDistortionComposition

/-!
# Actual all-ambient geometry assembly with genuine JL pre-embeddings

The existing finite-set upper embedding handles smaller target dimensions;
the genuine coordinate isometry handles larger ones. An actual canonical
obstruction at error3eta is padded to exactly N points and pre-embedded with
ordinary error eta/4. The checked scalar composition theorem transports any
hypothetical eta-distortion map back to the forbidden3eta map.

The final count gap and quantitative pre-embedding dimension inequality are
explicit intermediate premises. They are not embedding, encoder or
concentration profiles. The full source lower bound is not asserted here.
-/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace NumStability.HDP.Metric.RoundedJLPreembeddingAssembly

open FiniteJLPreembedding CanonicalSparseFamily ExactCardinalityObstruction
  CommonTargetDimension FloorSignalDecode DistanceDistortionComposition

private theorem infinite_euclidean {D : ℕ} (hD : 0 < D) :
    Infinite (EuclideanSpace ℝ (Fin D)) := by
  let j : Fin D := ⟨0, hD⟩
  apply Infinite.of_injective (fun t : ℝ => EuclideanSpace.single j t)
  intro r s h
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin D) => v j) h
  simpa only [PiLp.single_eq_same] using hcoord

/-- Actual upper embeddings into every positive target dimension, using
exact coordinate padding when the target dimension exceeds the source. -/
theorem exists_finite_jl_preembedding_all_dimensions :
    ∃ K : ℝ, 0 < K ∧ ∀ D d : ℕ, 0 < D → 0 < d →
      ∀ S : Finset (EuclideanSpace ℝ (Fin D)), 2 ≤ S.card →
      ∀ ε : ℝ, 0 < ε →
        (K / ε ^ 2) * Real.log (S.card : ℝ) ≤ (d : ℝ) →
        ∃ g : S → EuclideanSpace ℝ (Fin d), ∀ p q : S,
          (1 - ε) * ‖(p : EuclideanSpace ℝ (Fin D)) - (q : EuclideanSpace ℝ (Fin D))‖ ≤
            ‖g p - g q‖ ∧
          ‖g p - g q‖ ≤ (1 + ε) *
            ‖(p : EuclideanSpace ℝ (Fin D)) - (q : EuclideanSpace ℝ (Fin D))‖ := by
  obtain ⟨K, hK, hJL⟩ := exists_finite_jl_preembedding
  refine ⟨K, hK, ?_⟩
  intro D d hD hd S hS ε hε hdim
  by_cases hdD : d ≤ D
  · exact hJL D d hD hd hdD S hS ε hε hdim
  · have hDd : D ≤ d := (le_of_not_ge hdD)
    refine ⟨fun p => zeroPadding hDd p.val, ?_⟩
    intro p q
    rw [zeroPadding_norm_sub]
    have hnonneg : 0 ≤ ε * ‖(p : EuclideanSpace ℝ (Fin D)) - (q : EuclideanSpace ℝ (Fin D))‖ :=
      mul_nonneg hε.le (norm_nonneg _)
    constructor <;> nlinarith only [hnonneg]

/-- With explicit scalar count and dimension premises, the actual geometric
construction yields exactly N distinct points in every positive ambient d,
before ALL target dimensions and arbitrary nonlinear maps. -/
theorem exists_exactN_hardset_of_preembedding_count_gap :
    ∃ K : ℝ, 0 < K ∧ ∀ N d Δ Q : ℕ,
      2 ≤ N → 0 < d → 0 < Δ → 1 + Δ + Q ≤ N →
      ∀ η : ℝ, 0 < η → η ≤ 1 / 96 →
      ∀ B : ℝ, 0 < B →
        (K / (η / 4) ^ 2) * Real.log (N : ℝ) ≤ (d : ℝ) →
        (1 + 4 / (3 * η)) ^ (maxSubthresholdDimension B * Δ) *
            (65 : ℝ) ^ (maxSubthresholdDimension B * Q) <
          ((Δ.choose (sparseSize (3 * η))) ^ Q : ℝ) →
        ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.card = N ∧
          ∀ m : ℕ, ∀ f : T → EuclideanSpace ℝ (Fin m),
            (∀ p q : T,
              (1 - η) * ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
                ‖f p - f q‖ ^ 2 ∧
              ‖f p - f q‖ ^ 2 ≤ (1 + η) *
                ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ^ 2) →
              B ≤ (m : ℝ) := by
  classical
  obtain ⟨K, hK, hJL⟩ := exists_finite_jl_preembedding_all_dimensions
  refine ⟨K, hK, ?_⟩
  intro N d Δ Q hN hd hΔ hsize η hη hη96 B hB hdim hCount
  have hηone : η ≤ 1 := by linarith only [hη96]
  have hβ : 0 < 3 * η := by positivity
  have hβ32 : 3 * η ≤ 1 / 32 := by linarith only [hη96]
  obtain ⟨S, hNo⟩ := exists_nonembeddable_canonical_family
    (maxSubthresholdDimension B) Δ Q (3 * η) hβ hβ32 hCount
  let P := canonicalPoints (fun i => (S i).val)
  have hPcard : P.card ≤ N := (canonicalPoints_card_le (fun i => (S i).val)).trans hsize
  let : Infinite (EuclideanSpace ℝ (Fin Δ)) := infinite_euclidean hΔ
  obtain ⟨U, _hPU, hUcard, hNoU⟩ :=
    exists_exact_card_nonembeddable_superset P N hPcard (3 * η) hNo
  let ε : ℝ := η / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεone : ε < 1 := by dsimp [ε]; linarith only [hη96]
  have hdimU : (K / ε ^ 2) * Real.log (U.card : ℝ) ≤ (d : ℝ) := by
    simpa only [ε, hUcard] using hdim
  obtain ⟨g, hg⟩ := hJL Δ d hΔ hd U (by simpa only [hUcard] using hN) ε hε hdimU
  have hgInjective := ordinary_preembedding_injective U g ε hεone (fun p q => (hg p q).1)
  let T : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image g
  have hTcard : T.card = N := by
    calc
      T.card = (Finset.univ : Finset U).card := Finset.card_image_of_injective _ hgInjective
      _ = U.card := by simp only [Finset.card_univ, Fintype.card_coe]
      _ = N := hUcard
  let inclusion : U → T := fun p => ⟨g p, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩
  have hFirstOrdinary : ∀ p q : U,
      (1 - ε) * dist (p : EuclideanSpace ℝ (Fin Δ)) (q : EuclideanSpace ℝ (Fin Δ)) ≤
        dist (g p) (g q) ∧
      dist (g p) (g q) ≤ (1 + ε) *
        dist (p : EuclideanSpace ℝ (Fin Δ)) (q : EuclideanSpace ℝ (Fin Δ)) := by
    simpa only [dist_eq_norm] using hg
  have hFirstSmall := squared_distance_bounds (fun p : U => p.val) g hε.le hFirstOrdinary
  have hδ : 2 * ε + ε ^ 2 ≤ η := by
    have hηsq : η ^ 2 ≤ η := by
      nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hηone)]
    dsimp [ε]
    nlinarith only [hηsq, hη.le]
  have hFirst : ∀ p q : U,
      (1 - η) * dist (p : EuclideanSpace ℝ (Fin Δ)) (q : EuclideanSpace ℝ (Fin Δ)) ^ 2 ≤
        dist (g p) (g q) ^ 2 ∧
      dist (g p) (g q) ^ 2 ≤ (1 + η) *
        dist (p : EuclideanSpace ℝ (Fin Δ)) (q : EuclideanSpace ℝ (Fin Δ)) ^ 2 := by
    intro p q
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (sq_nonneg _)).trans
        (hFirstSmall p q).1
    · exact (hFirstSmall p q).2.trans
        (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (sq_nonneg _))
  have hNoT : ∀ f : T → EuclideanSpace ℝ (Fin (maxSubthresholdDimension B)),
      ¬ (∀ p q : T,
        (1 - η) * ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
          ‖f p - f q‖ ^ 2 ∧
        ‖f p - f q‖ ^ 2 ≤ (1 + η) *
          ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
    intro f hf
    have hSecond : ∀ p q : U,
        (1 - η) * dist (g p) (g q) ^ 2 ≤ dist (f (inclusion p)) (f (inclusion q)) ^ 2 ∧
        dist (f (inclusion p)) (f (inclusion q)) ^ 2 ≤ (1 + η) * dist (g p) (g q) ^ 2 := by
      intro p q
      simpa only [inclusion, dist_eq_norm] using hf (inclusion p) (inclusion q)
    have hComposed := squared_distance_bounds_comp (fun p : U => p.val) g
      (fun p => f (inclusion p)) hη.le hηone hFirst hSecond
    apply hNoU (fun p => f (inclusion p))
    intro p q
    simpa only [dist_eq_norm] using hComposed p q
  exact ⟨T, hTcard, lower_bound_of_nonembedding_at_maxSubthresholdDimension T B hB η hNoT⟩

end NumStability.HDP.Metric.RoundedJLPreembeddingAssembly
