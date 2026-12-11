import ComputationalMathematics.HDP.Geometry.Grassmannian.CanonicalProbability
import ComputationalMathematics.HDP.Geometry.Grassmannian.JohnsonLindenstrauss
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Genuine finite-set JL pre-embeddings into the actual target dimension

The existing canonical random-subspace theorem has positive success
probability after an absolute enlargement of its dimension constant. A good
actual rank-d subspace is selected from its canonical intrinsic law. Its
orthonormal coordinates give a map into the original Euclidean space R^d,
with the same ordinary-distance inequalities. No embedding profile is assumed.

This is the upper-embedding interface for the small-ambient lower-bound
argument. Scalar distortion composition and the final lower-bound estimate
remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Metric.FiniteJLPreembedding

open NumStability.HDP.RealSubspace

/-- The Borel σ-algebra on the subspaces of `ℝ^D`. -/
local instance ambientMeasurable (D : ℕ) : MeasurableSpace (Subspace D) :=
  subspaceBorel D

/-- The relative Borel σ-algebra on the `d`-dimensional subspaces of `ℝ^D`. -/
local instance grassMeasurable (D d : ℕ) : MeasurableSpace (Grassmannian D d) :=
  grassmannBorel D d

/-- The already defined intrinsic canonical O-invariant law is an actual
uniform subspace realization under the identity observation. -/
theorem canonicalIntrinsic_uniform (D d : ℕ) (hdD : d ≤ D) :
    UniformRandomSubspace D d (CanonicalLaw.intrinsicLaw D d hdD)
      (id : Grassmannian D d → Grassmannian D d) := by
  apply (CanonicalLaw.uniform_iff_hasLaw D d hdD (CanonicalLaw.intrinsicLaw D d hdD) id).mpr
  refine ⟨measurable_id, ⟨measurable_id.aemeasurable, Measure.map_id⟩, ?_⟩
  exact ⟨(CanonicalLaw.measurableEmbedding_val D d).measurable.aemeasurable,
    CanonicalLaw.intrinsic_map_val D d hdD⟩

/-- Genuine orthonormal coordinates on the actual exact-rank subspace. -/
def rankCoordinates {D d : ℕ} (E : Grassmannian D d) :
    E.val ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((stdOrthonormalBasis ℝ E.val).reindex (finCongr E.property)).repr

/-- The actual scaled orthogonal projection, expressed in rank-d coordinates. -/
def projectionCoordinates {D d : ℕ} (E : Grassmannian D d)
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin d) :=
  rankCoordinates E (Real.sqrt ((D : ℝ) / (d : ℝ)) • E.val.orthogonalProjectionOnto x)

/-- Range coordinates preserve exactly the existing scaled-projection
distance; no substitute subspace norm or supplied coordinate isometry is used. -/
theorem projectionCoordinates_norm_sub {D d : ℕ} (E : Grassmannian D d)
    (x y : EuclideanSpace ℝ (Fin D)) :
    ‖projectionCoordinates E x - projectionCoordinates E y‖ =
      ‖scaledProjection D d E x - scaledProjection D d E y‖ := by
  dsimp only [projectionCoordinates]
  rw [← map_sub, (rankCoordinates E).norm_map]
  rfl

/-- A single absolute dimension constant produces actual finite-set ordinary
JL embeddings into R^d. Both the probability law and the good map are derived
from the existing canonical subspace theorem. -/
theorem exists_finite_jl_preembedding :
    ∃ K : ℝ, 0 < K ∧ ∀ (D d : ℕ), 0 < D → 0 < d → d ≤ D →
      ∀ S : Finset (EuclideanSpace ℝ (Fin D)), 2 ≤ S.card →
      ∀ ε : ℝ, 0 < ε →
        (K / ε ^ 2) * Real.log (S.card : ℝ) ≤ (d : ℝ) →
        ∃ g : S → EuclideanSpace ℝ (Fin d), ∀ p q : S,
          (1 - ε) * ‖(p : EuclideanSpace ℝ (Fin D)) - (q : EuclideanSpace ℝ (Fin D))‖ ≤
            ‖g p - g q‖ ∧
          ‖g p - g q‖ ≤ (1 + ε) *
            ‖(p : EuclideanSpace ℝ (Fin D)) - (q : EuclideanSpace ℝ (Fin D))‖ := by
  classical
  obtain ⟨C, c, hC, hc, hJL⟩ := johnsonLindenstrauss_of_uniformRandomSubspace
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := max C (2 / (c * Real.log 2))
  have hK : 0 < K := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro D d hD hd hdD S hS ε hε hdim
  have hlog : Real.log 2 ≤ Real.log (S.card : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hS)
  have hlog0 : 0 ≤ Real.log (S.card : ℝ) := hlog2.le.trans hlog
  have hdimC : (C / ε ^ 2) * Real.log (S.card : ℝ) ≤ (d : ℝ) := by
    apply le_trans _ hdim
    apply mul_le_mul_of_nonneg_right _ hlog0
    exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg ε)
  have hdimMul : K * Real.log (S.card : ℝ) ≤ (d : ℝ) * ε ^ 2 := by
    calc
      K * Real.log (S.card : ℝ) = ((K / ε ^ 2) * ε ^ 2) * Real.log (S.card : ℝ) := by
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hε.ne')]
      _ = ((K / ε ^ 2) * Real.log (S.card : ℝ)) * ε ^ 2 := by ring
      _ ≤ (d : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right hdim (sq_nonneg ε)
  have hKnum : 2 ≤ K * (c * Real.log 2) :=
    (div_le_iff₀ (mul_pos hc hlog2)).mp (le_max_right _ _)
  have hexponent : 2 ≤ c * ε ^ 2 * (d : ℝ) := by
    calc
      2 ≤ K * (c * Real.log 2) := hKnum
      _ = c * (K * Real.log 2) := by ring
      _ ≤ c * (K * Real.log (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hK.le) hc.le
      _ ≤ c * ((d : ℝ) * ε ^ 2) := mul_le_mul_of_nonneg_left hdimMul hc.le
      _ = c * ε ^ 2 * (d : ℝ) := by ring
  have hexp2 : 2 < Real.exp (2 : ℝ) := by
    have h := Real.add_one_le_exp (2 : ℝ)
    linarith only [h]
  have hsmall : 2 * Real.exp (- (2 : ℝ)) < 1 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos (2 : ℝ)), one_mul]
    exact hexp2
  have hbad : 2 * Real.exp (-(c * ε ^ 2 * (d : ℝ))) < 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hexponent]))
      (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hsmall
  let P := CanonicalLaw.intrinsicLaw D d hdD
  let G : Set (Grassmannian D d) := {E | ∀ x ∈ S, ∀ y ∈ S,
    (1 - ε) * ‖x - y‖ ≤ ‖scaledProjection D d E x - scaledProjection D d E y‖ ∧
    ‖scaledProjection D d E x - scaledProjection D d E y‖ ≤ (1 + ε) * ‖x - y‖}
  have hSpos : 0 < S.card := lt_of_lt_of_le (by norm_num : 0 < 2) hS
  have hprob := hJL D S.card hD hSpos S rfl ε hε d hd hdD hdimC
    (Grassmannian D d) P id (canonicalIntrinsic_uniform D d hdD)
  change 1 - 2 * Real.exp (-(c * ε ^ 2 * (d : ℝ))) ≤ P.real G at hprob
  have hGpos : 0 < P.real G := (sub_pos.mpr hbad).trans_le hprob
  have hGne : P G ≠ 0 := by
    intro hz
    have hzReal : P.real G = 0 := by
      change (P G).toReal = 0
      simp only [hz, ENNReal.toReal_zero]
    linarith only [hGpos, hzReal]
  obtain ⟨E, hE⟩ := nonempty_of_measure_ne_zero hGne
  refine ⟨fun p => projectionCoordinates E p.val, ?_⟩
  intro p q
  simpa only [projectionCoordinates_norm_sub] using hE p.val p.property q.val q.property

/-- A genuine ordinary-distance pre-embedding with epsilon<1 is injective
on its actual finite source domain, so exact distinct cardinality survives. -/
theorem ordinary_preembedding_injective
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (S : Finset E) (g : S → F) (ε : ℝ) (hε1 : ε < 1)
    (hLower : ∀ p q : S, (1 - ε) * ‖(p : E) - (q : E)‖ ≤ ‖g p - g q‖) :
    Function.Injective g := by
  intro p q hpq
  have h := hLower p q
  rw [hpq, sub_self, norm_zero] at h
  have hn : ‖(p : E) - (q : E)‖ = 0 := by
    nlinarith only [h, hε1, norm_nonneg ((p : E) - (q : E))]
  apply Subtype.ext
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end NumStability.HDP.Metric.FiniteJLPreembedding
