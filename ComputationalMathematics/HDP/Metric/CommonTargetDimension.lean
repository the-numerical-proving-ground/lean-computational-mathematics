import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic

/-!
# One maximal subthreshold target dimension and genuine zero padding

The coordinate-basis inclusion is an actual linear isometry between the
original Euclidean spaces. For B>0, M=ceil(B)-1 is below B and dominates every
natural target dimension below B. A fixed finite set nonembeddable in that
single M therefore forces the same lower bound B for every target dimension.
No hard set is chosen separately after each target dimension.
-/

noncomputable section
set_option autoImplicit false

namespace NumStability.HDP.Metric.CommonTargetDimension

/-- The actual coordinate-basis zero-padding linear map. -/
def zeroPaddingLinearMap {m M : ℕ} (h : m ≤ M) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
  (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ
    (fun i => EuclideanSpace.single (Fin.castLE h i) (1 : ℝ))

/-- Coordinate zero padding preserves the original Euclidean norm. -/
def zeroPadding {m M : ℕ} (h : m ≤ M) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin M) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have hb : Orthonormal ℝ b.toBasis := by
    simpa only [OrthonormalBasis.coe_toBasis] using b.orthonormal
  have ht : Orthonormal ℝ (zeroPaddingLinearMap h ∘ b.toBasis) := by
    have hsingle := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin M)).comp
      (Fin.castLE h) (Fin.castLE_injective h)
    simpa only [zeroPaddingLinearMap, b, Function.comp_def, Module.Basis.constr_basis] using hsingle
  exact (zeroPaddingLinearMap h).isometryOfOrthonormal hb ht

/-- The isometry sends each actual coordinate basis vector to its same
coordinate in the larger Euclidean space. -/
theorem zeroPadding_basis {m M : ℕ} (h : m ≤ M) (i : Fin m) :
    zeroPadding h (EuclideanSpace.basisFun (Fin m) ℝ i) =
      EuclideanSpace.single (Fin.castLE h i) (1 : ℝ) := by
  change zeroPaddingLinearMap h ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis i) = _
  exact (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr_basis ℝ _ i

/-- Arbitrary nonlinear finite-map images retain their exact differences'
norms after the actual linear zero-padding isometry. -/
theorem zeroPadding_norm_sub {m M : ℕ} (h : m ≤ M)
    (u v : EuclideanSpace ℝ (Fin m)) :
    ‖zeroPadding h u - zeroPadding h v‖ = ‖u - v‖ := by
  rw [← map_sub]
  exact (zeroPadding h).norm_map (u - v)

/-- The one target dimension used for all dimensions below a real threshold. -/
def maxSubthresholdDimension (B : ℝ) : ℕ := Nat.ceil B - 1

/-- A positive threshold has a greatest natural dimension strictly below it,
including the case 0<B<=1 where that dimension is zero. -/
theorem maxSubthresholdDimension_spec (B : ℝ) (hB : 0 < B) :
    (maxSubthresholdDimension B : ℝ) < B ∧
      ∀ m : ℕ, (m : ℝ) < B → m ≤ maxSubthresholdDimension B := by
  have hceil : 1 ≤ Nat.ceil B := Nat.one_le_ceil_iff.mpr hB
  have hM : maxSubthresholdDimension B < Nat.ceil B := by
    dsimp [maxSubthresholdDimension]
    exact Nat.sub_lt (Nat.zero_lt_one.trans_le hceil) Nat.zero_lt_one
  refine ⟨Nat.lt_ceil.mp hM, ?_⟩
  intro m hm
  have hmceil : m < Nat.ceil B := Nat.lt_ceil.mpr hm
  dsimp [maxSubthresholdDimension]
  omega

/-- One actual fixed finite obstruction at the maximal subthreshold target
dimension works before ALL target dimensions. The only map operation is
postcomposition with the genuine Euclidean zero-padding isometry. -/
theorem lower_bound_of_nonembedding_at_maxSubthresholdDimension
    {E : Type*} [NormedAddCommGroup E] (S : Finset E)
    (B : ℝ) (hB : 0 < B) (η : ℝ)
    (hNo : ∀ g : S → EuclideanSpace ℝ (Fin (maxSubthresholdDimension B)),
      ¬ (∀ p q : S,
        (1 - η) * ‖(p : E) - (q : E)‖ ^ 2 ≤ ‖g p - g q‖ ^ 2 ∧
        ‖g p - g q‖ ^ 2 ≤ (1 + η) * ‖(p : E) - (q : E)‖ ^ 2)) :
    ∀ m : ℕ, ∀ f : S → EuclideanSpace ℝ (Fin m),
      (∀ p q : S,
        (1 - η) * ‖(p : E) - (q : E)‖ ^ 2 ≤ ‖f p - f q‖ ^ 2 ∧
        ‖f p - f q‖ ^ 2 ≤ (1 + η) * ‖(p : E) - (q : E)‖ ^ 2) → B ≤ (m : ℝ) := by
  intro m f hf
  by_contra h
  have hm : (m : ℝ) < B := lt_of_not_ge h
  have hpad := (maxSubthresholdDimension_spec B hB).2 m hm
  let g : S → EuclideanSpace ℝ (Fin (maxSubthresholdDimension B)) :=
    fun p => zeroPadding hpad (f p)
  apply hNo g
  intro p q
  simpa only [g, zeroPadding_norm_sub] using hf p q

end NumStability.HDP.Metric.CommonTargetDimension
