import ComputationalMathematics.HDP.Metric.Lipschitz.Linear
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Optimal real Lipschitz constants in finite Euclidean spaces

Inner-product functionals and rectangular matrix actions have their expected
least nonnegative real constants in every dimension. A finite-basis estimate
also bounds every algebraic seminorm, and hence every algebraic norm, without
assuming continuity or an existing Lipschitz bound.
-/
noncomputable section
open scoped NNReal RealInnerProductSpace BigOperators
namespace NumStability.HDP.Metric.LipschitzConstants

/-- The real inner-product functional on the given Euclidean space. -/
def linearFunctional {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := inner ℝ x θ

theorem linearFunctional_eq_innerSL {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    linearFunctional θ = (innerSL ℝ θ : EuclideanSpace ℝ (Fin n) → ℝ) := by
  funext x
  change inner ℝ x θ = inner ℝ θ x
  exact (real_inner_comm x θ).symm

/-- Every Euclidean dimension, including zero, has optimal constant equal to ‖θ‖. -/
theorem linearFunctional_optimal (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    IsLeast (nonnegativeAdmissible (linearFunctional θ)) ‖θ‖ ∧
      sInf (nonnegativeAdmissible (linearFunctional θ)) = ‖θ‖ := by
  rw [linearFunctional_eq_innerSL]
  have hnorm : ‖innerSL ℝ θ‖ = ‖θ‖ := by simp only [innerSL_apply_norm]
  constructor
  · simpa only [hnorm] using clm_isLeast_nonnegativeAdmissible (innerSL ℝ θ)
  · simpa only [hnorm] using clm_sInf_nonnegativeAdmissible (innerSL ℝ θ)

/-- The existing Euclidean matrix CLM acts by the ordinary coordinate product. -/
theorem matrix_apply_eq_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    NumStability.realMatrixContinuousLinearMap A x =
      WithLp.toLp 2 (Matrix.mulVec A (WithLp.ofLp x)) := rfl

/-- All rectangular shapes, including zero source or target dimension, use the
actual Euclidean CLM norm as their optimal real Lipschitz constant. -/
theorem matrix_optimal (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    IsLeast (nonnegativeAdmissible (NumStability.realMatrixContinuousLinearMap A))
        ‖NumStability.realMatrixContinuousLinearMap A‖ ∧
      sInf (nonnegativeAdmissible (NumStability.realMatrixContinuousLinearMap A)) =
        ‖NumStability.realMatrixContinuousLinearMap A‖ :=
  ⟨clm_isLeast_nonnegativeAdmissible _, clm_sInf_nonnegativeAdmissible _⟩

/-- An algebraic real norm on the given Euclidean vector space, represented
by its seminorm axioms and separation of zero. -/
structure EuclideanVectorNorm (n : ℕ) where
  /-- The underlying seminorm. -/
  toSeminorm : Seminorm ℝ (EuclideanSpace ℝ (Fin n))
  separates : ∀ x, toSeminorm x = 0 → x = 0

/-- Nonnegative real constants dominating a seminorm by the background norm. -/
def nonnegativeDominationBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) : Set ℝ := {L | 0 ≤ L ∧ ∀ x, p x ≤ L * ‖x‖}

private theorem seminorm_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (p : Seminorm ℝ E) (s : Finset ι) (v : ι → E) :
    p (∑ i ∈ s, v i) ≤ ∑ i ∈ s, p (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

/-- For a seminorm, nonnegative distance bounds are exactly nonnegative
pointwise domination bounds against the background norm. -/
theorem nonnegative_seminorm_sets_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) :
    nonnegativeAdmissible (p : E → ℝ) = nonnegativeDominationBounds p := by
  ext L
  constructor
  · rintro ⟨hL0, hL⟩
    refine ⟨hL0, ?_⟩
    intro x
    simpa only [dist_eq_norm, map_zero, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (apply_nonneg p x)] using hL x 0
  · rintro ⟨hL0, hL⟩
    refine ⟨hL0, ?_⟩
    intro x y
    calc
      dist (p x) (p y) = ‖p x - p y‖ := dist_eq_norm _ _
      _ ≤ p (x - y) := p.norm_sub_map_le_sub x y
      _ ≤ L * ‖x - y‖ := hL (x - y)
      _ = L * dist x y := by rw [dist_eq_norm]

/-- Finite basis expansion derives a global nonnegative dominating constant
for every algebraic seminorm; continuity and domination are consequences. -/
theorem euclidean_seminorm_domination_exists (n : ℕ)
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, p x ≤ C * ‖x‖ := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let C : ℝ := ∑ i : Fin n, p (b i)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => apply_nonneg p (b i)
  refine ⟨C, hC0, ?_⟩
  intro x
  have hrepr : (∑ i : Fin n, x i • b i) = x := by
    simpa only [EuclideanSpace.basisFun_repr] using! b.sum_repr x
  calc
    p x = p (∑ i : Fin n, x i • b i) := by rw [hrepr]
    _ ≤ ∑ i : Fin n, p (x i • b i) := seminorm_sum_le p Finset.univ _
    _ = ∑ i : Fin n, |x i| * p (b i) := by
      simp only [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, ‖x‖ * p (b i) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (apply_nonneg p (b i))
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    _ = C * ‖x‖ := by
      rw [← Finset.mul_sum]
      exact mul_comm _ _

/-- Every finite-dimensional algebraic seminorm has a nonempty real
nonnegative Lipschitz set. -/
theorem euclidean_seminorm_nonnegativeAdmissible_nonempty (n : ℕ)
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    (nonnegativeAdmissible (p : EuclideanSpace ℝ (Fin n) → ℝ)).Nonempty := by
  obtain ⟨C, hC0, hC⟩ := euclidean_seminorm_domination_exists n p
  rw [nonnegative_seminorm_sets_eq p]
  exact ⟨C, hC0, hC⟩

/-- The nonnegative domination and metric Lipschitz problems have the same
attained least real value in every finite dimension. -/
theorem euclidean_seminorm_optimal (n : ℕ)
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ L : ℝ,
      IsLeast (nonnegativeDominationBounds p) L ∧
      IsLeast (nonnegativeAdmissible (p : EuclideanSpace ℝ (Fin n) → ℝ)) L ∧
      sInf (nonnegativeAdmissible (p : EuclideanSpace ℝ (Fin n) → ℝ)) = L := by
  have hne := euclidean_seminorm_nonnegativeAdmissible_nonempty n p
  have hleast := isLeast_sInf_nonnegativeAdmissible (p : EuclideanSpace ℝ (Fin n) → ℝ) hne
  refine ⟨_, ?_, hleast, rfl⟩
  rw [← nonnegative_seminorm_sets_eq p]
  exact hleast

/-- Every algebraic norm is covered, including on the zero-dimensional space. -/
theorem euclidean_norm_optimal (n : ℕ) (N : EuclideanVectorNorm n) :
    ∃ L : ℝ,
      IsLeast (nonnegativeDominationBounds N.toSeminorm) L ∧
      IsLeast (nonnegativeAdmissible (N.toSeminorm : EuclideanSpace ℝ (Fin n) → ℝ)) L ∧
      sInf (nonnegativeAdmissible (N.toSeminorm : EuclideanSpace ℝ (Fin n) → ℝ)) = L :=
  euclidean_seminorm_optimal n N.toSeminorm

end NumStability.HDP.Metric.LipschitzConstants
