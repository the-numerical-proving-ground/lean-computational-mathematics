import ComputationalMathematics.HDP.Geometry.Grassmannian.RankOneProjective
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Observables on rank-one subspaces

A unit-sphere observable factors through its actual unoriented line exactly
when it is antipodally even. Coordinates give genuine 1-Lipschitz obstructions
to descent. The literal rank-one projection formula gives operator-norm
continuity and coarse Lipschitz comparisons in both directions: the line map
is 2-Lipschitz, and even K-Lipschitz observables descend with constant 2*K.

The Grassmannian metric is the existing norm of the projection difference.
-/
noncomputable section
open scoped InnerProductSpace
namespace NumStability.HDP.RealSubspace.RankOneProjective
open NumStability.HDP.RealSubspace

lemma toLine_antipode (n : ℕ) (u : UnitSphere n) :
    toLine n (antipode u) = toLine n u :=
  (toLine_eq_iff_antipodal n (antipode u) u).mpr (Or.inr rfl)

/-- A function on actual unit vectors descends to actual unoriented lines exactly when even. -/
theorem factorsThroughLine_iff_even {α : Type*} (n : ℕ) (f : UnitSphere n → α) :
    (∃ g : Grassmannian n 1 → α, ∀ u, g (toLine n u) = f u) ↔
      ∀ u, f (antipode u) = f u := by
  constructor
  · rintro ⟨g, hg⟩ u
    rw [← hg (antipode u), ← hg u, toLine_antipode]
  · intro heven
    let pick (E : Grassmannian n 1) : UnitSphere n :=
      Classical.choose (toLine_surjective n E)
    have hpick (E : Grassmannian n 1) : toLine n (pick E) = E :=
      Classical.choose_spec (toLine_surjective n E)
    refine ⟨fun E => f (pick E), ?_⟩
    intro u
    rcases (toLine_eq_iff_antipodal n (pick (toLine n u)) u).mp
      (hpick (toLine n u)) with h | h
    · simp only [h]
    · simpa only [h] using heven u

/-- A literal Euclidean coordinate restricted to the unit sphere. -/
def coordinate (n : ℕ) (i : Fin n) (u : UnitSphere n) : ℝ := u.val i

/-- Coordinate evaluation is 1-Lipschitz for the actual induced Euclidean chordal metric. -/
theorem coordinate_lipschitz (n : ℕ) (i : Fin n) :
    LipschitzWith 1 (coordinate n i) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [coordinate, NNReal.coe_one, one_mul] using!
    PiLp.dist_apply_le u.val v.val i

/-- An actual coordinate unit vector; no probability or concentration premise. -/
def positivePole (n : ℕ) (i : Fin n) : UnitSphere n :=
  ⟨EuclideanSpace.single i 1, by simp⟩

/-- Every existing coordinate changes sign between an actual pole and its antipode. -/
theorem coordinate_not_even (n : ℕ) (i : Fin n) :
    ¬ ∀ u, coordinate n i (antipode u) = coordinate n i u := by
  intro h
  have hi := h (positivePole n i)
  norm_num [coordinate, positivePole, antipode] at hi

/-- Thus a literal 1-Lipschitz coordinate does not factor through the line map. -/
theorem coordinate_does_not_factor (n : ℕ) (i : Fin n) :
    ¬ ∃ g : Grassmannian n 1 → ℝ,
      ∀ u, g (toLine n u) = coordinate n i u := by
  rw [factorsThroughLine_iff_even]
  exact coordinate_not_even n i

/-- A genuine n=1 Lipschitz obstruction to descent, with the actual unit sphere. -/
theorem exists_lipschitz_nonfactoring_dimensionOne :
    ∃ f : UnitSphere 1 → ℝ, LipschitzWith 1 f ∧
      ¬ ∃ g : Grassmannian 1 1 → ℝ, ∀ u, g (toLine 1 u) = f u := by
  exact ⟨coordinate 1 0, coordinate_lipschitz 1 0, coordinate_does_not_factor 1 0⟩

/-- The line represented by a unit vector is its literal one-generator span. -/
theorem toLine_val_eq_span (n : ℕ) (u : UnitSphere n) :
    (toLine n u).val = ℝ ∙ u.val := by
  rfl

/-- Formula for the actual orthogonal projection onto the actual line. -/
theorem projection_toLine_apply (n : ℕ) (u : UnitSphere n) (x : Euclidean n) :
    projectionOperator n (toLine n u).val x = inner ℝ u.val x • u.val := by
  rw [toLine_val_eq_span]
  exact Submodule.starProjection_unit_singleton ℝ u.property x

/-- The operator-valued rank-one formula, retaining the existing operator norm. -/
theorem projection_toLine_operator (n : ℕ) (u : UnitSphere n) :
    projectionOperator n (toLine n u).val = (innerSL ℝ u.val).smulRight u.val := by
  apply ContinuousLinearMap.ext
  intro x
  exact projection_toLine_apply n u x

/-- Operator-norm continuity of the actual projection observation. -/
theorem continuous_projection_toLine (n : ℕ) :
    Continuous (fun u : UnitSphere n => projectionOperator n (toLine n u).val) := by
  simp_rw [projection_toLine_operator]
  change Continuous (fun u : UnitSphere n =>
    ContinuousLinearMap.smulRightL ℝ (Euclidean n) (Euclidean n) (innerSL ℝ u.val) u.val)
  fun_prop

end NumStability.HDP.RealSubspace.RankOneProjective
end



/-! Quantitative comparisons for the actual projection metric. -/
noncomputable section
open scoped InnerProductSpace
namespace NumStability.HDP.RealSubspace.RankOneProjective
open NumStability.HDP.RealSubspace
/-- The projection operator-norm metric on the one-dimensional subspaces of `ℝⁿ`. -/
local instance (n : ℕ) : MetricSpace (Grassmannian n 1) :=
  ProjectionMetric.grassmannMetric n 1

/-- Rank-one difference expansion in the actual continuous linear operators. -/
theorem projection_difference_expansion (n : ℕ) (u v : UnitSphere n) :
    projectionOperator n (toLine n u).val - projectionOperator n (toLine n v).val =
      (innerSL ℝ u.val).smulRight (u.val-v.val) +
        (innerSL ℝ (u.val-v.val)).smulRight v.val := by
  rw [projection_toLine_operator, projection_toLine_operator]
  apply ContinuousLinearMap.ext
  intro x
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_left,
    sub_smul, smul_sub]
  abel

/-- Coarse forward comparison, using the actual Euclidean operator norm. -/
theorem projectionDistance_toLine_le_two_norm_sub (n : ℕ) (u v : UnitSphere n) :
    projectionDistance n (toLine n u).val (toLine n v).val ≤
      2 * ‖u.val-v.val‖ := by
  unfold projectionDistance
  rw [projection_difference_expansion]
  calc
    ‖(innerSL ℝ u.val).smulRight (u.val-v.val) +
        (innerSL ℝ (u.val-v.val)).smulRight v.val‖ ≤
      ‖(innerSL ℝ u.val).smulRight (u.val-v.val)‖ +
        ‖(innerSL ℝ (u.val-v.val)).smulRight v.val‖ := norm_add_le _ _
    _ = 2 * ‖u.val-v.val‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
        innerSL_apply_norm, innerSL_apply_norm, u.property, v.property]
      ring

/-- The literal line map is 2-Lipschitz into the actual projection metric. -/
theorem toLine_lipschitz (n : ℕ) : LipschitzWith 2 (toLine n) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [ProjectionMetric.grassmannMetric_dist]
  change projectionDistance n (toLine n u).val (toLine n v).val ≤
    (2 : ℝ) * ‖u.val-v.val‖
  exact projectionDistance_toLine_le_two_norm_sub n u v

/-- After a nonnegative inner-product sign choice, the chord is bounded by twice
literal projection distance. Reverse triangle avoids any metric replacement. -/
theorem dist_le_two_projectionDistance_of_inner_nonneg (n : ℕ) (u v : UnitSphere n)
    (ha : 0 ≤ inner ℝ v.val u.val) :
    dist u v ≤ 2 * projectionDistance n (toLine n u).val (toLine n v).val := by
  let a : ℝ := inner ℝ v.val u.val
  let D := projectionOperator n (toLine n u).val - projectionOperator n (toLine n v).val
  have ha' : 0 ≤ a := ha
  have hDu : D u.val = u.val-a • v.val := by
    dsimp [D, a]
    rw [sub_apply, projection_toLine_apply, projection_toLine_apply,
      real_inner_self_eq_norm_sq, u.property]
    norm_num
  have hOp : ‖u.val-a • v.val‖ ≤ ‖D‖ := by
    have h := D.le_opNorm u.val
    rw [hDu, u.property, mul_one] at h
    exact h
  have hAbs : |a-1| ≤ ‖u.val-a • v.val‖ := by
    have h := abs_norm_sub_norm_le u.val (a • v.val)
    rw [u.property, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha', v.property,
      mul_one, abs_sub_comm] at h
    exact h
  have hRest : ‖a • v.val-v.val‖ = |a-1| := by
    have hid : a • v.val-v.val = (a-1) • v.val := by module
    rw [hid, norm_smul, Real.norm_eq_abs, v.property, mul_one]
  change ‖u.val-v.val‖ ≤ 2 * ‖D‖
  calc
    ‖u.val-v.val‖ = ‖(u.val-a • v.val)+(a • v.val-v.val)‖ := by
      congr 1
      abel
    _ ≤ ‖u.val-a • v.val‖ + ‖a • v.val-v.val‖ := norm_add_le _ _
    _ ≤ 2 * ‖u.val-a • v.val‖ := by rw [hRest]; linarith
    _ ≤ 2 * ‖D‖ := mul_le_mul_of_nonneg_left hOp (by norm_num)

/-- For every pair, one actual sign of the second representative has a controlled chord. -/
theorem signed_dist_le_two_projectionDistance (n : ℕ) (u v : UnitSphere n) :
    dist u v ≤ 2 * projectionDistance n (toLine n u).val (toLine n v).val ∨
      dist u (antipode v) ≤
        2 * projectionDistance n (toLine n u).val (toLine n v).val := by
  rcases le_total (0 : ℝ) (inner ℝ v.val u.val) with hp | hm
  · exact Or.inl (dist_le_two_projectionDistance_of_inner_nonneg n u v hp)
  · right
    have hp : 0 ≤ inner ℝ (antipode v).val u.val := by
      change 0 ≤ inner ℝ (-v.val) u.val
      rw [inner_neg_left]
      linarith
    have h := dist_le_two_projectionDistance_of_inner_nonneg n u (antipode v) hp
    simpa only [toLine_antipode] using h

/-- Every Lipschitz observable on actual unoriented lines pulls back with factor2. -/
theorem lipschitz_pullback_toLine {β : Type*} [PseudoMetricSpace β]
    (n : ℕ) (K : NNReal) (g : Grassmannian n 1 → β) (hg : LipschitzWith K g) :
    LipschitzWith (2*K) (fun u => g (toLine n u)) := by
  simpa only [mul_comm] using! hg.comp (toLine_lipschitz n)

/-- Every antipodally even Lipschitz sphere observable descends with factor2. -/
theorem even_lipschitz_descends {β : Type*} [PseudoMetricSpace β]
    (n : ℕ) (K : NNReal) (f : UnitSphere n → β) (hf : LipschitzWith K f)
    (heven : ∀ u, f (antipode u) = f u) :
    ∃ g : Grassmannian n 1 → β,
      (∀ u, g (toLine n u) = f u) ∧ LipschitzWith (2*K) g := by
  obtain ⟨g, hg⟩ := (factorsThroughLine_iff_even n f).mpr heven
  refine ⟨g, hg, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro E F
  obtain ⟨u, rfl⟩ := toLine_surjective n E
  obtain ⟨v, rfl⟩ := toLine_surjective n F
  rw [hg u, hg v, ProjectionMetric.grassmannMetric_dist]
  change dist (f u) (f v) ≤
    ((2 : ℝ)*(K : ℝ)) * projectionDistance n (toLine n u).val (toLine n v).val
  rcases signed_dist_le_two_projectionDistance n u v with h | h
  · calc
      dist (f u) (f v) ≤ (K : ℝ) * dist u v := hf.dist_le_mul u v
      _ ≤ (K : ℝ) * (2 * projectionDistance n (toLine n u).val (toLine n v).val) :=
        mul_le_mul_of_nonneg_left h K.coe_nonneg
      _ = (2*(K : ℝ)) * projectionDistance n (toLine n u).val (toLine n v).val := by ring
  · calc
      dist (f u) (f v) = dist (f u) (f (antipode v)) := by rw [heven v]
      _ ≤ (K : ℝ) * dist u (antipode v) := hf.dist_le_mul u (antipode v)
      _ ≤ (K : ℝ) * (2 * projectionDistance n (toLine n u).val (toLine n v).val) :=
        mul_le_mul_of_nonneg_left h K.coe_nonneg
      _ = (2*(K : ℝ)) * projectionDistance n (toLine n u).val (toLine n v).val := by ring

end NumStability.HDP.RealSubspace.RankOneProjective
end
