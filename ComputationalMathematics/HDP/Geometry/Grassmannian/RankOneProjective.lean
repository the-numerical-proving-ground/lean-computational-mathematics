import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionMetric
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic

/-!
# Rank-one Grassmannians and antipodal unit vectors

A unit vector determines its actual unoriented rank-one subspace. Two unit
vectors determine the same subspace precisely when they agree up to sign.
Normalization and Mathlib's projectivization API identify the antipodal quotient
with `Grassmannian n 1`, uniformly for every natural dimension.

The projection lemmas use the existing orthogonal projection operator and its
operator-norm distance on subspaces.
-/
noncomputable section
namespace NumStability.HDP.RealSubspace.RankOneProjective
open NumStability.HDP.RealSubspace

/-- The unit vectors of `n`-dimensional Euclidean space. -/
abbrev UnitSphere (n : ℕ) := {u : Euclidean n // ‖u‖ = 1}

/-- The literal antipodal map on unit vectors. -/
def antipode {n : ℕ} (u : UnitSphere n) : UnitSphere n :=
  ⟨-u.val, by simpa only [norm_neg] using u.property⟩

lemma unit_ne_zero {n : ℕ} (u : UnitSphere n) : u.val ≠ 0 := by
  intro h
  have hu := u.property
  rw [h, norm_zero] at hu
  exact zero_ne_one hu

/-- The actual projective class of a unit vector. -/
def toProjective (n : ℕ) (u : UnitSphere n) : Projectivization ℝ (Euclidean n) :=
  Projectivization.mk ℝ u.val (unit_ne_zero u)

/-- Existing Mathlib projectivization corresponds to actual rank-one submodules. -/
def projectiveEquivGrassmannian (n : ℕ) :
    Projectivization ℝ (Euclidean n) ≃ Grassmannian n 1 :=
  Projectivization.equivSubmodule ℝ (Euclidean n)

/-- The actual unoriented line represented by a unit vector. -/
def toLine (n : ℕ) (u : UnitSphere n) : Grassmannian n 1 :=
  projectiveEquivGrassmannian n (toProjective n u)

/-- Unit-norm scalar multiples over the reals differ exactly by sign. -/
theorem toProjective_eq_iff_antipodal (n : ℕ) (u v : UnitSphere n) :
    toProjective n u = toProjective n v ↔ u = v ∨ u = antipode v := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ :=
      (Projectivization.mk_eq_mk_iff' ℝ u.val v.val (unit_ne_zero u) (unit_ne_zero v)).mp h
    have habs : |a| = 1 := by
      have hn := congrArg (fun x : Euclidean n => ‖x‖) ha
      simpa only [norm_smul, Real.norm_eq_abs, v.property, u.property, mul_one] using hn
    rcases le_total (0 : ℝ) a with hnonneg | hnonpos
    · have ha1 : a = 1 := by simpa only [abs_of_nonneg hnonneg] using habs
      left
      apply Subtype.ext
      simpa only [ha1, one_smul] using ha.symm
    · have ham1 : a = -1 := by
        rw [abs_of_nonpos hnonpos] at habs
        linarith
      right
      apply Subtype.ext
      change u.val = -v.val
      simpa only [ham1, neg_one_smul] using ha.symm
  · rintro (h | h)
    · subst u
      rfl
    · subst u
      apply (Projectivization.mk_eq_mk_iff' ℝ (antipode v).val v.val
        (unit_ne_zero (antipode v)) (unit_ne_zero v)).mpr
      exact ⟨-1, by simp [antipode]⟩

/-- Every actual projective point has a unit representative, by normalizing its nonzero representative. -/
theorem toProjective_surjective (n : ℕ) : Function.Surjective (toProjective n) := by
  intro p
  have hp : 0 < ‖p.rep‖ := norm_pos_iff.mpr p.rep_ne_zero
  let u : UnitSphere n := ⟨‖p.rep‖⁻¹ • p.rep, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'⟩
  refine ⟨u, ?_⟩
  calc
    toProjective n u = Projectivization.mk ℝ p.rep p.rep_ne_zero := by
      apply (Projectivization.mk_eq_mk_iff' ℝ u.val p.rep (unit_ne_zero u) p.rep_ne_zero).mpr
      exact ⟨‖p.rep‖⁻¹, rfl⟩
    _ = p := Projectivization.mk_rep p

/-- The line map has precisely the antipodal fibers. -/
theorem toLine_eq_iff_antipodal (n : ℕ) (u v : UnitSphere n) :
    toLine n u = toLine n v ↔ u = v ∨ u = antipode v := by
  change projectiveEquivGrassmannian n (toProjective n u) =
      projectiveEquivGrassmannian n (toProjective n v) ↔ _
  rw [(projectiveEquivGrassmannian n).injective.eq_iff]
  exact toProjective_eq_iff_antipodal n u v

/-- The line map is onto every actual rank-one subspace. -/
theorem toLine_surjective (n : ℕ) : Function.Surjective (toLine n) := by
  intro E
  obtain ⟨u, hu⟩ := toProjective_surjective n ((projectiveEquivGrassmannian n).symm E)
  refine ⟨u, ?_⟩
  change projectiveEquivGrassmannian n (toProjective n u) = E
  rw [hu, (projectiveEquivGrassmannian n).apply_symm_apply]

/-- Kernel of the actual unit-vector class map; its next theorem gives the exact sign relation. -/
def antipodalSetoid (n : ℕ) : Setoid (UnitSphere n) := Setoid.ker (toProjective n)

/-- The quotient relation identifies exactly equal and antipodal unit vectors. -/
theorem antipodalSetoid_iff (n : ℕ) (u v : UnitSphere n) :
    (antipodalSetoid n).r u v ↔ u = v ∨ u = antipode v :=
  toProjective_eq_iff_antipodal n u v

/-- Actual unit vectors modulo exactly the antipodal relation. -/
abbrev AntipodalQuotient (n : ℕ) := Quotient (antipodalSetoid n)

/-- No chosen frame is data: normalization proves the quotient/projective equivalence. -/
def quotientEquivProjective (n : ℕ) :
    AntipodalQuotient n ≃ Projectivization ℝ (Euclidean n) :=
  Setoid.quotientKerEquivOfSurjective (toProjective n) (toProjective_surjective n)

/-- Unoriented rank-one Grassmannians correspond to antipodal classes, not to individual unit vectors. -/
def quotientEquivGrassmannian (n : ℕ) : AntipodalQuotient n ≃ Grassmannian n 1 :=
  (quotientEquivProjective n).trans (projectiveEquivGrassmannian n)

/-- The equivalence on a quotient class is the original actual line map. -/
lemma quotientEquivGrassmannian_mk (n : ℕ) (u : UnitSphere n) :
    quotientEquivGrassmannian n (Quotient.mk _ u) = toLine n u := rfl

/-- Existing actual orthogonal projections separate precisely those sign classes. -/
theorem projection_eq_iff_antipodal (n : ℕ) (u v : UnitSphere n) :
    projectionOperator n (toLine n u).val = projectionOperator n (toLine n v).val ↔
      u = v ∨ u = antipode v := by
  constructor
  · intro h
    have he : toLine n u = toLine n v :=
      Subtype.ext ((ProjectionMetric.projectionOperator_injective n) h)
    exact (toLine_eq_iff_antipodal n u v).mp he
  · intro h
    exact congrArg (fun E : Grassmannian n 1 => projectionOperator n E.val)
      ((toLine_eq_iff_antipodal n u v).mpr h)

/-- The selected operator-projection distance vanishes exactly on antipodal fibers. -/
theorem projection_distance_zero_iff_antipodal (n : ℕ) (u v : UnitSphere n) :
    projectionDistance n (toLine n u).val (toLine n v).val = 0 ↔
      u = v ∨ u = antipode v := by
  rw [projectionDistance, norm_eq_zero, sub_eq_zero]
  exact projection_eq_iff_antipodal n u v

end NumStability.HDP.RealSubspace.RankOneProjective
end
