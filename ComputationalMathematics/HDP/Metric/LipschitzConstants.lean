import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Real admissible Lipschitz constants

Unrestricted and nonnegative real constants give the same Lipschitz maps and
agree on nontrivial metric domains. The nonnegative admissible set has an
attained least element whenever it is nonempty, and is the nonnegative half-line
on empty or singleton domains. All optimal constants remain real infima.
-/
noncomputable section
open scoped NNReal
namespace NumStability.HDP.Metric.LipschitzConstants

universe u v
variable {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]

/-- All real constants satisfying the global metric Lipschitz bound. -/
def realAdmissible (f : α → β) : Set ℝ :=
  {L | ∀ x y, dist (f x) (f y) ≤ L * dist x y}

/-- All nonnegative real constants satisfying the global metric Lipschitz bound. -/
def nonnegativeAdmissible (f : α → β) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ x y, dist (f x) (f y) ≤ L * dist x y}

/-- Nonnegative admissibility is exactly the existing LipschitzWith condition,
with the same real constant and its explicit nonnegativity proof. -/
theorem mem_nonnegativeAdmissible_iff_lipschitzWith (f : α → β) (L : ℝ) (hL : 0 ≤ L) :
    L ∈ nonnegativeAdmissible f ↔ LipschitzWith ⟨L, hL⟩ f := by
  rw [lipschitzWith_iff_dist_le_mul]
  exact ⟨fun h => h.2, fun h => ⟨hL, h⟩⟩

/-- Truncating a possibly negative witness upward to max L 0 preserves the
metric bound. This does not define or truncate any optimal infimum. -/
theorem max_mem_nonnegativeAdmissible {f : α → β} {L : ℝ}
    (hL : L ∈ realAdmissible f) : max L 0 ∈ nonnegativeAdmissible f := by
  refine ⟨le_max_right L 0, ?_⟩
  intro x y
  exact (hL x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) dist_nonneg)

/-- Both admissible sets are nonempty for exactly the same functions. -/
theorem realAdmissible_nonempty_iff (f : α → β) :
    (realAdmissible f).Nonempty ↔ (nonnegativeAdmissible f).Nonempty := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨max L 0, max_mem_nonnegativeAdmissible hL⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, hL.2⟩

/-- Nonemptiness is equivalent to the usual existence of a finite LipschitzWith
constant; no normed-vector-space structure is assumed on either metric space. -/
theorem nonnegativeAdmissible_nonempty_iff_lipschitzWith (f : α → β) :
    (nonnegativeAdmissible f).Nonempty ↔ ∃ K : ℝ≥0, LipschitzWith K f := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨⟨L, hL.1⟩, LipschitzWith.of_dist_le_mul hL.2⟩
  · rintro ⟨K, hK⟩
    exact ⟨(K : ℝ), K.property, hK.dist_le_mul⟩

/-- A metric domain with two distinct points forces every real admissible
constant to be nonnegative, even if the function itself is constant. -/
theorem realAdmissible_nonneg [Nontrivial α] {f : α → β} {L : ℝ}
    (hL : L ∈ realAdmissible f) : 0 ≤ L := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hb := hL x y
  by_contra hneg
  have hm : L * dist x y < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hd
  linarith [dist_nonneg (x := f x) (y := f y)]

/-- On a nontrivial metric domain, the unrestricted and nonnegative real
admissible sets are equal. -/
theorem realAdmissible_eq_nonnegativeAdmissible [Nontrivial α] (f : α → β) :
    realAdmissible f = nonnegativeAdmissible f := by
  apply Set.Subset.antisymm
  · intro L hL
    exact ⟨realAdmissible_nonneg hL, hL⟩
  · intro L hL
    exact hL.2

/-- Empty and singleton domains make every unrestricted real constant admissible. -/
theorem realAdmissible_eq_univ [Subsingleton α] (f : α → β) :
    realAdmissible f = Set.univ := by
  ext L
  simp only [realAdmissible, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro x y
  have hxy : x = y := Subsingleton.elim x y
  subst y
  simp

/-- On an empty or singleton domain the nonnegative admissible constants are
exactly [0,infinity), including the endpoint zero. -/
theorem nonnegativeAdmissible_eq_Ici [Subsingleton α] (f : α → β) :
    nonnegativeAdmissible f = Set.Ici 0 := by
  ext L
  change (0 ≤ L ∧ ∀ x y, dist (f x) (f y) ≤ L * dist x y) ↔ 0 ≤ L
  refine ⟨fun h => h.1, fun hL => ⟨hL, ?_⟩⟩
  intro x y
  have hxy : x = y := Subsingleton.elim x y
  subst y
  simp

/-- The nonnegative admissible set has real infimum zero on every
empty or singleton domain. -/
theorem sInf_nonnegativeAdmissible_subsingleton [Subsingleton α] (f : α → β) :
    sInf (nonnegativeAdmissible f) = 0 := by
  rw [nonnegativeAdmissible_eq_Ici]
  exact csInf_Ici

/-- The unrestricted singleton/empty-domain set has no lower bound in the reals. -/
theorem realAdmissible_not_bddBelow [Subsingleton α] (f : α → β) :
    ¬ BddBelow (realAdmissible f) := by
  rw [realAdmissible_eq_univ]
  exact not_bddBelow_univ

/-- In particular there is no real greatest lower bound for that original set. -/
theorem realAdmissible_no_real_glb [Subsingleton α] (f : α → β) :
    ¬ ∃ L : ℝ, IsGLB (realAdmissible f) L := by
  rintro ⟨L, hL⟩
  exact realAdmissible_not_bddBelow f ⟨L, hL.1⟩

/-- The nonnegative set always has the genuine real lower bound zero. -/
theorem nonnegativeAdmissible_bddBelow (f : α → β) :
    BddBelow (nonnegativeAdmissible f) := ⟨0, fun _ hL => hL.1⟩

/-- The nonnegative set is upward closed. -/
theorem nonnegativeAdmissible_mono {f : α → β} {L M : ℝ}
    (hL : L ∈ nonnegativeAdmissible f) (hLM : L ≤ M) :
    M ∈ nonnegativeAdmissible f := by
  refine ⟨hL.1.trans hLM, ?_⟩
  intro x y
  exact (hL.2 x y).trans (mul_le_mul_of_nonneg_right hLM dist_nonneg)

/-- Once the admissible set is nonempty, its real infimum is nonnegative. -/
theorem sInf_nonnegativeAdmissible_nonneg (f : α → β)
    (hne : (nonnegativeAdmissible f).Nonempty) :
    0 ≤ sInf (nonnegativeAdmissible f) :=
  le_csInf hne (fun _ hL => hL.1)

/-- In any metric domain/codomain, a nonempty nonnegative admissible set attains
its literal real infimum. The pointwise proof uses ratios only for distinct
points, hence never divides by zero. -/
theorem sInf_mem_nonnegativeAdmissible (f : α → β)
    (hne : (nonnegativeAdmissible f).Nonempty) :
    sInf (nonnegativeAdmissible f) ∈ nonnegativeAdmissible f := by
  refine ⟨sInf_nonnegativeAdmissible_nonneg f hne, ?_⟩
  intro x y
  by_cases hxy : x = y
  · subst y
    simp
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    have hq : dist (f x) (f y) / dist x y ≤ sInf (nonnegativeAdmissible f) := by
      apply le_csInf hne
      intro L hL
      exact (div_le_iff₀ hd).2 (hL.2 x y)
    exact (div_le_iff₀ hd).1 hq

/-- The infimum is no larger than every admissible constant. -/
theorem sInf_nonnegativeAdmissible_le {f : α → β} {L : ℝ}
    (hL : L ∈ nonnegativeAdmissible f) :
    sInf (nonnegativeAdmissible f) ≤ L :=
  csInf_le (nonnegativeAdmissible_bddBelow f) hL

/-- Nonempty admissible sets have an actual least element. -/
theorem isLeast_sInf_nonnegativeAdmissible (f : α → β)
    (hne : (nonnegativeAdmissible f).Nonempty) :
    IsLeast (nonnegativeAdmissible f) (sInf (nonnegativeAdmissible f)) :=
  ⟨sInf_mem_nonnegativeAdmissible f hne, fun _ hL => sInf_nonnegativeAdmissible_le hL⟩

/-- The entire nonempty admissible set is determined by its attained optimum. -/
theorem mem_nonnegativeAdmissible_iff_sInf_le (f : α → β)
    (hne : (nonnegativeAdmissible f).Nonempty) (L : ℝ) :
    L ∈ nonnegativeAdmissible f ↔ sInf (nonnegativeAdmissible f) ≤ L := by
  exact ⟨sInf_nonnegativeAdmissible_le,
    nonnegativeAdmissible_mono (sInf_mem_nonnegativeAdmissible f hne)⟩

/-- A nonempty admissible set is precisely the closed upper ray at its least element. -/
theorem nonnegativeAdmissible_eq_Ici_sInf (f : α → β)
    (hne : (nonnegativeAdmissible f).Nonempty) :
    nonnegativeAdmissible f = Set.Ici (sInf (nonnegativeAdmissible f)) := by
  ext L
  exact mem_nonnegativeAdmissible_iff_sInf_le f hne L

/-- The optimal constant gives the existing LipschitzWith predicate with no
new norm or gauge definition. -/
theorem lipschitzWith_sInf_nonnegativeAdmissible (f : α → β)
    (hne : (nonnegativeAdmissible f).Nonempty) :
    LipschitzWith ⟨sInf (nonnegativeAdmissible f),
      sInf_nonnegativeAdmissible_nonneg f hne⟩ f :=
  (mem_nonnegativeAdmissible_iff_lipschitzWith f _ _).mp
    (sInf_mem_nonnegativeAdmissible f hne)

end NumStability.HDP.Metric.LipschitzConstants
