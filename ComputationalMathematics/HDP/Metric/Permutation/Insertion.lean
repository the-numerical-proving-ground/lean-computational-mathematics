import ComputationalMathematics.HDP.Metric.Permutation.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.HasLaw

/-!
# Independent insertion coordinates for uniform permutations

Finite Fisher--Yates insertion choices are bijective with permutations. A single
changed choice affects at most three final positions, while their independent
uniform product maps to the actual uniform permutation law.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Equiv
open scoped BigOperators ENNReal
namespace NumStability.HDP.Metric.Permutation
open NumStability.HDP.Probability

/-- The j-th independent insertion choice has exactly j+1 possibilities. -/
abbrev Choices (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

/-- Add a new symbol by the actual Mathlib insertion equivalence. -/
def insertPerm {n : ℕ} (p : Fin (n + 1)) (e : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  Perm.decomposeFin.symm (p, e)

@[simp] lemma insertPerm_zero {n : ℕ} (p : Fin (n + 1)) (e : Perm (Fin n)) :
    insertPerm p e 0 = p := Perm.decomposeFin_symm_apply_zero p e
@[simp] lemma insertPerm_succ {n : ℕ} (p : Fin (n + 1)) (e : Perm (Fin n)) (i : Fin n) :
    insertPerm p e i.succ = swap 0 p (e i).succ :=
  Perm.decomposeFin_symm_apply_succ e p i

/-- The independent finite-choice product is bijective with all permutations,
including the empty permutation. This is recursive Fisher--Yates insertion. -/
def choicePermEquiv : (n : ℕ) → Choices n ≃ Perm (Fin n)
  | 0 => Equiv.ofUnique _ _
  | n + 1 =>
      (Fin.snocEquiv (fun i : Fin (n + 1) => Fin (i.val + 1))).symm |>.trans
        ((Equiv.prodCongr (Equiv.refl _) (choicePermEquiv n)).trans
          Perm.decomposeFin.symm)

@[simp] lemma choicePermEquiv_succ (n : ℕ) (x : Choices (n + 1)) :
    choicePermEquiv (n + 1) x =
      insertPerm (x (Fin.last n)) (choicePermEquiv n (fun i => x i.castSucc)) := rfl

/-- Reindexing positions by a bijection preserves their disagreement count. -/
lemma hamming_precomp_equiv {A B : Type*} [Fintype A] [DecidableEq B]
    (p q : A → B) (e : A ≃ A) :
    hammingDist (fun i => p (e i)) (fun i => q (e i)) = hammingDist p q := by
  classical
  simp only [hammingDist, Finset.card_filter]
  exact e.sum_comp (fun i => if p i ≠ q i then (1 : ℕ) else 0)

/-- A common insertion preserves exactly the number of differing old positions. -/
lemma insertPerm_hamming_same {n : ℕ} (p : Fin (n + 1)) (e d : Perm (Fin n)) :
    hammingDist (insertPerm p e) (insertPerm p d) = hammingDist e d := by
  classical
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp only [insertPerm_zero, ne_self_iff_false, ite_false, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  simp only [insertPerm_succ, (swap 0 p).injective.ne_iff]
  exact if_congr (Fin.succ_injective n).ne_iff rfl rfl

/-- With the old permutation fixed, changing its insertion choice changes at
most the three values 0,p,q. Reindexing by the common old permutation turns
this into the same bound on input positions. -/
lemma insertPerm_hamming_change {n : ℕ} (p q : Fin (n + 1)) (e : Perm (Fin n)) :
    hammingDist (insertPerm p e) (insertPerm q e) ≤ 3 := by
  classical
  have hform (r : Fin (n + 1)) (i : Fin (n + 1)) :
      insertPerm r e i = swap 0 r (insertPerm 0 e i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  have hfun (r : Fin (n + 1)) :
      (insertPerm r e : Fin (n + 1) → Fin (n + 1)) =
        fun i => swap 0 r (insertPerm 0 e i) := funext (hform r)
  rw [hfun p, hfun q, hamming_precomp_equiv _ _ (insertPerm 0 e)]
  change (Finset.univ.filter (fun i : Fin (n + 1) => swap 0 p i ≠ swap 0 q i)).card ≤ 3
  apply (Finset.card_le_card (t := {0, p, q}) ?_).trans Finset.card_le_three
  intro i hi
  by_contra hout
  have h0 : i ≠ 0 := by
    intro hi0
    exact hout (by simp [hi0])
  have hp : i ≠ p := by
    intro hip
    exact hout (by simp [hip])
  have hq : i ≠ q := by
    intro hiq
    exact hout (by simp [hiq])
  have hne := (Finset.mem_filter.mp hi).2
  exact hne (by simp [swap_apply_of_ne_of_ne h0 hp, swap_apply_of_ne_of_ne h0 hq])

/-- The key bounded-differences theorem: independent choice coordinates, not
permutation entries. Common subsequent insertions preserve the count. -/
theorem choicePermEquiv_coordinate_hamming :
    ∀ (n : ℕ) (i : Fin n) (x y : Choices n),
      (∀ j, j ≠ i → x j = y j) →
        hammingDist (choicePermEquiv n x) (choicePermEquiv n y) ≤ 3 := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
      intro i x y hxy
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have hlast : x (Fin.last n) = y (Fin.last n) :=
          hxy _ (Ne.symm (Fin.castSucc_ne_last j))
        rw [choicePermEquiv_succ, choicePermEquiv_succ, hlast]
        have hinner : ∀ k : Fin n, k ≠ j → x k.castSucc = y k.castSucc := by
          intro k hk
          exact hxy k.castSucc (fun h => hk (Fin.castSucc_injective n h))
        exact (insertPerm_hamming_same (n := n) (y (Fin.last n))
          (choicePermEquiv n (fun k => x k.castSucc))
          (choicePermEquiv n (fun k => y k.castSucc))).le.trans (ih j _ _ hinner)
      · have hinit : (fun j : Fin n => x j.castSucc) = fun j : Fin n => y j.castSucc := by
          funext j
          exact hxy _ (Fin.castSucc_ne_last j)
        rw [choicePermEquiv_succ, choicePermEquiv_succ, hinit]
        exact insertPerm_hamming_change _ _ _

/-- Independent uniform insertion-coordinate factors. -/
def choiceProductLaw (n : ℕ) : Measure (Choices n) :=
  Measure.pi (fun i : Fin n => FiniteUniform.law (Fin (i.val + 1)))
instance choiceProductLaw_probability (n : ℕ) : IsProbabilityMeasure (choiceProductLaw n) := by
  unfold choiceProductLaw
  infer_instance

/-- Independent uniform insertion coordinates are exactly uniform on the
finite choice carrier, by the generic dependent-product counting theorem. -/
lemma choiceProductLaw_eq_uniform (n : ℕ) :
    choiceProductLaw n = FiniteUniform.law (Choices n) :=
  FiniteUniform.product_law (fun i : Fin n => Fin (i.val + 1))

/-- The insertion bijection has exactly the uniform permutation law. -/
theorem choicePermEquiv_hasLaw (n : ℕ) :
    HasLaw (choicePermEquiv n) (uniformLaw n) (choiceProductLaw n) := by
  refine ⟨(measurable_of_finite _).aemeasurable, ?_⟩
  rw [choiceProductLaw_eq_uniform]
  exact FiniteUniform.map_law (choicePermEquiv n)

end NumStability.HDP.Metric.Permutation
