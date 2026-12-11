import ComputationalMathematics.HDP.Combinatorics.Hypercube.CentralReplacement
import ComputationalMathematics.HDP.Combinatorics.Hypercube.CompressionEnergy
import ComputationalMathematics.HDP.Metric.Hamming.IntegerNeighborhoods
import Mathlib.Tactic

/-!
# Vertex isoperimetry of simplicial prefixes in finite binary cubes

Coordinate compression, rank energy and the central replacement comparison
prove the cardinality bound at every integer radius in all natural dimensions.
The exact floor-rescaling theorem gives every nonnegative normalized real
radius in positive dimension. The minimizer is the fixed literal rank prefix;
there is no uniqueness or exact-ball-for-every-cardinality assertion.

Main results: `all_dimensions_integer_neighborhood_card_le` and
`initialSegment_isoperimetric`. No source-correspondence module is imported.
-/

noncomputable section
open scoped Classical BigOperators
namespace NumStability.HDP.Combinatorics.Hypercube
namespace Isoperimetry
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming.RadiusBridge
open Energy

/-- The simplicial linear order on binary words `BinaryWord n`. -/
local instance localOrder (n : ℕ) : LinearOrder (BinaryWord n) :=
  NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialLinearOrder n
/-- The partial order underlying the simplicial order on `BinaryWord n`. -/
local instance localPartialOrder (n : ℕ) : PartialOrder (BinaryWord n) :=
  (NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialLinearOrder n).toPartialOrder
/-- The preorder underlying the simplicial order on `BinaryWord n`. -/
local instance localPreorder (n : ℕ) : Preorder (BinaryWord n) :=
  (NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialLinearOrder n).toPreorder
/-- The relation `≤` of the simplicial order on `BinaryWord n`. -/
local instance localLE (n : ℕ) : LE (BinaryWord n) :=
  (NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialLinearOrder n).toLE
/-- The relation `<` of the simplicial order on `BinaryWord n`. -/
local instance localLT (n : ℕ) : LT (BinaryWord n) :=
  (NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialLinearOrder n).toLT

lemma eq_of_subset_card_eq {α : Type*} [Finite α] (S T : Set α)
    (hST : S ⊆ T) (hcard : Nat.card S = Nat.card T) : S = T :=
  Set.eq_of_subset_of_ncard_le hST (by
    simpa only [Nat.card_coe_set_eq] using hcard.symm.le)

lemma before_adjacent_eq_insert {α : Type*} [LinearOrder α] (b a : α)
    (hba : b < a) (hgap : ∀ z : α, b < z → z < a → False) :
    Set.Iio a = Set.Iio b ∪ {b} := by
  ext x
  simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro hxa
    rcases lt_trichotomy x b with hxb | hxb | hbx
    · exact Or.inl hxb
    · exact Or.inr hxb
    · exact False.elim (hgap x hbx hxa)
  · rintro (hxb | rfl)
    · exact hxb.trans hba
    · exact hba

lemma card_before_union_point {α : Type*} [Finite α] [LinearOrder α]
    (b a : α) (ha : ¬a < b) :
    Nat.card (Set.Iio b ∪ {a} : Set α) = Nat.card (Set.Iio b) + 1 := by
  simp only [Nat.card_coe_set_eq]
  rw [Set.union_singleton]
  exact Set.ncard_insert_of_notMem ha

lemma card_actual_predecessors {n : ℕ} (a : BinaryWord n) :
    Nat.card {x : BinaryWord n | simplicialLT x a} = simplicialRank a := by
  rw [Nat.card_eq_fintype_card]
  simp only [simplicialRank, Fintype.card_subtype, Set.mem_ofPred_eq]

lemma zero_dimension_prefix_eq (A : Set (BinaryWord 0)) :
    initialSegment 0 (Nat.card A) = A := by
  by_cases hA : A = ∅
  · subst A
    ext x
    simp [initialSegment]
  · have hnonempty : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hA
    obtain ⟨a, ha⟩ := hnonempty
    have hfull : A = Set.univ := by
      ext x
      constructor
      · intro _; trivial
      · intro _
        simpa only [Subsingleton.elim x a] using ha
    rw [hfull]
    have hcard : Nat.card (Set.univ : Set (BinaryWord 0)) = 1 := by simp
    rw [hcard]
    ext x
    change simplicialRank x < 1 ↔ True
    constructor
    · intro _; trivial
    · intro _
      simpa only [pow_zero] using
        NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialRank_lt_card x

lemma zero_dimension_neighborhood_card_le (A : Set (BinaryWord 0)) (r : ℕ) :
    Nat.card (integerNeighborhood (initialSegment 0 (Nat.card A)) r) ≤
      Nat.card (integerNeighborhood A r) := by
  rw [zero_dimension_prefix_eq]

theorem sectionInitial_neighborhood_card_le {n : ℕ} (hn : 0 < n)
    (B : Set (BinaryWord n)) (hB : SectionInitial B) (r : ℕ) :
    Nat.card (integerNeighborhood (initialSegment n (Nat.card B)) r) ≤
      Nat.card (integerNeighborhood B r) := by
  let I := initialSegment n (Nat.card B)
  have hsize : Nat.card B ≤ 2 ^ n := by
    rw [Nat.card_eq_fintype_card, ← card_binaryWord n]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hIcard : Nat.card I = Nat.card B := initialSegment_card_checked n _ hsize
  by_cases hBI : B = I
  · change Nat.card (integerNeighborhood I r) ≤ Nat.card (integerNeighborhood B r)
    rw [hBI]
  have hnotBI : ¬B ⊆ I := fun h => hBI (eq_of_subset_card_eq B I h hIcard.symm)
  have hnotIB : ¬I ⊆ B := fun h => hBI (eq_of_subset_card_eq I B h hIcard).symm
  obtain ⟨a, ha, haI⟩ := Set.not_subset.mp hnotBI
  obtain ⟨b, hbI, hb⟩ := Set.not_subset.mp hnotIB
  have hba : simplicialLT b a :=
    (rank_lt_iff b a).mp (lt_of_lt_of_le hbI (Nat.le_of_not_gt haI))
  have hInv : ∀ {x y : BinaryWord n}, x < y → x ∉ B → y ∈ B → y = complementWord x := by
    intro x y hxy hx hy
    exact sectionInitial_inversions_are_complements B hB ((relation_iff_lt x y).mpr hxy) hx hy
  obtain ⟨hcomp, hgap, hshape⟩ := exceptional_swap_of_inversion
    complementWord complementWord_injective B hInv ((relation_iff_lt b a).mp hba) hb ha
  have hbefore : Set.Iio a = Set.Iio b ∪ {b} :=
    before_adjacent_eq_insert b a ((relation_iff_lt b a).mp hba) hgap
  have hpred : {x : BinaryWord n | simplicialLT x a} = Set.Iio a := by
    ext x
    exact relation_iff_lt x a
  have hcardBa : Nat.card B = simplicialRank a := by
    calc
      Nat.card B = Nat.card (Set.Iio b) + 1 := by
        rw [hshape]
        exact card_before_union_point b a
          (not_lt_of_gt ((relation_iff_lt b a).mp hba))
      _ = Nat.card (Set.Iio a) := by
        rw [hbefore]
        exact (card_before_union_point b b (lt_irrefl b)).symm
      _ = simplicialRank a := by rw [← hpred]; exact card_actual_predecessors a
  have hIpred : I = {x : BinaryWord n | simplicialLT x a} := by
    ext x
    change simplicialRank x < Nat.card B ↔ simplicialLT x a
    rw [hcardBa]
    exact rank_lt_iff x a
  have hreplace : (({x : BinaryWord n | simplicialLT x a} \ {b}) ∪ {a}) = B := by
    rw [hpred, hbefore, hshape]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Iio]
    constructor
    · rintro (⟨hxb | hxb, hne⟩ | hxa)
      · exact Or.inl hxb
      · exact False.elim (hne hxb)
      · exact Or.inr hxa
    · rintro (hxb | hxa)
      · exact Or.inl ⟨Or.inl hxb, ne_of_lt hxb⟩
      · exact Or.inr hxa
  by_cases hr : r = 0
  · subst r
    rw [integerNeighborhood_zero, integerNeighborhood_zero]
    exact hIcard.le
  · have hk : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hgapRel : ∀ z : BinaryWord n, ¬(simplicialLT b z ∧ simplicialLT z a) := by
      intro z hz
      exact hgap z ((relation_iff_lt b z).mp hz.1) ((relation_iff_lt z a).mp hz.2)
    have hopp : ∀ i : Fin n, b i ≠ a i := by
      intro i heq
      exact hb (hB i b a heq hba ha)
    have hsum : weight b + weight a = n := by
      rw [hcomp, weight_complementWord]
      have hle := weight_le_dimension b
      omega
    have hsub := NumStability.HDP.Combinatorics.Hypercube.CentralGap.adjacent_opposite_prefix_neighborhood_subset_swap
      hn b a hba hgapRel hopp hsum r hk
    have hsubRaw : integerNeighborhood {x : BinaryWord n | simplicialLT x a} r ⊆
        integerNeighborhood (({x : BinaryWord n | simplicialLT x a} \ {b}) ∪ {a}) r := hsub
    have hsub' : integerNeighborhood I r ⊆ integerNeighborhood B r := by
      rw [hIpred]
      simpa only [hreplace] using hsubRaw
    simpa only [Nat.card_coe_set_eq] using! Set.ncard_mono hsub'

theorem all_dimensions_integer_neighborhood_card_le (n : ℕ)
    (A : Set (BinaryWord n)) (r : ℕ) :
    Nat.card (integerNeighborhood (initialSegment n (Nat.card A)) r) ≤
      Nat.card (integerNeighborhood A r) := by
  induction n generalizing r with
  | zero => exact zero_dimension_neighborhood_card_le A r
  | succ n ih =>
    have hClosure (m k : ℕ) : ∃ q : ℕ,
        integerNeighborhood (initialSegment n m) k = initialSegment n q :=
      NumStability.HDP.Combinatorics.Hypercube.PrefixNeighborhood.integerNeighborhood_initialSegment_eq_prefix n m k
    obtain ⟨B, hcard, hN, hInitial⟩ :=
      exists_sectionInitial_comparison (fun S k => ih S k) hClosure A
    have hB := sectionInitial_neighborhood_card_le (by omega) B hInitial r
    rw [hcard] at hB
    exact hB.trans (hN r)

theorem initialSegment_isoperimetric :
    ∀ (n : ℕ), 0 < n → ∀ (m : ℕ), m ≤ 2 ^ n →
    Nat.card (initialSegment n m) = m ∧
      ∀ (A : Set (BinaryWord n)), Nat.card A = m →
        ∀ (r : ℝ), 0 ≤ r →
          Nat.card (NumStability.HDP.Metric.Hamming.closedNeighborhood (initialSegment n m) r) ≤
            Nat.card (NumStability.HDP.Metric.Hamming.closedNeighborhood A r) := by
  intro n hn m hm
  refine ⟨NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.initialSegment_natCard n m hm, ?_⟩
  intro A hA r hr
  apply cardinal_comparison_all_real_of_all_integer hn _ A ?_ r hr
  intro k
  have h := all_dimensions_integer_neighborhood_card_le n A k
  simpa only [hA] using h

end Isoperimetry
end NumStability.HDP.Combinatorics.Hypercube

end
