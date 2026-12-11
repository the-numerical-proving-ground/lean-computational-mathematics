import ComputationalMathematics.HDP.Combinatorics.FiniteSubsetNeighborhoods
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Simplicial finite-subset families and one-step neighborhoods

Membership-one-before-zero lexical layers have initial upper shadows. Combining
weight layers with that lexical order shows that the actual witnessed one-step
neighborhood of a simplicial initial family is again initial.

Main results: `upShadow_layerLexInitial`, `oneStep_simplicialInitial`.
-/

noncomputable section
open scoped Classical BigOperators
namespace NumStability.Combinatorics.SetFamily.Lexicographic

/-- `s` precedes `t` lexicographically: the least element at which their memberships differ
belongs to `s` and not to `t`. -/
def SetLexEarlier {α : Type*} [LinearOrder α] (s t : Finset α) : Prop :=
  ∃ j, j ∈ s ∧ j ∉ t ∧ ∀ i, i < j → (i ∈ s ↔ i ∈ t)

/-- `F` consists of sets of cardinality `r` and contains every `r`-set that is
`SetLexEarlier` than one of its members. -/
def LayerLexInitial {α : Type*} [LinearOrder α]
    (F : Finset (Finset α)) (r : ℕ) : Prop :=
  (∀ s ∈ F, s.card = r) ∧
    ∀ s ∈ F, ∀ t : Finset α, t.card = r → SetLexEarlier t s → t ∈ F

theorem lex_subset_transfer {α : Type*} [LinearOrder α]
    (A X Y : Finset α) (hAX : A ⊆ X) (hYX : SetLexEarlier Y X)
    (hsize : A.card ≤ Y.card) :
    ∃ C : Finset α, C ⊆ Y ∧ C.card = A.card ∧ (C = A ∨ SetLexEarlier C A) := by
  classical
  by_cases hAY : A ⊆ Y
  · exact ⟨A, hAY, rfl, Or.inl rfl⟩
  rcases hYX with ⟨j, hjY, hjX, hbefore⟩
  obtain ⟨a, haA, haY⟩ := Finset.not_subset.mp hAY
  let L := A.filter (fun i => i < j)
  have haL : a ∉ L := by
    intro h
    have hlt : a < j := (Finset.mem_filter.mp h).2
    exact haY ((hbefore a hlt).2 (hAX haA))
  have hLerase : L ⊆ A.erase a := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hi).1⟩
    intro heq
    subst i
    exact haL hi
  have hLcard : L.card ≤ A.card - 1 := by
    simpa only [Finset.card_erase_of_mem haA] using Finset.card_le_card hLerase
  have hjL : j ∉ L := by
    intro h
    exact (lt_irrefl j) (Finset.mem_filter.mp h).2
  have hBcard : (insert j L).card ≤ A.card := by
    rw [Finset.card_insert_of_notMem hjL]
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨a, haA⟩
    omega
  have hBY : insert j L ⊆ Y := by
    intro i hi
    rcases Finset.mem_insert.mp hi with heq | hi
    · simpa only [heq] using hjY
    · exact (hbefore i (Finset.mem_filter.mp hi).2).2
        (hAX (Finset.mem_filter.mp hi).1)
  obtain ⟨C, hBC, hCY, hCcard⟩ :=
    Finset.exists_subsuperset_card_eq hBY hBcard hsize
  have hjC : j ∈ C := hBC (Finset.mem_insert_self _ _)
  have hjA : j ∉ A := fun hj => hjX (hAX hj)
  let D := C \ A
  have hD : D.Nonempty := ⟨j, Finset.mem_sdiff.mpr ⟨hjC, hjA⟩⟩
  let l := D.min' hD
  have hl : l ∈ C ∧ l ∉ A := Finset.mem_sdiff.mp (Finset.min'_mem D hD)
  have hlj : l ≤ j := Finset.min'_le D j (Finset.mem_sdiff.mpr ⟨hjC, hjA⟩)
  refine ⟨C, hCY, hCcard, Or.inr ⟨l, hl.1, hl.2, ?_⟩⟩
  intro i hil
  constructor
  · intro hiC
    by_contra hiA
    have hli : l ≤ i := Finset.min'_le D i (Finset.mem_sdiff.mpr ⟨hiC, hiA⟩)
    exact (not_lt_of_ge hli) hil
  · intro hiA
    exact hBC (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hiA, hil.trans_le hlj⟩))

theorem upShadow_layerLexInitial {α : Type*} [Fintype α] [LinearOrder α]
    (F : Finset (Finset α)) (r : ℕ) (hF : LayerLexInitial F r) :
    LayerLexInitial (Finset.upShadow F) (r + 1) := by
  classical
  constructor
  · intro X hX
    obtain ⟨A, hA, _, hcard⟩ := Finset.mem_upShadow_iff_exists_mem_card_add_one.mp hX
    simpa only [hF.1 A hA] using hcard
  · intro X hX Y hY hYX
    obtain ⟨A, hA, hAX, _⟩ := Finset.mem_upShadow_iff_exists_mem_card_add_one.mp hX
    have hsize : A.card ≤ Y.card := by rw [hF.1 A hA, hY]; omega
    obtain ⟨C, hCY, hCcard, hCA⟩ := lex_subset_transfer A X Y hAX hYX hsize
    have hCF : C ∈ F := by
      rcases hCA with hEq | hEarlier
      · simpa only [hEq] using hA
      · exact hF.2 A hA C (hCcard.trans (hF.1 A hA)) hEarlier
    apply Finset.mem_upShadow_iff_exists_mem_card_add_one.mpr
    refine ⟨C, hCF, hCY, ?_⟩
    rw [hY, hCcard, hF.1 A hA]

end NumStability.Combinatorics.SetFamily.Lexicographic

namespace NumStability.Combinatorics.SetFamily.Simplicial
open NumStability.Combinatorics.FiniteSubsetNeighborhoods
open NumStability.Combinatorics.SetFamily.Lexicographic
variable {α : Type*} [LinearOrder α]

/-- `F` is an initial family for the simplicial order on finite sets: with each member it
contains every set of smaller cardinality and every set of the same cardinality that is
`SetLexEarlier`. -/
def SimplicialInitial (F : Set (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B : Finset α,
    B.card < A.card ∨ (B.card = A.card ∧ SetLexEarlier B A) → B ∈ F

theorem mem_oneStep_of_mem {F : Set (Finset α)} {A : Finset α} (hA : A ∈ F) :
    A ∈ oneStep F :=
  ⟨A, hA, by simp⟩

theorem eq_of_near_card_eq {X A : Finset α}
    (h : differenceCount X A ≤ 1) (hc : X.card = A.card) : X = A := by
  classical
  have hdiff : (X \ A).card = (A \ X).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr hc
  have hleft : (X \ A).card = 0 := by
    dsimp [differenceCount] at h
    omega
  have hright : (A \ X).card = 0 := by omega
  exact Finset.Subset.antisymm
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hleft))
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hright))

theorem lower_layer_covered {F : Set (Finset α)} (hF : SimplicialInitial F)
    {A : Finset α} (hA : A ∈ F) (Y : Finset α) (hY : Y.card ≤ A.card) :
    Y ∈ oneStep F := by
  classical
  by_cases hlt : Y.card < A.card
  · exact mem_oneStep_of_mem (hF A hA Y (Or.inl hlt))
  have heq : Y.card = A.card := le_antisymm hY (le_of_not_gt hlt)
  by_cases hzero : A.card = 0
  · have hYA : Y = A := by
      rw [Finset.card_eq_zero.mp (heq.trans hzero), Finset.card_eq_zero.mp hzero]
    subst Y
    exact mem_oneStep_of_mem hA
  · have hpos : 0 < Y.card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hcard : (Y.erase i).card < A.card := by
      rw [Finset.card_erase_of_mem hi]
      omega
    refine ⟨Y.erase i, hF A hA (Y.erase i) (Or.inl hcard), ?_⟩
    exact (differenceCount_erase Y i hi).le

theorem oneStep_simplicialInitial {F : Set (Finset α)} (hF : SimplicialInitial F) :
    SimplicialInitial (oneStep F) := by
  classical
  intro X hX Y hYX
  rcases hX with ⟨A, hA, hXA⟩
  rcases hYX with hcard | ⟨hcard, hlex⟩
  · have hbound := near_card_le hXA
    have hY : Y.card ≤ A.card := by omega
    exact lower_layer_covered hF hA Y hY
  · by_cases hlt : Y.card < A.card
    · exact lower_layer_covered hF hA Y hlt.le
    · by_cases heq : Y.card = A.card
      · have hXAeq : X = A := eq_of_near_card_eq hXA (hcard.symm.trans heq)
        subst X
        exact mem_oneStep_of_mem (hF A hA Y (Or.inr ⟨heq, hlex⟩))
      · have hltAY : A.card < Y.card := by omega
        have hAX : A ⊆ X := subset_of_near_card_lt hXA (hltAY.trans_eq hcard)
        obtain ⟨C, hCY, hCcard, hCA⟩ :=
          lex_subset_transfer A X Y hAX hlex hltAY.le
        have hCF : C ∈ F := by
          rcases hCA with hEq | hEarlier
          · simpa only [hEq] using hA
          · exact hF A hA C (Or.inr ⟨hCcard, hEarlier⟩)
        refine ⟨C, hCF, ?_⟩
        have hbound := near_card_le hXA
        have hsum := Finset.card_sdiff_add_card_eq_card hCY
        have hzero : C \ Y = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hCY
        dsimp [differenceCount]
        rw [hzero, Finset.card_empty, Nat.add_zero]
        omega

end NumStability.Combinatorics.SetFamily.Simplicial

end
