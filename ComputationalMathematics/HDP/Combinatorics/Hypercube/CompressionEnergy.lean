import ComputationalMathematics.HDP.Combinatorics.FinitePrefixPotential
import ComputationalMathematics.HDP.Combinatorics.Hypercube.Compression
import Mathlib.Tactic

/-!
# Rank energy of coordinate compressions

The sum of literal simplicial ranks is a natural termination potential.
A changed coordinate compression strictly decreases it. Minimizing that energy
within families of the given size whose neighborhoods are already bounded by
the input produces a section-initial comparison family. The choice does not
define the canonical prefix or assume a neighborhood minimizer.

Main results: `coordinateCompression_energy_lt`,
`exists_sectionInitial_comparison`.
-/

noncomputable section
open scoped Classical BigOperators
namespace NumStability.HDP.Combinatorics.Hypercube
namespace Energy
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming.RadiusBridge
open NumStability.Combinatorics.FinitePrefixPotential

/-- The simplicial linear order on binary words of length `n`. -/
local instance localOrder (n : ℕ) : LinearOrder (BinaryWord n) :=
  NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialLinearOrder n
/-- The partial order underlying the simplicial order on binary words. -/
local instance localPartialOrder (n : ℕ) : PartialOrder (BinaryWord n) :=
  (NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialLinearOrder n).toPartialOrder
/-- The preorder underlying the simplicial order on binary words. -/
local instance localPreorder (n : ℕ) : Preorder (BinaryWord n) :=
  (NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialLinearOrder n).toPreorder
/-- The relation `≤` of the simplicial order on binary words. -/
local instance localLE (n : ℕ) : LE (BinaryWord n) :=
  (NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialLinearOrder n).toLE
/-- The strict relation `<` of the simplicial order on binary words. -/
local instance localLT (n : ℕ) : LT (BinaryWord n) :=
  (NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialLinearOrder n).toLT

lemma rank_lt_iff {n : ℕ} (x y : BinaryWord n) :
    simplicialRank x < simplicialRank y ↔ simplicialLT x y :=
  NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialRank_lt_iff x y

lemma relation_iff_lt {n : ℕ} (x y : BinaryWord n) : simplicialLT x y ↔ x < y :=
  NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.simplicialLT_iff_lt x y

lemma inserted_rank_strictMono {n : ℕ} (i : Fin (n + 1)) (b : Fin 2) :
    StrictMono (fun x : BinaryWord n =>
      simplicialRank (Fin.insertNth i b x : BinaryWord (n + 1))) := by
  intro x y hxy
  exact (rank_lt_iff _ _).mpr ((simplicialLT_insertNth_iff i b x y).mpr
    ((relation_iff_lt x y).mpr hxy))

lemma prefix_finset_card {n : ℕ} (S : Set (BinaryWord n)) :
    (initialSegment n (Nat.card S)).toFinset.card = S.toFinset.card := by
  have hsize : Nat.card S ≤ 2 ^ n := by
    rw [Nat.card_eq_fintype_card, ← card_binaryWord n]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simpa only [Set.toFinset_card, ← Nat.card_eq_fintype_card] using
    initialSegment_card_checked n (Nat.card S) hsize

lemma prefix_finset_downward {n m : ℕ} :
    ∀ x ∈ (initialSegment n m).toFinset, ∀ y : BinaryWord n,
      y < x → y ∈ (initialSegment n m).toFinset := by
  intro x hx y hyx
  simp only [Set.mem_toFinset] at hx ⊢
  exact lt_trans ((rank_lt_iff y x).mpr ((relation_iff_lt y x).mpr hyx)) hx

lemma section_potential_le {n : ℕ} (i : Fin (n + 1)) (b : Fin 2)
    (S : Set (BinaryWord n)) :
    (∑ x : initialSegment n (Nat.card S),
      simplicialRank (Fin.insertNth i b x.val : BinaryWord (n + 1))) ≤
    ∑ x : S, simplicialRank (Fin.insertNth i b x.val : BinaryWord (n + 1)) := by
  let w : BinaryWord n → ℕ := fun x =>
    simplicialRank (Fin.insertNth i b x : BinaryWord (n + 1))
  calc
    _ = ∑ x ∈ (initialSegment n (Nat.card S)).toFinset, w x :=
      Finset.sum_set_coe (f := w) (initialSegment n (Nat.card S))
    _ ≤ ∑ x ∈ S.toFinset, w x := sum_le_of_prefix _ _ w
      (inserted_rank_strictMono i b) prefix_finset_downward (prefix_finset_card S)
    _ = _ := (Finset.sum_set_coe (f := w) S).symm

lemma section_potential_lt {n : ℕ} (i : Fin (n + 1)) (b : Fin 2)
    (S : Set (BinaryWord n)) (hne : S ≠ initialSegment n (Nat.card S)) :
    (∑ x : initialSegment n (Nat.card S),
      simplicialRank (Fin.insertNth i b x.val : BinaryWord (n + 1))) <
    ∑ x : S, simplicialRank (Fin.insertNth i b x.val : BinaryWord (n + 1)) := by
  let w : BinaryWord n → ℕ := fun x =>
    simplicialRank (Fin.insertNth i b x : BinaryWord (n + 1))
  have hneq : (initialSegment n (Nat.card S)).toFinset ≠ S.toFinset := by
    intro heq
    apply hne
    ext x
    simpa only [Set.mem_toFinset] using (Finset.ext_iff.mp heq x).symm
  calc
    _ = ∑ x ∈ (initialSegment n (Nat.card S)).toFinset, w x :=
      Finset.sum_set_coe (f := w) (initialSegment n (Nat.card S))
    _ < ∑ x ∈ S.toFinset, w x := sum_strict_of_prefix_ne _ _ w
      (inserted_rank_strictMono i b) prefix_finset_downward (prefix_finset_card S) hneq
    _ = _ := (Finset.sum_set_coe (f := w) S).symm

/-- The sum of the simplicial ranks of the words in `A`. -/
def rankEnergy {n : ℕ} (A : Set (BinaryWord n)) : ℕ :=
  ∑ x : A, simplicialRank x.val

/-- The sum of the simplicial ranks of the words obtained by inserting the bit `b` at coordinate
`i` into the words of `coordinateSection i A b`. -/
def sectionEnergy {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) (b : Fin 2) : ℕ :=
  ∑ x : coordinateSection i A b,
    simplicialRank (Fin.insertNth i b x.val : BinaryWord (n + 1))

lemma rankEnergy_sections {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) :
    rankEnergy A = sectionEnergy i A 0 + sectionEnergy i A 1 := by
  unfold rankEnergy sectionEnergy
  calc
    (∑ x : A, simplicialRank x.val) =
        ∑ p : (Σ b : Fin 2, coordinateSection i A b),
          simplicialRank (Fin.insertNth i p.1 p.2.val : BinaryWord (n + 1)) := by
      apply Fintype.sum_equiv (coordinateSectionEquiv i A)
      intro x
      change simplicialRank x.val =
        simplicialRank (Fin.insertNth i (x.val i) (Fin.removeNth i x.val) : BinaryWord (n + 1))
      rw [Fin.insertNth_self_removeNth]
    _ = _ := by rw [Fintype.sum_sigma, Fin.sum_univ_two]

lemma sectionEnergy_compression {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) (b : Fin 2) :
    sectionEnergy i (coordinateCompression i A) b =
      ∑ x : initialSegment n (Nat.card (coordinateSection i A b)),
        simplicialRank (Fin.insertNth i b x.val : BinaryWord (n + 1)) := by
  unfold sectionEnergy
  apply Fintype.sum_equiv (Set.equivOfEq (coordinateSection_compression i A b))
  intro x
  rfl

lemma coordinateCompression_energy_le {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) :
    rankEnergy (coordinateCompression i A) ≤ rankEnergy A := by
  rw [rankEnergy_sections i (coordinateCompression i A), rankEnergy_sections i A,
    sectionEnergy_compression i A 0, sectionEnergy_compression i A 1]
  exact Nat.add_le_add (section_potential_le i 0 (coordinateSection i A 0))
    (section_potential_le i 1 (coordinateSection i A 1))

lemma coordinateCompression_eq_of_sections {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1)))
    (h : ∀ b : Fin 2, coordinateSection i A b =
      initialSegment n (Nat.card (coordinateSection i A b))) :
    coordinateCompression i A = A := by
  ext x
  change (Fin.removeNth i x ∈ initialSegment n (Nat.card (coordinateSection i A (x i)))) ↔ x ∈ A
  rw [← h (x i)]
  change Fin.insertNth i (x i) (Fin.removeNth i x) ∈ A ↔ x ∈ A
  rw [Fin.insertNth_self_removeNth]

theorem coordinateCompression_energy_lt {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) (hne : coordinateCompression i A ≠ A) :
    rankEnergy (coordinateCompression i A) < rankEnergy A := by
  have hex : ∃ b : Fin 2, coordinateSection i A b ≠
      initialSegment n (Nat.card (coordinateSection i A b)) := by
    by_contra hnot
    exact hne (coordinateCompression_eq_of_sections i A (not_exists_not.mp hnot))
  obtain ⟨b, hb⟩ := hex
  have hstrict : sectionEnergy i (coordinateCompression i A) b < sectionEnergy i A b := by
    rw [sectionEnergy_compression]
    exact section_potential_lt i b (coordinateSection i A b) hb
  have hweak (c : Fin 2) :
      sectionEnergy i (coordinateCompression i A) c ≤ sectionEnergy i A c := by
    rw [sectionEnergy_compression]
    exact section_potential_le i c (coordinateSection i A c)
  rw [rankEnergy_sections i (coordinateCompression i A), rankEnergy_sections i A]
  fin_cases b
  · exact Nat.add_lt_add_of_lt_of_le hstrict (hweak 1)
  · exact Nat.add_lt_add_of_le_of_lt (hweak 0) hstrict

lemma sectionInitial_of_all_compressions_fixed {n : ℕ}
    (B : Set (BinaryWord (n + 1)))
    (hfix : ∀ i : Fin (n + 1), coordinateCompression i B = B) : SectionInitial B := by
  intro i x y hbit hxy hy
  have hylower : Fin.removeNth i y ∈
      initialSegment n (Nat.card (coordinateSection i B (y i))) := by
    change y ∈ coordinateCompression i B
    rw [hfix i]
    exact hy
  have hxyLower : simplicialLT (Fin.removeNth i x) (Fin.removeNth i y) := by
    apply (simplicialLT_insertNth_iff i (y i) _ _).mp
    rw [← hbit, Fin.insertNth_self_removeNth]
    rw [hbit, Fin.insertNth_self_removeNth]
    exact hxy
  have hxlower : Fin.removeNth i x ∈
      initialSegment n (Nat.card (coordinateSection i B (y i))) :=
    lt_trans ((rank_lt_iff _ _).mpr hxyLower) hylower
  have hxcomp : x ∈ coordinateCompression i B := by
    change Fin.removeNth i x ∈ initialSegment n (Nat.card (coordinateSection i B (x i)))
    simpa only [hbit] using hxlower
  rw [hfix i] at hxcomp
  exact hxcomp

theorem exists_sectionInitial_comparison {n : ℕ}
    (hLower : ∀ (S : Set (BinaryWord n)) (r : ℕ),
      Nat.card (integerNeighborhood (initialSegment n (Nat.card S)) r) ≤
        Nat.card (integerNeighborhood S r))
    (hClosure : ∀ m r : ℕ, ∃ q : ℕ,
      integerNeighborhood (initialSegment n m) r = initialSegment n q)
    (A : Set (BinaryWord (n + 1))) :
    ∃ B : Set (BinaryWord (n + 1)), Nat.card B = Nat.card A ∧
      (∀ r : ℕ, Nat.card (integerNeighborhood B r) ≤ Nat.card (integerNeighborhood A r)) ∧
      SectionInitial B := by
  let Good (B : Set (BinaryWord (n + 1))) : Prop :=
    Nat.card B = Nat.card A ∧
      ∀ r : ℕ, Nat.card (integerNeighborhood B r) ≤ Nat.card (integerNeighborhood A r)
  have hex : ∃ e : ℕ, ∃ B : Set (BinaryWord (n + 1)), Good B ∧ rankEnergy B = e :=
    ⟨rankEnergy A, A, ⟨rfl, fun _ => le_rfl⟩, rfl⟩
  obtain ⟨B, hB, hE⟩ := Nat.find_spec hex
  have hmin (C : Set (BinaryWord (n + 1))) (hC : Good C) : rankEnergy B ≤ rankEnergy C := by
    rw [hE]
    exact Nat.find_min' hex ⟨C, hC, rfl⟩
  have hfix (i : Fin (n + 1)) : coordinateCompression i B = B := by
    by_contra hne
    have hgood : Good (coordinateCompression i B) := by
      refine ⟨(coordinateCompression_card i B).trans hB.1, ?_⟩
      intro r
      exact (coordinateCompression_neighborhood_card_le hLower hClosure i B r).trans (hB.2 r)
    exact (not_lt_of_ge (hmin _ hgood)) (coordinateCompression_energy_lt i B hne)
  exact ⟨B, hB.1, hB.2, sectionInitial_of_all_compressions_fixed B hfix⟩

end Energy
end NumStability.HDP.Combinatorics.Hypercube

end
