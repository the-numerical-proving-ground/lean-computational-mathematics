import ComputationalMathematics.HDP.Coding.HammingBalls
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.PiLex
import Mathlib.Tactic

/-!
# The simplicial order and exact rank prefixes on binary words

The existing binary-word carrier is ordered by support cardinality and the
first differing coordinate having bit one. Coordinate indices keep their
natural order. The literal predecessor-count rank defines every prefix.

The six definitions are canonical producers. Support equivalence, strict total
order, exact rank comparison and prescribed prefix cardinality are proved for
all natural dimensions, including the singleton zero-dimensional cube.

Main results: `simplicialLT_strictTotal`, `simplicialRank_lt_iff`,
`initialSegment_natCard`. No neighborhood comparison is assumed.
-/

noncomputable section
open scoped Classical BigOperators
namespace NumStability.HDP.Combinatorics.Hypercube
open NumStability.HDP.Coding
/-- The support of a binary word: the coordinates where it has bit one. -/
def support {n : ℕ} (x : BinaryWord n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = 1)
/-- The Hamming weight of a binary word: the number of coordinates with bit one. -/
def weight {n : ℕ} (x : BinaryWord n) : ℕ := (support x).card
/-- `x` precedes `y` lexicographically: at the first coordinate where they differ, `x` has
bit one and `y` has bit zero. -/
def lexEarlier {n : ℕ} (x y : BinaryWord n) : Prop :=
  ∃ j : Fin n, (∀ i : Fin n, i < j → x i = y i) ∧ x j = 1 ∧ y j = 0
/-- The strict simplicial order on binary words: smaller weight first, ties broken by
`lexEarlier`. -/
def simplicialLT {n : ℕ} (x y : BinaryWord n) : Prop :=
  weight x < weight y ∨ (weight x = weight y ∧ lexEarlier x y)
/-- The simplicial rank of a binary word: the number of words strictly before it in the
simplicial order. -/
def simplicialRank {n : ℕ} (x : BinaryWord n) : ℕ :=
  (Finset.univ.filter (fun y : BinaryWord n => simplicialLT y x)).card
/-- The initial segment of the simplicial order consisting of the words of rank below `m`. -/
def initialSegment (n m : ℕ) : Set (BinaryWord n) :=
  {x | simplicialRank x < m}
theorem support_eq_zero_equiv {n : ℕ} (x : BinaryWord n) :
    support x = binaryWordEquivFinset (fun _ : Fin n => (0 : Fin 2)) x := by
  ext i
  change (i ∈ Finset.univ.filter (fun j => x j = 1)) ↔
    (i ∈ Finset.univ.filter (fun j => (0 : Fin 2) ≠ x j))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hbit (a : Fin 2) : a = 1 ↔ (0 : Fin 2) ≠ a := by
    fin_cases a <;> decide
  exact hbit (x i)
theorem support_injective (n : ℕ) : Function.Injective (support (n := n)) := by
  intro x y h
  apply (binaryWordEquivFinset (fun _ : Fin n => (0 : Fin 2))).injective
  simpa only [← support_eq_zero_equiv] using h
theorem support_surjective (n : ℕ) : Function.Surjective (support (n := n)) := by
  intro s
  let e := binaryWordEquivFinset (fun _ : Fin n => (0 : Fin 2))
  refine ⟨e.symm s, ?_⟩
  rw [support_eq_zero_equiv]
  exact e.apply_symm_apply s
lemma weight_le_dimension {n : ℕ} (x : BinaryWord n) : weight x ≤ n := by
  simpa only [weight, Fintype.card_fin] using (support x).card_le_univ
theorem exists_word_weight (n k : ℕ) (hk : k ≤ n) :
    ∃ x : BinaryWord n, weight x = k := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using hk)
  obtain ⟨x, hx⟩ := support_surjective n s
  refine ⟨x, ?_⟩
  change (support x).card = k
  rw [hx, hs]
theorem weight_le_of_simplicialLT {n : ℕ} {x y : BinaryWord n}
    (h : simplicialLT x y) : weight x ≤ weight y := by
  rcases h with h | ⟨h, _⟩ <;> omega
theorem lexEarlier_zero_of_bits {n : ℕ} (hn : 0 < n) (x y : BinaryWord n)
    (hx : x ⟨0, hn⟩ = 1) (hy : y ⟨0, hn⟩ = 0) : lexEarlier x y := by
  refine ⟨⟨0, hn⟩, ?_, hx, hy⟩
  intro i hi
  change i.val < 0 at hi
  omega
end NumStability.HDP.Combinatorics.Hypercube
namespace NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder
open NumStability.HDP.Coding

/-- A binary word as a lexicographically ordered function with reversed bits, so that
bit one precedes bit zero. -/
def lexKey {n : ℕ} (x : BinaryWord n) : Lex (Fin n → (Fin 2)ᵒᵈ) :=
  toLex (fun i => OrderDual.toDual (x i))

lemma reversed_bit_lt_iff (a b : Fin 2) :
    (OrderDual.toDual a : (Fin 2)ᵒᵈ) < OrderDual.toDual b ↔ a = 1 ∧ b = 0 := by
  change b < a ↔ a = 1 ∧ b = 0
  fin_cases a <;> fin_cases b <;> decide

lemma lexEarlier_iff_lexKey_lt {n : ℕ} (x y : BinaryWord n) :
    lexEarlier x y ↔ lexKey x < lexKey y := by
  change (∃ j : Fin n, (∀ i : Fin n, i < j → x i = y i) ∧ x j = 1 ∧ y j = 0) ↔
    (∃ j : Fin n, (∀ i : Fin n, i < j → OrderDual.toDual (x i) = OrderDual.toDual (y i)) ∧
      (OrderDual.toDual (x j) : (Fin 2)ᵒᵈ) < OrderDual.toDual (y j))
  simp only [OrderDual.toDual_inj, reversed_bit_lt_iff]

lemma lexKey_injective (n : ℕ) : Function.Injective (@lexKey n) := by
  intro x y h
  funext i
  exact congrArg (fun z : Lex (Fin n → (Fin 2)ᵒᵈ) => OrderDual.ofDual (ofLex z i)) h

/-- The sort key of the simplicial order: the weight, then `lexKey`, compared
lexicographically. -/
def simplicialKey {n : ℕ} (x : BinaryWord n) : ℕ ×ₗ Lex (Fin n → (Fin 2)ᵒᵈ) :=
  toLex (weight x, lexKey x)

lemma simplicialKey_injective (n : ℕ) : Function.Injective (@simplicialKey n) := by
  intro x y h
  apply lexKey_injective n
  exact congrArg (fun z : ℕ ×ₗ Lex (Fin n → (Fin 2)ᵒᵈ) => (ofLex z).2) h

lemma simplicialLT_iff_key_lt {n : ℕ} (x y : BinaryWord n) :
    simplicialLT x y ↔ simplicialKey x < simplicialKey y := by
  unfold simplicialKey
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [simplicialLT, lexEarlier_iff_lexKey_lt]

/-- The simplicial linear order on binary words, pulled back along `simplicialKey`. -/
@[instance_reducible]
def simplicialLinearOrder (n : ℕ) : LinearOrder (BinaryWord n) :=
  LinearOrder.lift' (@simplicialKey n) (simplicialKey_injective n)

/-- The simplicial linear order on binary words, as a local instance. -/
local instance localSimplicialOrder (n : ℕ) : LinearOrder (BinaryWord n) :=
  simplicialLinearOrder n

/-- The partial order underlying the simplicial order on binary words. -/
local instance localSimplicialPartialOrder (n : ℕ) : PartialOrder (BinaryWord n) :=
  (simplicialLinearOrder n).toPartialOrder
/-- The preorder underlying the simplicial order on binary words. -/
local instance localSimplicialPreorder (n : ℕ) : Preorder (BinaryWord n) :=
  (simplicialLinearOrder n).toPreorder
/-- The non-strict comparison of the simplicial order on binary words. -/
local instance localSimplicialLE (n : ℕ) : LE (BinaryWord n) :=
  (simplicialLinearOrder n).toLE
/-- The strict comparison of the simplicial order on binary words. -/
local instance localSimplicialLT (n : ℕ) : LT (BinaryWord n) :=
  (simplicialLinearOrder n).toLT

lemma simplicialLT_iff_lt {n : ℕ} (x y : BinaryWord n) : simplicialLT x y ↔ x < y :=
  simplicialLT_iff_key_lt x y

lemma simplicialLT_irrefl {n : ℕ} (x : BinaryWord n) : ¬ simplicialLT x x := by
  intro h
  exact lt_irrefl x ((simplicialLT_iff_lt x x).mp h)

lemma simplicialLT_trans {n : ℕ} {x y z : BinaryWord n}
    (hxy : simplicialLT x y) (hyz : simplicialLT y z) : simplicialLT x z :=
  (simplicialLT_iff_lt x z).mpr
    (lt_trans ((simplicialLT_iff_lt x y).mp hxy) ((simplicialLT_iff_lt y z).mp hyz))

lemma simplicialLT_trichotomy {n : ℕ} (x y : BinaryWord n) :
    simplicialLT x y ∨ x = y ∨ simplicialLT y x := by
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inl ((simplicialLT_iff_lt x y).mpr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ((simplicialLT_iff_lt y x).mpr h))

theorem simplicialLT_strictTotal (n : ℕ) : IsStrictTotalOrder (BinaryWord n) (@simplicialLT n) where
  irrefl x := simplicialLT_irrefl x
  trans x y z hxy hyz := simplicialLT_trans hxy hyz
  trichotomous x y hnxy hnyx := by
    rcases simplicialLT_trichotomy x y with h | h | h
    · exact (hnxy h).elim
    · exact h
    · exact (hnyx h).elim

/-- The order isomorphism from `Fin (2 ^ n)` onto binary words of length `n` with the
simplicial order. -/
def orderedEnum (n : ℕ) : Fin (2 ^ n) ≃o BinaryWord n :=
  Fintype.orderIsoFinOfCardEq (BinaryWord n) (card_binaryWord n)

/-- The simplicial predecessors of `x` correspond to the indices below the position of `x`
in `orderedEnum n`. -/
def predecessorEquivFin {n : ℕ} (x : BinaryWord n) :
    {y : BinaryWord n // simplicialLT y x} ≃
      {i : Fin (2 ^ n) // i.val < ((orderedEnum n).symm x).val} where
  toFun y := ⟨(orderedEnum n).symm y.val,
    (orderedEnum n).symm.strictMono ((simplicialLT_iff_lt y.val x).mp y.property)⟩
  invFun i := ⟨orderedEnum n i.val, (simplicialLT_iff_lt _ x).mpr (by
    have h := (orderedEnum n).strictMono (show i.val < (orderedEnum n).symm x from i.property)
    simpa only [OrderIso.apply_symm_apply] using h)⟩
  left_inv y := by apply Subtype.ext; exact (orderedEnum n).apply_symm_apply y.val
  right_inv i := by apply Subtype.ext; exact (orderedEnum n).symm_apply_apply i.val

theorem rank_eq_enum_index {n : ℕ} (x : BinaryWord n) :
    simplicialRank x = ((orderedEnum n).symm x).val := by
  calc
    simplicialRank x = Fintype.card {y : BinaryWord n // simplicialLT y x} := by
      simp only [simplicialRank, Fintype.card_subtype]
    _ = Fintype.card {i : Fin (2 ^ n) // i.val < ((orderedEnum n).symm x).val} :=
      Fintype.card_congr (predecessorEquivFin x)
    _ = ((orderedEnum n).symm x).val :=
      Fintype.card_fin_lt_of_le (Nat.le_of_lt ((orderedEnum n).symm x).isLt)

lemma simplicialRank_lt_card {n : ℕ} (x : BinaryWord n) : simplicialRank x < 2 ^ n := by
  rw [rank_eq_enum_index]
  exact ((orderedEnum n).symm x).isLt

theorem simplicialRank_lt_iff {n : ℕ} (x y : BinaryWord n) :
    simplicialRank x < simplicialRank y ↔ simplicialLT x y := by
  rw [rank_eq_enum_index, rank_eq_enum_index]
  change (orderedEnum n).symm x < (orderedEnum n).symm y ↔ simplicialLT x y
  exact (orderedEnum n).symm.lt_iff_lt.trans (simplicialLT_iff_lt x y).symm

lemma simplicialRank_injective (n : ℕ) : Function.Injective (@simplicialRank n) := by
  intro x y h
  apply (orderedEnum n).symm.injective
  apply Fin.ext
  simpa only [rank_eq_enum_index] using h

theorem initialSegment_natCard (n m : ℕ) (hm : m ≤ 2 ^ n) :
    Nat.card (initialSegment n m) = m := by
  let e : BinaryWord n ≃ Fin (2 ^ n) := (orderedEnum n).symm.toEquiv
  have hpred (x : BinaryWord n) : simplicialRank x < m ↔ (e x).val < m := by
    rw [rank_eq_enum_index]
    rfl
  let ep : {x : BinaryWord n // simplicialRank x < m} ≃
      {i : Fin (2 ^ n) // i.val < m} := Equiv.subtypeEquiv e hpred
  calc
    Nat.card (initialSegment n m) = Fintype.card {x : BinaryWord n // simplicialRank x < m} := by
      change Nat.card {x : BinaryWord n // simplicialRank x < m} = _
      rw [Nat.card_eq_fintype_card]
    _ = Fintype.card {i : Fin (2 ^ n) // i.val < m} := Fintype.card_congr ep
    _ = m := Fintype.card_fin_lt_of_le hm

lemma initialSegment_downward {n m : ℕ} {x y : BinaryWord n}
    (hxy : simplicialLT x y) (hy : y ∈ initialSegment n m) : x ∈ initialSegment n m :=
  lt_trans ((simplicialRank_lt_iff x y).mpr hxy) hy

lemma zero_dimension_full_prefix : Nat.card (initialSegment 0 1) = 1 :=
  initialSegment_natCard 0 1 (by decide)
lemma dimension_two_half_prefix : Nat.card (initialSegment 2 2) = 2 :=
  initialSegment_natCard 2 2 (by decide)
lemma dimension_two_empty_prefix : Nat.card (initialSegment 2 0) = 0 :=
  initialSegment_natCard 2 0 (by decide)
lemma dimension_two_full_prefix : Nat.card (initialSegment 2 4) = 4 :=
  initialSegment_natCard 2 4 (by decide)

end NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder

end
