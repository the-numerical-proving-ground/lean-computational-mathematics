import ComputationalMathematics.HDP.Combinatorics.Hypercube.PrefixNeighborhoods
import ComputationalMathematics.HDP.Combinatorics.Hypercube.SimplicialOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
# Coordinate sections and simplicial compression in finite cubes

Coordinate sections use actual insertion and deletion of one coordinate.
Compression replaces each section by its canonical rank prefix and preserves
cardinality. The conditional comparison step uses the proved lower-dimensional
comparison and prefix-neighborhood closure, with radius zero kept separately.

Complement and inversion lemmas characterize fully compressed exceptional
families. Main results: `coordinateCompression_card`,
`coordinateCompression_neighborhood_card_le`, `exceptional_swap_of_inversion`.
-/

noncomputable section
open scoped Classical BigOperators
namespace NumStability.HDP.Combinatorics.Hypercube
open NumStability.HDP.Coding

/-- The complement of a binary word: every bit is flipped. -/
def complementWord {n : ℕ} (x : BinaryWord n) : BinaryWord n :=
  fun i => Equiv.swap 0 1 (x i)

lemma complementWord_involutive {n : ℕ} :
    Function.Involutive (@complementWord n) := by
  intro x
  funext i
  exact Equiv.swap_apply_self 0 1 (x i)

lemma complementWord_injective {n : ℕ} :
    Function.Injective (@complementWord n) := complementWord_involutive.injective

/-- `B` is closed downward in the simplicial order among words agreeing at any one fixed
coordinate. -/
def SectionInitial {n : ℕ} (B : Set (BinaryWord n)) : Prop :=
  ∀ (i : Fin n) (x y : BinaryWord n),
    x i = y i → simplicialLT x y → y ∈ B → x ∈ B

lemma lexEarlier_irrefl {n : ℕ} (x : BinaryWord n) : ¬lexEarlier x x := by
  rintro ⟨j, _, h1, h0⟩
  have h : (1 : Fin 2) = 0 := h1.symm.trans h0
  norm_num at h

lemma lexEarlier_trans {n : ℕ} {x y z : BinaryWord n}
    (hxy : lexEarlier x y) (hyz : lexEarlier y z) : lexEarlier x z := by
  rcases hxy with ⟨j, hj, hxj, hyj⟩
  rcases hyz with ⟨k, hk, hyk, hzk⟩
  rcases lt_trichotomy j k with hjk | hjk | hkj
  · refine ⟨j, ?_, hxj, ?_⟩
    · intro i hij
      exact (hj i hij).trans (hk i (hij.trans hjk))
    · exact (hk j hjk).symm.trans hyj
  · subst k
    have h : (1 : Fin 2) = 0 := hyk.symm.trans hyj
    norm_num at h
  · refine ⟨k, ?_, ?_, hzk⟩
    · intro i hik
      exact (hj i (hik.trans hkj)).trans (hk i hik)
    · exact (hj k hkj).trans hyk

lemma sectionInitial_inversions_are_complements {n : ℕ}
    (B : Set (BinaryWord n)) (hB : SectionInitial B)
    {x y : BinaryWord n} (hxy : simplicialLT x y) (hx : x ∉ B) (hy : y ∈ B) :
    y = complementWord x := by
  funext i
  have hne : x i ≠ y i := by
    intro heq
    exact hx (hB i x y heq hxy hy)
  have hbit : ∀ u v : Fin 2, u ≠ v → v = Equiv.swap 0 1 u := by decide
  exact hbit (x i) (y i) hne

theorem exceptional_swap_of_inversion {α : Type*} [LinearOrder α]
    (c : α → α) (hc : Function.Injective c) (B : Set α)
    (hInv : ∀ {x y : α}, x < y → x ∉ B → y ∈ B → y = c x)
    {b a : α} (hba : b < a) (hb : b ∉ B) (ha : a ∈ B) :
    a = c b ∧
      (∀ z : α, b < z → z < a → False) ∧
      B = Set.Iio b ∪ {a} := by
  classical
  have hcomp : a = c b := hInv hba hb ha
  have hbelow {z : α} (hzb : z < b) : z ∈ B := by
    by_contra hz
    have hcz : a = c z := hInv (hzb.trans hba) hz ha
    have heq : z = b := hc (hcz.symm.trans hcomp)
    subst z
    exact (lt_irrefl b) hzb
  have hmembers {z : α} (hz : z ∈ B) : z < b ∨ z = a := by
    by_cases hzb : z < b
    · exact Or.inl hzb
    · have hne : b ≠ z := by
        intro heq
        subst z
        exact hb hz
      have hbz : b < z := (lt_or_eq_of_le (le_of_not_gt hzb)).resolve_right hne
      have hcz : z = c b := hInv hbz hb hz
      exact Or.inr (hcz.trans hcomp.symm)
  refine ⟨hcomp, ?_, ?_⟩
  · intro z hbz hza
    by_cases hz : z ∈ B
    · rcases hmembers hz with hzb | hzaeq
      · exact (not_lt_of_ge hzb.le) hbz
      · subst z
        exact (lt_irrefl a) hza
    · have hcz : a = c z := hInv hza hz ha
      have heq : z = b := hc (hcz.symm.trans hcomp)
      subst z
      exact (lt_irrefl b) hbz
  · ext z
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · exact hmembers
    · rintro (hzb | hza)
      · exact hbelow hzb
      · subst z
        exact ha

end NumStability.HDP.Combinatorics.Hypercube

namespace NumStability.HDP.Combinatorics.Hypercube
open NumStability.HDP.Coding

lemma support_complementWord {n : ℕ} (x : BinaryWord n) :
    support (complementWord x) = (support x)ᶜ := by
  ext i
  have hbit : ∀ u : Fin 2, Equiv.swap 0 1 u = 1 ↔ u ≠ 1 := by decide
  simpa only [support, complementWord, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_compl] using hbit (x i)

lemma weight_complementWord {n : ℕ} (x : BinaryWord n) :
    weight (complementWord x) = n - weight x := by
  unfold weight
  rw [support_complementWord, Finset.card_compl, Fintype.card_fin]

lemma lexEarlier_complement_reverse {n : ℕ} {x y : BinaryWord n}
    (hxy : lexEarlier x y) : lexEarlier (complementWord y) (complementWord x) := by
  rcases hxy with ⟨j, hj, hxj, hyj⟩
  refine ⟨j, ?_, ?_, ?_⟩
  · intro i hij
    exact congrArg (Equiv.swap (0 : Fin 2) 1) (hj i hij).symm
  · simp only [complementWord, hyj, Equiv.swap_apply_left]
  · simp only [complementWord, hxj, Equiv.swap_apply_right]

lemma simplicialLT_complement_reverse {n : ℕ} {x y : BinaryWord n}
    (hxy : simplicialLT x y) : simplicialLT (complementWord y) (complementWord x) := by
  rcases hxy with hweights | ⟨hweights, hlex⟩
  · left
    rw [weight_complementWord, weight_complementWord]
    have hx := weight_le_dimension x
    have hy := weight_le_dimension y
    omega
  · right
    exact ⟨by rw [weight_complementWord, weight_complementWord, hweights],
      lexEarlier_complement_reverse hlex⟩

lemma complementWord_ne_self {n : ℕ} (hn : 0 < n) (x : BinaryWord n) :
    complementWord x ≠ x := by
  intro heq
  have hbit : ∀ u : Fin 2, Equiv.swap 0 1 u ≠ u := by decide
  exact hbit (x ⟨0, hn⟩) (congrFun heq ⟨0, hn⟩)

theorem adjacent_complement_balanced {α : Type*} [Fintype α] [LinearOrder α]
    (c : α → α) (hc : Function.Involutive c) (hanti : Antitone c)
    (b : α) (hbc : b < c b)
    (hadj : ∀ z : α, b < z → z < c b → False) :
    2 * Fintype.card {x : α // x ≤ b} = Fintype.card α := by
  classical
  let e : {x : α // x ≤ b} ≃ {x : α // ¬x ≤ b} :=
    { toFun := fun x => ⟨c x, not_le_of_gt (hbc.trans_le (hanti x.property))⟩
      invFun := fun y => ⟨c y, by
        have hy : c b ≤ y := le_of_not_gt (by
          intro hy
          exact hadj y (lt_of_not_ge y.property) hy)
        simpa only [hc b] using hanti hy⟩
      left_inv := by intro x; apply Subtype.ext; exact hc x.val
      right_inv := by intro y; apply Subtype.ext; exact hc y.val }
  have heq := Fintype.card_congr e
  have hcomp := Fintype.card_subtype_compl (fun x : α => x ≤ b)
  have hle : Fintype.card {x : α // x ≤ b} ≤ Fintype.card α :=
    Fintype.card_le_of_injective (fun x : {x : α // x ≤ b} => x.val) Subtype.val_injective
  omega

lemma card_union_le_of_nested {α : Type*} [Finite α]
    (S T A B : Set α) (hnest : S ⊆ T ∨ T ⊆ S)
    (hSA : Nat.card S ≤ Nat.card A) (hTB : Nat.card T ≤ Nat.card B) :
    Nat.card (S ∪ T : Set α) ≤ Nat.card (A ∪ B : Set α) := by
  rcases hnest with hST | hTS
  · rw [Set.union_eq_right.mpr hST]
    exact hTB.trans (by
      simpa only [Nat.card_coe_set_eq] using
        (Set.ncard_mono (Set.subset_union_right : B ⊆ A ∪ B)))
  · rw [Set.union_eq_left.mpr hTS]
    exact hSA.trans (by
      simpa only [Nat.card_coe_set_eq] using
        (Set.ncard_mono (Set.subset_union_left : A ⊆ A ∪ B)))

end NumStability.HDP.Combinatorics.Hypercube

namespace NumStability.HDP.Combinatorics.Hypercube
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming.RadiusBridge

/-- The section of `A` at coordinate `i` and bit `b`: the shorter words that land in `A` when
`b` is inserted at position `i`. -/
def coordinateSection {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) (b : Fin 2) : Set (BinaryWord n) :=
  {x | Fin.insertNth i b x ∈ A}

/-- The compression of `A` along coordinate `i`: each section of `A` along `i` is replaced by
the simplicial initial segment of the same cardinality. -/
def coordinateCompression {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) : Set (BinaryWord (n + 1)) :=
  {y | Fin.removeNth i y ∈
    initialSegment n (Nat.card (coordinateSection i A (y i)))}

lemma coordinateSection_compression {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) (b : Fin 2) :
    coordinateSection i (coordinateCompression i A) b =
      initialSegment n (Nat.card (coordinateSection i A b)) := by
  ext x
  simp only [coordinateSection, coordinateCompression, Set.mem_ofPred_eq,
    Fin.removeNth_insertNth, Fin.insertNth_apply_same]

lemma hammingDist_eq_sum_indicator {n : ℕ} (x y : BinaryWord n) :
    hammingDist x y = ∑ i : Fin n, if x i ≠ y i then 1 else 0 := by
  classical
  change (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card = _
  exact (Finset.sum_boole (R := ℕ) (fun i : Fin n => x i ≠ y i) Finset.univ).symm

lemma hammingDist_insertNth {n : ℕ} (i : Fin (n + 1))
    (b c : Fin 2) (x y : BinaryWord n) :
    hammingDist (Fin.insertNth i b x : BinaryWord (n + 1))
      (Fin.insertNth i c y : BinaryWord (n + 1)) =
      hammingDist x y + if b = c then 0 else 1 := by
  classical
  rw [hammingDist_eq_sum_indicator, hammingDist_eq_sum_indicator,
    Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  by_cases h : b = c <;> simp [h, Nat.add_comm]

lemma coordinateSection_integerNeighborhood {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) (b : Fin 2) (r : ℕ) (hr : 0 < r) :
    coordinateSection i (integerNeighborhood A r) b =
      integerNeighborhood (coordinateSection i A b) r ∪
        integerNeighborhood (coordinateSection i A (Equiv.swap 0 1 b)) (r - 1) := by
  classical
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hsplit : Fin.insertNth i (y i) (Fin.removeNth i y) = y :=
      Fin.insertNth_self_removeNth i y
    rw [← hsplit, hammingDist_insertNth] at hxy
    by_cases hb : y i = b
    · left
      refine ⟨Fin.removeNth i y, ?_, ?_⟩
      · change Fin.insertNth i b (Fin.removeNth i y) ∈ A
        rw [← hb, hsplit]
        exact hy
      · simpa only [hb, ite_eq_left rfl, Nat.add_zero] using! hxy
    · right
      have hbit : ∀ u v : Fin 2, u ≠ v → u = Equiv.swap 0 1 v := by decide
      have hop : y i = Equiv.swap 0 1 b := hbit _ _ hb
      refine ⟨Fin.removeNth i y, ?_, ?_⟩
      · change Fin.insertNth i (Equiv.swap 0 1 b) (Fin.removeNth i y) ∈ A
        rw [← hop, hsplit]
        exact hy
      · have hne : b ≠ y i := Ne.symm hb
        simp only [ite_eq_right hne] at hxy
        omega
  · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · refine ⟨Fin.insertNth i b y, hy, ?_⟩
      rw [hammingDist_insertNth]
      simpa only [ite_eq_left rfl, Nat.add_zero] using! hxy
    · refine ⟨Fin.insertNth i (Equiv.swap 0 1 b) y, hy, ?_⟩
      rw [hammingDist_insertNth]
      have hbit : ∀ u : Fin 2, u ≠ Equiv.swap 0 1 u := by decide
      simp only [ite_eq_right (hbit b)]
      omega

end NumStability.HDP.Combinatorics.Hypercube

namespace NumStability.HDP.Combinatorics.Hypercube
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming.RadiusBridge

lemma weight_eq_sum_indicator {n : ℕ} (x : BinaryWord n) :
    weight x = ∑ j : Fin n, if x j = 1 then 1 else 0 := by
  classical
  change (Finset.univ.filter (fun j : Fin n => x j = 1)).card = _
  exact (Finset.sum_boole (R := ℕ) (fun j : Fin n => x j = 1) Finset.univ).symm

lemma weight_insertNth {n : ℕ} (i : Fin (n + 1)) (b : Fin 2) (x : BinaryWord n) :
    weight (Fin.insertNth i b x : BinaryWord (n + 1)) =
      weight x + if b = 1 then 1 else 0 := by
  classical
  rw [weight_eq_sum_indicator, weight_eq_sum_indicator, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  omega

lemma lexEarlier_insertNth_iff {n : ℕ} (i : Fin (n + 1))
    (b : Fin 2) (x y : BinaryWord n) :
    lexEarlier (Fin.insertNth i b x : BinaryWord (n + 1))
      (Fin.insertNth i b y : BinaryWord (n + 1)) ↔ lexEarlier x y := by
  constructor
  · rintro ⟨j, hj, hx, hy⟩
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp only [Fin.insertNth_apply_same] at hx hy
      have h : (1 : Fin 2) = 0 := hx.symm.trans hy
      norm_num at h
    · refine ⟨k, ?_, ?_, ?_⟩
      · intro l hl
        simpa only [Fin.insertNth_apply_succAbove] using
          hj (i.succAbove l) ((Fin.strictMono_succAbove i) hl)
      · simpa only [Fin.insertNth_apply_succAbove] using hx
      · simpa only [Fin.insertNth_apply_succAbove] using hy
  · rintro ⟨j, hj, hx, hy⟩
    refine ⟨i.succAbove j, ?_, ?_, ?_⟩
    · intro l hl
      rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨k, rfl⟩
      · simp only [Fin.insertNth_apply_same]
      · simpa only [Fin.insertNth_apply_succAbove] using
          hj k ((Fin.strictMono_succAbove i).lt_iff_lt.mp hl)
    · simpa only [Fin.insertNth_apply_succAbove] using hx
    · simpa only [Fin.insertNth_apply_succAbove] using hy

lemma simplicialLT_insertNth_iff {n : ℕ} (i : Fin (n + 1))
    (b : Fin 2) (x y : BinaryWord n) :
    simplicialLT (Fin.insertNth i b x : BinaryWord (n + 1))
      (Fin.insertNth i b y : BinaryWord (n + 1)) ↔ simplicialLT x y := by
  simp only [simplicialLT, weight_insertNth, Nat.add_lt_add_iff_right,
    Nat.add_right_cancel_iff, lexEarlier_insertNth_iff]

/-- A set of binary words splits as the disjoint union, over the bit at coordinate `i`, of its
sections along `i`. -/
def coordinateSectionEquiv {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) :
    A ≃ Σ b : Fin 2, coordinateSection i A b := by
  let e : (Fin 2 × BinaryWord n) ≃ BinaryWord (n + 1) :=
    Fin.insertNthEquiv (fun _ : Fin (n + 1) => Fin 2) i
  let eA : {p : Fin 2 × BinaryWord n // e p ∈ A} ≃ A :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  exact eA.symm.trans (Equiv.subtypeProdEquivSigmaSubtype
    (fun b x => (Fin.insertNth i b x : BinaryWord (n + 1)) ∈ A))

lemma coordinateSection_card {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) :
    Nat.card A = Nat.card (coordinateSection i A 0) +
      Nat.card (coordinateSection i A 1) := by
  calc
    Nat.card A = Nat.card (Σ b : Fin 2, coordinateSection i A b) :=
      Nat.card_congr (coordinateSectionEquiv i A)
    _ = _ := by rw [Nat.card_sigma, Fin.sum_univ_two]

lemma initialSegment_card_checked (n m : ℕ) (hm : m ≤ 2 ^ n) :
    Nat.card (initialSegment n m) = m := by
  exact NumStability.HDP.Combinatorics.Hypercube.SimplicialOrder.initialSegment_natCard n m hm

lemma section_card_le_cube {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) (b : Fin 2) :
    Nat.card (coordinateSection i A b) ≤ 2 ^ n := by
  rw [Nat.card_eq_fintype_card, ← card_binaryWord n]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

lemma coordinateCompression_card {n : ℕ} (i : Fin (n + 1))
    (A : Set (BinaryWord (n + 1))) :
    Nat.card (coordinateCompression i A) = Nat.card A := by
  rw [coordinateSection_card i (coordinateCompression i A), coordinateSection_card i A,
    coordinateSection_compression, coordinateSection_compression,
    initialSegment_card_checked n _ (section_card_le_cube i A 0),
    initialSegment_card_checked n _ (section_card_le_cube i A 1)]

lemma initialSegment_nested (n p q : ℕ) :
    initialSegment n p ⊆ initialSegment n q ∨
      initialSegment n q ⊆ initialSegment n p := by
  rcases le_total p q with h | h
  · exact Or.inl (fun _ hx => lt_of_lt_of_le hx h)
  · exact Or.inr (fun _ hx => lt_of_lt_of_le hx h)

theorem coordinateCompression_neighborhood_card_le {n : ℕ}
    (hLower : ∀ (S : Set (BinaryWord n)) (r : ℕ),
      Nat.card (integerNeighborhood (initialSegment n (Nat.card S)) r) ≤
        Nat.card (integerNeighborhood S r))
    (hClosure : ∀ m r : ℕ, ∃ q : ℕ,
      integerNeighborhood (initialSegment n m) r = initialSegment n q)
    (i : Fin (n + 1)) (A : Set (BinaryWord (n + 1))) (r : ℕ) :
    Nat.card (integerNeighborhood (coordinateCompression i A) r) ≤
      Nat.card (integerNeighborhood A r) := by
  by_cases hr : r = 0
  · subst r
    rw [integerNeighborhood_zero, integerNeighborhood_zero, coordinateCompression_card]
  · have hpos : 0 < r := Nat.pos_of_ne_zero hr
    have hsection (b : Fin 2) :
        Nat.card (coordinateSection i (integerNeighborhood (coordinateCompression i A) r) b) ≤
          Nat.card (coordinateSection i (integerNeighborhood A r) b) := by
      rw [coordinateSection_integerNeighborhood i _ b r hpos,
        coordinateSection_integerNeighborhood i _ b r hpos,
        coordinateSection_compression, coordinateSection_compression]
      obtain ⟨p, hp⟩ := hClosure (Nat.card (coordinateSection i A b)) r
      obtain ⟨q, hq⟩ := hClosure
        (Nat.card (coordinateSection i A (Equiv.swap 0 1 b))) (r - 1)
      exact card_union_le_of_nested _ _ _ _ (by rw [hp, hq]; exact initialSegment_nested n p q)
        (hLower (coordinateSection i A b) r)
        (hLower (coordinateSection i A (Equiv.swap 0 1 b)) (r - 1))
    rw [coordinateSection_card i (integerNeighborhood (coordinateCompression i A) r),
      coordinateSection_card i (integerNeighborhood A r)]
    exact Nat.add_le_add (hsection 0) (hsection 1)

end NumStability.HDP.Combinatorics.Hypercube

end
