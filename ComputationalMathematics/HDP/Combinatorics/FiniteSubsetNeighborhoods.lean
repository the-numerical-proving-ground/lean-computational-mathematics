import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

/-!
# One-step neighborhoods of finite subset families

Literal symmetric-difference counts, witnessed one-step neighborhoods, and
punctured complete layers and distinguished-coordinate stars. The sharp degree
guards and the two-coordinate singleton replacement case are retained.

Main results: `oneStep_weightBall_puncture`, `oneStep_middleStar_puncture`.
This module has no binary-word or source-correspondence dependency.
-/

noncomputable section
open scoped Classical BigOperators
namespace NumStability.Combinatorics.FiniteSubsetNeighborhoods
variable {α : Type*} [DecidableEq α]

/-- The size of the symmetric difference of the finite sets `s` and `t`. -/
def differenceCount (s t : Finset α) : ℕ := (s \ t).card + (t \ s).card

/-- The finite sets that differ from some member of `F` in at most one element. -/
def oneStep (F : Set (Finset α)) : Set (Finset α) :=
  {t | ∃ s ∈ F, differenceCount t s ≤ 1}

@[simp] theorem differenceCount_self (s : Finset α) : differenceCount s s = 0 := by
  simp [differenceCount]

theorem differenceCount_comm (s t : Finset α) : differenceCount s t = differenceCount t s := by
  simp only [differenceCount, Nat.add_comm]

theorem differenceCount_erase (s : Finset α) (i : α) (hi : i ∈ s) :
    differenceCount s (s.erase i) = 1 := by
  have h₁ : s \ s.erase i = {i} := by ext j; simp; grind
  have h₂ : s.erase i \ s = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset i s)
  simp [differenceCount, h₁, h₂]

theorem near_card_le {s t : Finset α} (h : differenceCount s t ≤ 1) :
    s.card ≤ t.card + 1 := by
  have h₁ := Finset.card_le_card_sdiff_add_card (s := s) (t := t)
  dsimp [differenceCount] at h
  omega

theorem subset_of_near_card_lt {s t : Finset α}
    (h : differenceCount s t ≤ 1) (hts : t.card < s.card) : t ⊆ s := by
  have h₁ := Finset.card_sdiff_add_card_inter s t
  have h₂ := Finset.card_sdiff_add_card_inter t s
  have hc : (s ∩ t).card = (t ∩ s).card := congrArg Finset.card (Finset.inter_comm s t)
  have hz : (t \ s).card = 0 := by dsimp [differenceCount] at h; omega
  exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hz)

theorem oneStep_mono {F G : Set (Finset α)} (h : F ⊆ G) : oneStep F ⊆ oneStep G := by
  rintro t ⟨s, hs, hts⟩
  exact ⟨s, h hs, hts⟩

theorem predecessor_ne {d : ℕ} (hd : 1 ≤ d) (t b : Finset α)
    (ht : t.card = d + 1) :
    ∃ s : Finset α, s ⊆ t ∧ s.card = d ∧ s ≠ b ∧ differenceCount t s ≤ 1 := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  have hci : (t.erase i).card = d := by have := Finset.card_erase_add_one hi; omega
  have hcj : (t.erase j).card = d := by have := Finset.card_erase_add_one hj; omega
  have hne : t.erase i ≠ t.erase j := fun h => hij ((Finset.erase_inj t hi).mp h)
  by_cases hb : t.erase i = b
  · refine ⟨t.erase j, Finset.erase_subset j t, hcj, ?_, ?_⟩
    · intro h; exact hne (hb.trans h.symm)
    · exact (differenceCount_erase t j hj).le
  · exact ⟨t.erase i, Finset.erase_subset i t, hci, hb, (differenceCount_erase t i hi).le⟩

theorem star_predecessor_ne {d : ℕ} (hd : 2 ≤ d) (p : α) (t b : Finset α)
    (ht : t.card = d + 1) (hp : p ∈ t) :
    ∃ s : Finset α, s ⊆ t ∧ s.card = d ∧ p ∈ s ∧ s ≠ b ∧ differenceCount t s ≤ 1 := by
  have hct : (t.erase p).card = d := by have := Finset.card_erase_add_one hp; omega
  obtain ⟨i, hi, j, hj, hij⟩ :=
    Finset.one_lt_card.mp (show 1 < (t.erase p).card by omega)
  have hiT := (Finset.mem_erase.mp hi).2
  have hjT := (Finset.mem_erase.mp hj).2
  have hpi : p ∈ t.erase i := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, hp⟩
  have hpj : p ∈ t.erase j := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hp⟩
  have hci : (t.erase i).card = d := by have := Finset.card_erase_add_one hiT; omega
  have hcj : (t.erase j).card = d := by have := Finset.card_erase_add_one hjT; omega
  have hne : t.erase i ≠ t.erase j := fun h => hij ((Finset.erase_inj t hiT).mp h)
  by_cases hb : t.erase i = b
  · refine ⟨t.erase j, Finset.erase_subset j t, hcj, hpj, ?_, ?_⟩
    · intro h; exact hne (hb.trans h.symm)
    · exact (differenceCount_erase t j hjT).le
  · exact ⟨t.erase i, Finset.erase_subset i t, hci, hpi, hb,
      (differenceCount_erase t i hiT).le⟩

theorem oneStep_weightBall_puncture {d : ℕ} (hd : 1 ≤ d) (b : Finset α)
    (hb : b.card = d) :
    oneStep ({s : Finset α | s.card ≤ d} \ {b}) =
      oneStep {s : Finset α | s.card ≤ d} := by
  apply Set.Subset.antisymm (oneStep_mono (by intro s hs; exact hs.1))
  rintro t ⟨s, hs, hts⟩
  have hsc : s.card ≤ d := hs
  have htd : t.card ≤ d + 1 := (near_card_le hts).trans (by omega)
  by_cases hsmall : t.card ≤ d
  · by_cases htb : t = b
    · subst t
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < b.card by omega)
      have hci := Finset.card_erase_add_one hi
      refine ⟨b.erase i, ⟨by change (b.erase i).card ≤ d; omega, ?_⟩,
        (differenceCount_erase b i hi).le⟩
      simpa only [Set.mem_singleton_iff] using
        (show b.erase i ≠ b from fun h => by have := congrArg Finset.card h; omega)
    · exact ⟨t, ⟨hsmall, by simpa only [Set.mem_singleton_iff] using htb⟩, by simp⟩
  · obtain ⟨u, _, huc, hub, htu⟩ := predecessor_ne hd t b (by omega)
    exact ⟨u, ⟨huc.le, by simpa only [Set.mem_singleton_iff] using hub⟩, htu⟩

theorem oneStep_middleStar_puncture {d : ℕ} (hd : 2 ≤ d) (p : α) (b : Finset α)
    (hb : b.card = d) (_hpb : p ∈ b) :
    oneStep ({s : Finset α | s.card < d ∨ (s.card = d ∧ p ∈ s)} \ {b}) =
      oneStep {s : Finset α | s.card < d ∨ (s.card = d ∧ p ∈ s)} := by
  apply Set.Subset.antisymm (oneStep_mono (by intro s hs; exact hs.1))
  rintro t ⟨s, hs, hts⟩
  have hsc : s.card ≤ d := by rcases hs with h | ⟨h, _⟩ <;> omega
  have htd : t.card ≤ d + 1 := (near_card_le hts).trans (by omega)
  by_cases hsmall : t.card ≤ d
  · by_cases hg : (t.card < d ∨ (t.card = d ∧ p ∈ t)) ∧ t ≠ b
    · exact ⟨t, ⟨hg.1, by simpa only [Set.mem_singleton_iff] using hg.2⟩, by simp⟩
    have htc : t.card = d := by
      by_contra hne
      have hlt : t.card < d := by omega
      apply hg
      refine ⟨Or.inl hlt, ?_⟩
      intro heq; have := congrArg Finset.card heq; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
    have hci := Finset.card_erase_add_one hi
    refine ⟨t.erase i, ⟨Or.inl (by omega), ?_⟩,
      (differenceCount_erase t i hi).le⟩
    simp only [Set.mem_singleton_iff]
    intro heq; have := congrArg Finset.card heq; omega
  · have htc : t.card = d + 1 := by omega
    have hst : s ⊆ t := subset_of_near_card_lt hts (by omega)
    have hsp : p ∈ s := by
      rcases hs with h | ⟨_, hp⟩
      · have := near_card_le hts; omega
      · exact hp
    obtain ⟨u, _, huc, hpu, hub, htu⟩ := star_predecessor_ne hd p t b htc (hst hsp)
    exact ⟨u, ⟨Or.inr ⟨huc, hpu⟩,
      by simpa only [Set.mem_singleton_iff] using hub⟩, htu⟩

theorem oneStep_weightBall_subset_replacement {d : ℕ} (hd : 1 ≤ d)
    (a b : Finset α) (hb : b.card = d) :
    oneStep {s : Finset α | s.card ≤ d} ⊆
      oneStep (({s : Finset α | s.card ≤ d} \ {b}) ∪ {a}) := by
  rw [← oneStep_weightBall_puncture hd b hb]
  exact oneStep_mono Set.subset_union_left

theorem oneStep_middleStar_subset_replacement {d : ℕ} (hd : 2 ≤ d)
    (p : α) (a b : Finset α) (hb : b.card = d) (hpb : p ∈ b) :
    oneStep {s : Finset α | s.card < d ∨ (s.card = d ∧ p ∈ s)} ⊆
      oneStep (({s : Finset α | s.card < d ∨ (s.card = d ∧ p ∈ s)} \ {b}) ∪ {a}) := by
  rw [← oneStep_middleStar_puncture hd p b hb hpb]
  exact oneStep_mono Set.subset_union_left

end NumStability.Combinatorics.FiniteSubsetNeighborhoods

namespace NumStability.Combinatorics.FiniteSubsetNeighborhoods
variable {α : Type*} [DecidableEq α]

theorem oneStep_empty_singleton_full [Fintype α] (hα : Fintype.card α = 2) (i : α) :
    oneStep ({∅, {i}} : Set (Finset α)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  by_cases ht : t.card ≤ 1
  · exact ⟨∅, by simp, by simpa [differenceCount] using ht⟩
  · have htc : t.card = 2 := by
      have := Finset.card_le_card (Finset.subset_univ t)
      simp only [Finset.card_univ, hα] at this
      omega
    have heq : t = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ t) (by simp [hα, htc])
    subst t
    refine ⟨{i}, by simp, ?_⟩
    simp [differenceCount, Finset.card_sdiff, hα]

omit [DecidableEq α] in

theorem middleStar_one_eq (p : α) :
    {s : Finset α | s.card < 1 ∨ (s.card = 1 ∧ p ∈ s)} = {∅, {p}} := by
  ext s
  constructor
  · rintro (h | ⟨hc, hp⟩)
    · have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [he]
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
      subst s
      simp only [Finset.mem_singleton] at hp
      subst i
      simp
  · intro hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> simp

theorem oneStep_middleStar_one_replacement [Fintype α]
    (hα : Fintype.card α = 2) (p q : α) :
    oneStep (({s : Finset α | s.card < 1 ∨ (s.card = 1 ∧ p ∈ s)} \ {{p}}) ∪ {{q}})
      = Set.univ := by
  rw [middleStar_one_eq]
  have heq : (({∅, {p}} : Set (Finset α)) \ {{p}}) ∪ {{q}} = {∅, {q}} := by
    ext s
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hp : (∅ : Finset α) ≠ {p} := by simp
    grind
  rw [heq]
  exact oneStep_empty_singleton_full hα q

end NumStability.Combinatorics.FiniteSubsetNeighborhoods

end
