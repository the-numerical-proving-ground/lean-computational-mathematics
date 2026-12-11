import ComputationalMathematics.HDP.Combinatorics.FiniteSubsetNeighborhoods
import ComputationalMathematics.HDP.Combinatorics.Hypercube.PrefixNeighborhoods
import ComputationalMathematics.HDP.Combinatorics.Hypercube.SimplicialOrder
import Mathlib.Tactic

/-!
# Central replacements and punctured binary-word families

Puncturing a top-layer word is invisible at positive integer radii for complete
weight balls and distinguished-coordinate middle stars, with their exact guards.
The small one- and two-dimensional replacement cases are proved separately.

Actual adjacent coordinate-opposite gaps classify their preceding prefix as a
central ball or star. This yields positive-radius neighborhood inclusion after
the exceptional replacement, under explicit structural hypotheses.

Main result: `adjacent_opposite_prefix_neighborhood_subset_swap`. No minimizer
or same-dimensional isoperimetric conclusion is an input.
-/

noncomputable section
open scoped Classical BigOperators
namespace NumStability.HDP.Combinatorics.Hypercube.Puncture
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming
open NumStability.HDP.Metric.Hamming.RadiusBridge
open NumStability.Combinatorics.FiniteSubsetNeighborhoods

theorem pullback_puncture_oneStep {n : ℕ} (F : Set (Finset (Fin n)))
    (b : BinaryWord n)
    (h : oneStep (F \ {support b}) = oneStep F) :
    integerNeighborhood ((support ⁻¹' F) \ {b}) 1 =
      integerNeighborhood (support ⁻¹' F) 1 := by
  have hp : support ⁻¹' (F \ {support b}) = (support ⁻¹' F) \ {b} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff,
      (support_injective n).eq_iff]
  rw [← hp, integer_oneStep_support_preimage, h, integer_oneStep_support_preimage]

theorem weightBall_puncture_oneStep {n d : ℕ} (hd : 1 ≤ d)
    (b : BinaryWord n) (hb : weight b = d) :
    integerNeighborhood ({x : BinaryWord n | weight x ≤ d} \ {b}) 1 =
      integerNeighborhood {x : BinaryWord n | weight x ≤ d} 1 := by
  simpa only [Set.preimage_ofPred_eq, weight] using
    pullback_puncture_oneStep {s : Finset (Fin n) | s.card ≤ d} b
      (oneStep_weightBall_puncture hd (support b) hb)

theorem middleStar_puncture_oneStep {n d : ℕ} (hd : 2 ≤ d)
    (p : Fin n) (b : BinaryWord n) (hb : weight b = d) (_hpb : p ∈ support b) :
    integerNeighborhood
      ({x : BinaryWord n | weight x < d ∨ (weight x = d ∧ p ∈ support x)} \ {b}) 1 =
      integerNeighborhood
        {x : BinaryWord n | weight x < d ∨ (weight x = d ∧ p ∈ support x)} 1 := by
  simpa only [Set.preimage_ofPred_eq, weight] using
    pullback_puncture_oneStep
      {s : Finset (Fin n) | s.card < d ∨ (s.card = d ∧ p ∈ s)} b
      (oneStep_middleStar_puncture hd p (support b) hb _hpb)

theorem integerNeighborhood_mono {n : ℕ} {A B : Set (BinaryWord n)}
    (h : A ⊆ B) (k : ℕ) : integerNeighborhood A k ⊆ integerNeighborhood B k := by
  rintro x ⟨y, hy, hxy⟩
  exact ⟨y, h hy, hxy⟩

theorem positive_radius_eq_of_oneStep_eq {n : ℕ} (A B : Set (BinaryWord n))
    (h : integerNeighborhood A 1 = integerNeighborhood B 1) (k : ℕ) (hk : 1 ≤ k) :
    integerNeighborhood A k = integerNeighborhood B k := by
  calc
    integerNeighborhood A k = integerNeighborhood (integerNeighborhood A 1) (k - 1) := by
      rw [integerNeighborhood_integerNeighborhood]
      congr 1
      omega
    _ = integerNeighborhood (integerNeighborhood B 1) (k - 1) := by rw [h]
    _ = integerNeighborhood B k := by
      rw [integerNeighborhood_integerNeighborhood]
      congr 1
      omega

theorem weightBall_puncture_positive_radius {n d : ℕ} (hd : 1 ≤ d)
    (b : BinaryWord n) (hb : weight b = d) (k : ℕ) (hk : 1 ≤ k) :
    integerNeighborhood ({x : BinaryWord n | weight x ≤ d} \ {b}) k =
      integerNeighborhood {x : BinaryWord n | weight x ≤ d} k :=
  positive_radius_eq_of_oneStep_eq _ _ (weightBall_puncture_oneStep hd b hb) k hk

theorem middleStar_puncture_positive_radius {n d : ℕ} (hd : 2 ≤ d)
    (p : Fin n) (b : BinaryWord n) (hb : weight b = d) (hpb : p ∈ support b)
    (k : ℕ) (hk : 1 ≤ k) :
    integerNeighborhood
      ({x : BinaryWord n | weight x < d ∨ (weight x = d ∧ p ∈ support x)} \ {b}) k =
      integerNeighborhood
        {x : BinaryWord n | weight x < d ∨ (weight x = d ∧ p ∈ support x)} k :=
  positive_radius_eq_of_oneStep_eq _ _ (middleStar_puncture_oneStep hd p b hb hpb) k hk

theorem weightBall_neighborhood_subset_replacement {n d : ℕ} (hd : 1 ≤ d)
    (a b : BinaryWord n) (hb : weight b = d) (k : ℕ) (hk : 1 ≤ k) :
    integerNeighborhood {x : BinaryWord n | weight x ≤ d} k ⊆
      integerNeighborhood (({x : BinaryWord n | weight x ≤ d} \ {b}) ∪ {a}) k := by
  rw [← weightBall_puncture_positive_radius hd b hb k hk]
  exact integerNeighborhood_mono Set.subset_union_left k

theorem middleStar_neighborhood_subset_replacement {n d : ℕ} (hd : 2 ≤ d)
    (p : Fin n) (a b : BinaryWord n) (hb : weight b = d) (hpb : p ∈ support b)
    (k : ℕ) (hk : 1 ≤ k) :
    integerNeighborhood
      {x : BinaryWord n | weight x < d ∨ (weight x = d ∧ p ∈ support x)} k ⊆
      integerNeighborhood
        (({x : BinaryWord n | weight x < d ∨ (weight x = d ∧ p ∈ support x)} \ {b}) ∪ {a}) k := by
  rw [← middleStar_puncture_positive_radius hd p b hb hpb k hk]
  exact integerNeighborhood_mono Set.subset_union_left k

theorem dimension_one_neighborhood_full (A : Set (BinaryWord 1)) (hA : A.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) : integerNeighborhood A k = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨a, ha⟩ := hA
  refine ⟨a, ha, ?_⟩
  have h : hammingDist x a ≤ 1 := by
    simpa only [Fintype.card_fin] using (hammingDist_le_card_fintype (x := x) (y := a))
  exact h.trans hk

theorem dimension_one_zero_ball_replacement (a b : BinaryWord 1) (_hb : weight b = 0)
    (k : ℕ) (hk : 1 ≤ k) :
    integerNeighborhood {x : BinaryWord 1 | weight x ≤ 0} k ⊆
      integerNeighborhood (({x : BinaryWord 1 | weight x ≤ 0} \ {b}) ∪ {a}) k := by
  rw [dimension_one_neighborhood_full
    (({x : BinaryWord 1 | weight x ≤ 0} \ {b}) ∪ {a})
    ⟨a, Or.inr (Set.mem_singleton a)⟩ k hk]
  exact Set.subset_univ _

end NumStability.HDP.Combinatorics.Hypercube.Puncture

namespace NumStability.HDP.Combinatorics.Hypercube.Puncture
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming.RadiusBridge
open NumStability.Combinatorics.FiniteSubsetNeighborhoods

theorem integer_oneStep_full_of_support_full {n : ℕ} (F : Set (Finset (Fin n)))
    (h : oneStep F = Set.univ) :
    integerNeighborhood (support ⁻¹' F) 1 = Set.univ := by
  rw [integer_oneStep_support_preimage, h]
  rfl

theorem dimension_two_star_replacement_oneStep (p : Fin 2) (a b : BinaryWord 2)
    (hb : weight b = 1) (hpb : p ∈ support b) (ha : weight a = 1) :
    integerNeighborhood
      (({x : BinaryWord 2 | weight x < 1 ∨ (weight x = 1 ∧ p ∈ support x)} \ {b}) ∪ {a}) 1
        = Set.univ := by
  have hsb : support b = {p} := by
    apply (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpb) ?_).symm
    simpa only [Finset.card_singleton, weight] using hb.le
  obtain ⟨q, hsa⟩ := Finset.card_eq_one.mp (show (support a).card = 1 from ha)
  let F : Set (Finset (Fin 2)) := {s | s.card < 1 ∨ (s.card = 1 ∧ p ∈ s)}
  let J : Set (Finset (Fin 2)) := (F \ {{p}}) ∪ {{q}}
  have hpre : support ⁻¹' J =
      (({x : BinaryWord 2 | weight x < 1 ∨ (weight x = 1 ∧ p ∈ support x)} \ {b}) ∪ {a}) := by
    ext x
    have hxb : support x = {p} ↔ x = b := by
      rw [← hsb]
      exact (support_injective 2).eq_iff
    have hxa : support x = {q} ↔ x = a := by
      rw [← hsa]
      exact (support_injective 2).eq_iff
    change (((support x).card < 1 ∨ ((support x).card = 1 ∧ p ∈ support x)) ∧
      support x ≠ {p}) ∨ support x = {q} ↔
      ((weight x < 1 ∨ (weight x = 1 ∧ p ∈ support x)) ∧ x ≠ b) ∨ x = a
    simp only [ne_eq, hxb, hxa, weight]
  rw [← hpre]
  exact integer_oneStep_full_of_support_full J
    (oneStep_middleStar_one_replacement (by decide : Fintype.card (Fin 2) = 2) p q)

theorem positive_radius_full_of_oneStep_full {n : ℕ} (A : Set (BinaryWord n))
    (hA : integerNeighborhood A 1 = Set.univ) (k : ℕ) (hk : 1 ≤ k) :
    integerNeighborhood A k = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ integerNeighborhood A 1 := hA.symm ▸ Set.mem_univ x
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨y, hy, hxy.trans hk⟩

theorem dimension_two_star_replacement_positive_radius (p : Fin 2)
    (a b : BinaryWord 2) (hb : weight b = 1) (hpb : p ∈ support b) (ha : weight a = 1)
    (k : ℕ) (hk : 1 ≤ k) :
    integerNeighborhood
      {x : BinaryWord 2 | weight x < 1 ∨ (weight x = 1 ∧ p ∈ support x)} k ⊆
      integerNeighborhood
        (({x : BinaryWord 2 | weight x < 1 ∨ (weight x = 1 ∧ p ∈ support x)} \ {b}) ∪ {a}) k := by
  rw [positive_radius_full_of_oneStep_full _
    (dimension_two_star_replacement_oneStep p a b hb hpb ha) k hk]
  exact Set.subset_univ _

end NumStability.HDP.Combinatorics.Hypercube.Puncture

namespace NumStability.HDP.Combinatorics.Hypercube.CentralGap
open NumStability.HDP.Coding
open NumStability.HDP.Combinatorics.Hypercube.Puncture

theorem adjacent_weight_gap_le_one {n : ℕ} (b a : BinaryWord n)
    (hgap : ∀ z : BinaryWord n, ¬ (simplicialLT b z ∧ simplicialLT z a)) :
    weight a ≤ weight b + 1 := by
  by_contra hnot
  have hlarge : weight b + 1 < weight a := by omega
  have hk : weight b + 1 ≤ n := (Nat.le_of_lt hlarge).trans (weight_le_dimension a)
  obtain ⟨z, hz⟩ := exists_word_weight n (weight b + 1) hk
  exact hgap z ⟨Or.inl (by omega), Or.inl (by omega)⟩

theorem prefix_ball_of_adjacent_weight_step {n : ℕ} (b a : BinaryWord n)
    (hgap : ∀ z : BinaryWord n, ¬ (simplicialLT b z ∧ simplicialLT z a))
    (hstep : weight a = weight b + 1) :
    {x : BinaryWord n | simplicialLT x a} = {x : BinaryWord n | weight x ≤ weight b} := by
  ext x
  change simplicialLT x a ↔ weight x ≤ weight b
  constructor
  · intro hxa
    by_contra hnot
    exact hgap x ⟨Or.inl (by omega), hxa⟩
  · intro hx
    exact Or.inl (by omega)

theorem first_bits_of_equal_weight_opposition {n : ℕ} (hn : 0 < n)
    (b a : BinaryWord n) (hba : simplicialLT b a) (heq : weight b = weight a)
    (hopp : ∀ i : Fin n, b i ≠ a i) :
    b ⟨0, hn⟩ = 1 ∧ a ⟨0, hn⟩ = 0 := by
  rcases hba with hlt | ⟨_, j, hbefore, hbj, haj⟩
  · omega
  · have hj : j = (⟨0, hn⟩ : Fin n) := by
      apply Fin.ext
      change j.val = 0
      by_contra hnot
      have hlt : (⟨0, hn⟩ : Fin n) < j := by
        change 0 < j.val
        omega
      exact hopp ⟨0, hn⟩ (hbefore ⟨0, hn⟩ hlt)
    exact ⟨by simpa only [hj] using hbj, by simpa only [hj] using haj⟩

theorem prefix_star_of_adjacent_equal_weight {n : ℕ} (hn : 0 < n)
    (b a : BinaryWord n)
    (hgap : ∀ z : BinaryWord n, ¬ (simplicialLT b z ∧ simplicialLT z a))
    (heq : weight b = weight a) (hb0 : b ⟨0, hn⟩ = 1) (ha0 : a ⟨0, hn⟩ = 0) :
    {x : BinaryWord n | simplicialLT x a} =
      {x : BinaryWord n | weight x < weight b ∨
        (weight x = weight b ∧ x ⟨0, hn⟩ = 1)} := by
  ext x
  constructor
  · intro hxa
    have hw : weight x ≤ weight a := weight_le_of_simplicialLT hxa
    rcases lt_or_eq_of_le hw with hlt | hxeq
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, ?_⟩
      have hbit (v : Fin 2) : v = 0 ∨ v = 1 := by fin_cases v <;> simp
      rcases hbit (x ⟨0, hn⟩) with hx0 | hx1
      · exact False.elim (hgap x ⟨Or.inr ⟨by omega,
          lexEarlier_zero_of_bits hn b x hb0 hx0⟩, hxa⟩)
      · exact hx1
  · rintro (hlt | ⟨hxeq, hx0⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, lexEarlier_zero_of_bits hn x a hx0 ha0⟩

theorem adjacent_opposite_prefix_classification {n : ℕ} (hn : 0 < n)
    (b a : BinaryWord n) (hba : simplicialLT b a)
    (hgap : ∀ z : BinaryWord n, ¬ (simplicialLT b z ∧ simplicialLT z a))
    (hopp : ∀ i : Fin n, b i ≠ a i) (hsum : weight b + weight a = n) :
    (∃ d : ℕ, n = 2 * d + 1 ∧ weight b = d ∧
      {x : BinaryWord n | simplicialLT x a} = {x : BinaryWord n | weight x ≤ d}) ∨
    (∃ d : ℕ, 1 ≤ d ∧ n = 2 * d ∧ weight b = d ∧ b ⟨0, hn⟩ = 1 ∧
      {x : BinaryWord n | simplicialLT x a} =
        {x : BinaryWord n | weight x < d ∨ (weight x = d ∧ x ⟨0, hn⟩ = 1)}) := by
  have hwle : weight b ≤ weight a := weight_le_of_simplicialLT hba
  have hwgap : weight a ≤ weight b + 1 := adjacent_weight_gap_le_one b a hgap
  by_cases heq : weight b = weight a
  · have hbits := first_bits_of_equal_weight_opposition hn b a hba heq hopp
    refine Or.inr ⟨weight b, by omega, by omega, rfl, hbits.1, ?_⟩
    exact prefix_star_of_adjacent_equal_weight hn b a hgap heq hbits.1 hbits.2
  · have hstep : weight a = weight b + 1 := by omega
    exact Or.inl ⟨weight b, by omega, rfl, prefix_ball_of_adjacent_weight_step b a hgap hstep⟩

theorem adjacent_opposite_prefix_classification_support {n : ℕ} (hn : 0 < n)
    (b a : BinaryWord n) (hba : simplicialLT b a)
    (hgap : ∀ z : BinaryWord n, ¬ (simplicialLT b z ∧ simplicialLT z a))
    (hopp : ∀ i : Fin n, b i ≠ a i) (hsum : weight b + weight a = n) :
    (∃ d : ℕ, n = 2 * d + 1 ∧ weight b = d ∧
      {x : BinaryWord n | simplicialLT x a} = {x : BinaryWord n | weight x ≤ d}) ∨
    (∃ d : ℕ, 1 ≤ d ∧ n = 2 * d ∧ weight b = d ∧ ⟨0, hn⟩ ∈ support b ∧
      {x : BinaryWord n | simplicialLT x a} =
        {x : BinaryWord n | weight x < d ∨ (weight x = d ∧ ⟨0, hn⟩ ∈ support x)}) := by
  rcases adjacent_opposite_prefix_classification hn b a hba hgap hopp hsum with hodd | heven
  · exact Or.inl hodd
  · obtain ⟨d, hd, hnD, hbD, hb0, hprefix⟩ := heven
    refine Or.inr ⟨d, hd, hnD, hbD, ?_, ?_⟩
    · simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and] using hb0
    · simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and] using hprefix

end NumStability.HDP.Combinatorics.Hypercube.CentralGap

namespace NumStability.HDP.Combinatorics.Hypercube.CentralGap
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming.RadiusBridge
open NumStability.HDP.Combinatorics.Hypercube.Puncture

theorem adjacent_opposite_prefix_neighborhood_subset_swap {n : ℕ} (hn : 0 < n)
    (b a : BinaryWord n) (hba : simplicialLT b a)
    (hgap : ∀ z : BinaryWord n, ¬ (simplicialLT b z ∧ simplicialLT z a))
    (hopp : ∀ i : Fin n, b i ≠ a i) (hsum : weight b + weight a = n)
    (k : ℕ) (hk : 1 ≤ k) :
    integerNeighborhood {x : BinaryWord n | simplicialLT x a} k ⊆
      integerNeighborhood (({x : BinaryWord n | simplicialLT x a} \ {b}) ∪ {a}) k := by
  rcases adjacent_opposite_prefix_classification_support hn b a hba hgap hopp hsum with
    ⟨d, hnD, hbD, hprefix⟩ | ⟨d, hd, hnD, hbD, hpb, hprefix⟩
  · by_cases hd0 : d = 0
    · rw [hd0] at hnD hbD hprefix
      have hn1 : n = 1 := by omega
      cases hn1
      rw [hprefix]
      exact dimension_one_zero_ball_replacement a b hbD k hk
    · have hd : 1 ≤ d := by omega
      rw [hprefix]
      exact weightBall_neighborhood_subset_replacement hd a b hbD k hk
  · by_cases hd1 : d = 1
    · rw [hd1] at hnD hbD hprefix
      have hn2 : n = 2 := by omega
      cases hn2
      have haD : weight a = 1 := by omega
      rw [hprefix]
      exact dimension_two_star_replacement_positive_radius ⟨0, hn⟩ a b hbD hpb haD k hk
    · have hd2 : 2 ≤ d := by omega
      rw [hprefix]
      exact middleStar_neighborhood_subset_replacement hd2 ⟨0, hn⟩ a b hbD hpb k hk

end NumStability.HDP.Combinatorics.Hypercube.CentralGap

end
