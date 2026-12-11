import ComputationalMathematics.HDP.Combinatorics.FiniteSubsetNeighborhoods
import ComputationalMathematics.HDP.Combinatorics.Hypercube.SimplicialOrder
import ComputationalMathematics.HDP.Combinatorics.SetFamily.SimplicialNeighborhoods
import ComputationalMathematics.HDP.Metric.Hamming.IntegerNeighborhoods
import Mathlib.Tactic

/-!
# Neighborhoods of simplicial binary-word prefixes

The support equivalence identifies literal Hamming counts with finite-subset
difference counts and transports every neighborhood witness in both directions.
Actual simplicial prefixes have simplicial neighborhoods at every natural
integer radius, including zero.

Main results: `integerNeighborhood_wordInitial`,
`integerNeighborhood_initialSegment_eq_prefix`. No isoperimetric premise occurs.
-/

noncomputable section
open scoped Classical BigOperators
namespace NumStability.HDP.Combinatorics.Hypercube
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming.RadiusBridge
open NumStability.Combinatorics.FiniteSubsetNeighborhoods
theorem support_differenceCount {n : ℕ} (x y : BinaryWord n) :
    differenceCount (support x) (support y) = hammingDist x y := by
  have hd : Disjoint (support x \ support y) (support y \ support x) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  rw [differenceCount, ← Finset.card_union_of_disjoint hd]
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff, support,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hbit (a b : Fin 2) :
      ((a = 1 ∧ ¬ b = 1) ∨ (b = 1 ∧ ¬ a = 1)) ↔ a ≠ b := by
    fin_cases a <;> fin_cases b <;> decide
  exact hbit (x i) (y i)
theorem integer_oneStep_support_preimage {n : ℕ} (F : Set (Finset (Fin n))) :
    integerNeighborhood (support ⁻¹' F) 1 = support ⁻¹' oneStep F := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨support y, hy, (support_differenceCount x y).symm ▸ hxy⟩
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨y, rfl⟩ := support_surjective n s
    exact ⟨y, hs, (support_differenceCount x y) ▸ hxs⟩
end NumStability.HDP.Combinatorics.Hypercube
namespace NumStability.HDP.Combinatorics.Hypercube.PrefixNeighborhood
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming.RadiusBridge
open NumStability.Combinatorics.FiniteSubsetNeighborhoods
open NumStability.Combinatorics.SetFamily.Lexicographic
open NumStability.Combinatorics.SetFamily.Simplicial

/-- A set of binary words is initial when it is closed downward under the simplicial order
`simplicialLT`. -/
def WordInitial {n : ℕ} (A : Set (BinaryWord n)) : Prop :=
  ∀ x ∈ A, ∀ y : BinaryWord n, simplicialLT y x → y ∈ A

lemma bit_eq_iff_one (a b : Fin 2) : a = b ↔ (a = 1 ↔ b = 1) := by
  fin_cases a <;> fin_cases b <;> decide

lemma lexEarlier_support_iff {n : ℕ} (x y : BinaryWord n) :
    lexEarlier x y ↔ SetLexEarlier (support x) (support y) := by
  constructor
  · rintro ⟨j, hbefore, hxj, hyj⟩
    refine ⟨j, ?_, ?_, ?_⟩
    · simp [support, hxj]
    · simp [support, hyj]
    · intro i hi
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hbefore i hi]
  · rintro ⟨j, hxj, hyj, hbefore⟩
    have hx : x j = 1 := by simpa [support] using hxj
    have hy : y j ≠ 1 := by simpa [support] using hyj
    have hzero (b : Fin 2) : b ≠ 1 → b = 0 := by fin_cases b <;> decide
    refine ⟨j, ?_, hx, hzero (y j) hy⟩
    intro i hi
    apply (bit_eq_iff_one (x i) (y i)).mpr
    simpa [support] using hbefore i hi

lemma simplicialLT_support_iff {n : ℕ} (x y : BinaryWord n) :
    simplicialLT x y ↔
      (support x).card < (support y).card ∨
        ((support x).card = (support y).card ∧ SetLexEarlier (support x) (support y)) := by
  simp only [simplicialLT, weight, lexEarlier_support_iff]

theorem support_image_initial {n : ℕ} {A : Set (BinaryWord n)} (hA : WordInitial A) :
    SimplicialInitial (support '' A) := by
  rintro S ⟨x, hx, rfl⟩ T hT
  obtain ⟨y, rfl⟩ := NumStability.HDP.Combinatorics.Hypercube.support_surjective n T
  exact ⟨y, hA x hx y ((simplicialLT_support_iff y x).mpr hT), rfl⟩

theorem support_preimage_initial {n : ℕ} {F : Set (Finset (Fin n))}
    (hF : SimplicialInitial F) : WordInitial (support ⁻¹' F) := by
  intro x hx y hyx
  exact hF (support x) hx (support y) ((simplicialLT_support_iff y x).mp hyx)

theorem support_preimage_image {n : ℕ} (A : Set (BinaryWord n)) :
    support ⁻¹' (support '' A) = A := by
  ext x
  constructor
  · rintro ⟨y, hy, hsupport⟩
    have hyx : y = x := NumStability.HDP.Combinatorics.Hypercube.support_injective n hsupport
    simpa only [hyx] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem oneStep_wordInitial {n : ℕ} {A : Set (BinaryWord n)} (hA : WordInitial A) :
    WordInitial (integerNeighborhood A 1) := by
  have heq : integerNeighborhood A 1 = support ⁻¹' oneStep (support '' A) := by
    calc
      _ = integerNeighborhood (support ⁻¹' (support '' A)) 1 :=
        congrArg (fun B : Set (BinaryWord n) => integerNeighborhood B 1)
          (support_preimage_image A).symm
      _ = _ := NumStability.HDP.Combinatorics.Hypercube.integer_oneStep_support_preimage _
  rw [heq]
  exact support_preimage_initial (oneStep_simplicialInitial (support_image_initial hA))

theorem integerNeighborhood_wordInitial {n : ℕ} {A : Set (BinaryWord n)}
    (hA : WordInitial A) (k : ℕ) : WordInitial (integerNeighborhood A k) := by
  induction k with
  | zero => simpa only [integerNeighborhood_zero] using hA
  | succ k hk =>
      have h := oneStep_wordInitial hk
      simpa only [integerNeighborhood_integerNeighborhood, Nat.add_comm 1 k,
        Nat.succ_eq_add_one] using h

theorem initialSegment_wordInitial (n m : ℕ) : WordInitial (initialSegment n m) := by
  intro x hx y hyx
  exact SimplicialOrder.initialSegment_downward hyx hx

theorem wordInitial_eq_prefix {n : ℕ} {A : Set (BinaryWord n)} (hA : WordInitial A) :
    ∃ q : ℕ, A = initialSegment n q := by
  classical
  by_cases hne : A.Nonempty
  · obtain ⟨a, ha, hmax⟩ := Set.exists_max_image A simplicialRank (Set.toFinite A) hne
    refine ⟨simplicialRank a + 1, ?_⟩
    ext x
    change x ∈ A ↔ simplicialRank x < simplicialRank a + 1
    constructor
    · intro hx
      have h := hmax x hx
      omega
    · intro hx
      have hle : simplicialRank x ≤ simplicialRank a := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hA a ha x ((SimplicialOrder.simplicialRank_lt_iff x a).mp hlt)
      · have hxa : x = a := SimplicialOrder.simplicialRank_injective n heq
        simpa only [hxa] using ha
  · refine ⟨0, ?_⟩
    have hzero : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    ext x
    simp [hzero, initialSegment]

theorem integerNeighborhood_initialSegment_eq_prefix (n m k : ℕ) :
    ∃ q : ℕ, integerNeighborhood (initialSegment n m) k = initialSegment n q :=
  wordInitial_eq_prefix (integerNeighborhood_wordInitial (initialSegment_wordInitial n m) k)

end NumStability.HDP.Combinatorics.Hypercube.PrefixNeighborhood

end
