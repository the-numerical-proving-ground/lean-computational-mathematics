import ComputationalMathematics.HDP.Metric.Hamming.Neighborhoods
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Integer and normalized real Hamming neighborhoods

The integer radius is the floor of the actual scaled real radius. This is only
a rescaling bridge; the isoperimetric comparison remains an explicit premise.
-/

noncomputable section
namespace NumStability.HDP.Metric.Hamming.RadiusBridge
open NumStability.HDP.Coding

/-- A witnessed neighborhood in the actual disagreement-count metric. -/
def integerNeighborhood {n : ℕ} (A : Set (BinaryWord n)) (k : ℕ) :
    Set (BinaryWord n) :=
  {x | ∃ y ∈ A, hammingDist x y ≤ k}

theorem normalizedDistance_le_iff_floor {n : ℕ} (hn : 0 < n)
    (x y : BinaryWord n) (r : ℝ) (hr : 0 ≤ r) :
    normalizedDistance x y ≤ r ↔ hammingDist x y ≤ Nat.floor ((n : ℝ) * r) := by
  rw [normalizedDistance_le_iff_raw hn]
  exact (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) hr)).symm

/-- This equality includes the empty set and every closed boundary. -/
theorem closedNeighborhood_eq_integer {n : ℕ} (hn : 0 < n)
    (A : Set (BinaryWord n)) (r : ℝ) (hr : 0 ≤ r) :
    closedNeighborhood A r = integerNeighborhood A (Nat.floor ((n : ℝ) * r)) := by
  ext x
  simp only [closedNeighborhood, integerNeighborhood, Set.mem_ofPred_eq,
    normalizedDistance_le_iff_floor hn x _ r hr]

@[simp] theorem integerNeighborhood_empty (n k : ℕ) :
    integerNeighborhood (∅ : Set (BinaryWord n)) k = ∅ := by
  ext x
  simp [integerNeighborhood]

@[simp] theorem integerNeighborhood_zero {n : ℕ} (A : Set (BinaryWord n)) :
    integerNeighborhood A 0 = A := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have heq : x = y := eq_of_hammingDist_eq_zero (Nat.eq_zero_of_le_zero hxy)
    simpa only [heq] using hy
  · intro hx
    exact ⟨x, hx, by simp⟩

@[simp] theorem closedNeighborhood_zero {n : ℕ} (hn : 0 < n)
    (A : Set (BinaryWord n)) : closedNeighborhood A 0 = A := by
  rw [closedNeighborhood_eq_integer hn A 0 le_rfl]
  simp

/-- An integer-radius comparison yields the actual normalized real-radius
comparison. No minimizer is constructed or assumed by its name. -/
theorem cardinal_comparison_all_real_of_all_integer {n : ℕ} (hn : 0 < n)
    (I A : Set (BinaryWord n))
    (h : ∀ k : ℕ, Nat.card (integerNeighborhood I k) ≤
      Nat.card (integerNeighborhood A k)) :
    ∀ r : ℝ, 0 ≤ r →
      Nat.card (closedNeighborhood I r) ≤ Nat.card (closedNeighborhood A r) := by
  intro r hr
  rw [closedNeighborhood_eq_integer hn I r hr,
    closedNeighborhood_eq_integer hn A r hr]
  exact h _

/-- Every natural radius occurs at its exact normalized real radius. -/
theorem integerNeighborhood_eq_closed {n : ℕ} (hn : 0 < n)
    (A : Set (BinaryWord n)) (k : ℕ) :
    integerNeighborhood A k = closedNeighborhood A ((k : ℝ) / (n : ℝ)) := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [closedNeighborhood_eq_integer hn A _ (by positivity)]
  have heq : (n : ℝ) * ((k : ℝ) / (n : ℝ)) = (k : ℝ) := by
    field_simp [hnR]
  rw [heq, Nat.floor_natCast]

/-- Integer and nonnegative real neighborhood comparisons are equivalent. -/
theorem cardinal_comparison_all_real_iff_all_integer {n : ℕ} (hn : 0 < n)
    (I A : Set (BinaryWord n)) :
    (∀ r : ℝ, 0 ≤ r →
      Nat.card (closedNeighborhood I r) ≤ Nat.card (closedNeighborhood A r)) ↔
    (∀ k : ℕ, Nat.card (integerNeighborhood I k) ≤
      Nat.card (integerNeighborhood A k)) := by
  constructor
  · intro h k
    rw [integerNeighborhood_eq_closed hn I k, integerNeighborhood_eq_closed hn A k]
    exact h _ (by positivity)
  · exact cardinal_comparison_all_real_of_all_integer hn I A

/-- Split the actual disagreement coordinates to realize any two-step integer
distance bound. The intermediate word is constructed coordinate by coordinate. -/
theorem exists_intermediate_word {n : ℕ} (x y : BinaryWord n) (k l : ℕ)
    (h : hammingDist x y ≤ k + l) :
    ∃ z : BinaryWord n, hammingDist x z ≤ k ∧ hammingDist z y ≤ l := by
  classical
  let D : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ y i)
  obtain ⟨S, hS, hcard⟩ :=
    Finset.exists_subset_card_eq (s := D) (Nat.min_le_right k D.card)
  let z : BinaryWord n := fun i => if i ∈ S then y i else x i
  have hSdiff {i : Fin n} (hi : i ∈ S) : x i ≠ y i :=
    (Finset.mem_filter.mp (hS hi)).2
  have hxz : hammingDist x z = S.card := by
    unfold hammingDist
    congr 1
    ext i
    by_cases hi : i ∈ S
    · simp [z, hi, hSdiff hi]
    · simp [z, hi]
  have hzy : hammingDist z y = (D \ S).card := by
    unfold hammingDist
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [z, D, hi]
  refine ⟨z, ?_, ?_⟩
  · rw [hxz, hcard]
    exact Nat.min_le_left _ _
  · have hsum := Finset.card_sdiff_add_card_eq_card hS
    have hD : D.card = hammingDist x y := rfl
    rw [hzy]
    omega

/-- Iterating witnessed integer neighborhoods adds the radii exactly. -/
theorem integerNeighborhood_integerNeighborhood {n : ℕ}
    (A : Set (BinaryWord n)) (k l : ℕ) :
    integerNeighborhood (integerNeighborhood A l) k = integerNeighborhood A (k + l) := by
  ext x
  constructor
  · rintro ⟨z, ⟨y, hy, hzy⟩, hxz⟩
    exact ⟨y, hy, (hammingDist_triangle x z y).trans (Nat.add_le_add hxz hzy)⟩
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨z, hxz, hzy⟩ := exists_intermediate_word x y k l hxy
    exact ⟨z, ⟨y, hy, hzy⟩, hxz⟩


end NumStability.HDP.Metric.Hamming.RadiusBridge
end
