import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic

/-! Finite real skew-matrix commutator energy, in entrywise Frobenius normalization. -/
noncomputable section
open scoped BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.SkewCommutatorEnergy

/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The sum of the squares of all entries of `X`. -/
def entrySquareSum {n : ℕ} (X : Mat n) : ℝ := ∑ a, ∑ b, (X a b) ^ 2

/-- The sum of the squares of the entries in row `a` of `X`. -/
def rowSquareSum {n : ℕ} (X : Mat n) (a : Fin n) : ℝ := ∑ b, (X a b) ^ 2

/-- The elementary skew-symmetric matrix `Eᵢⱼ - Eⱼᵢ`. -/
def skewGenerator {n : ℕ} (i j : Fin n) : Mat n :=
  Matrix.single i j 1 - Matrix.single j i 1

/-- The commutator `F X - X F`. -/
def commutator {n : ℕ} (F X : Mat n) : Mat n := F * X - X * F

private lemma single_mul_entry {n : ℕ} (X : Mat n) (i j a b : Fin n) :
    (Matrix.single i j (1 : ℝ) * X) a b = if a = i then X j b else 0 := by
  classical
  by_cases h : a = i
  · subst a
    rw [ite_eq_left rfl]
    exact (Matrix.single_mul_apply_same (1 : ℝ) i j b X).trans (one_mul _)
  · rw [ite_eq_right h]
    exact Matrix.single_mul_apply_of_ne (1 : ℝ) i j a b h X

private lemma mul_single_entry {n : ℕ} (X : Mat n) (i j a b : Fin n) :
    (X * Matrix.single i j (1 : ℝ)) a b = if b = j then X a i else 0 := by
  classical
  by_cases h : b = j
  · subst b
    rw [ite_eq_left rfl]
    exact (Matrix.mul_single_apply_same (1 : ℝ) i j a X).trans (mul_one _)
  · rw [ite_eq_right h]
    exact Matrix.mul_single_apply_of_ne (1 : ℝ) i j a b h X

lemma commutator_entry {n : ℕ} (X : Mat n)
    (hX : ∀ a b, X a b = -X b a) (i j a b : Fin n) :
    commutator (skewGenerator i j) X a b =
      (if a = i then X j b else 0) - (if a = j then X i b else 0) +
      (if b = j then X i a else 0) - (if b = i then X j a else 0) := by
  classical
  simp only [commutator, skewGenerator, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply,
    single_mul_entry, mul_single_entry]
  rw [hX a i, hX a j]
  split_ifs <;> ring

lemma commutator_entry_sq {n : ℕ} (X : Mat n)
    (hX : ∀ a b, X a b = -X b a) {i j : Fin n} (hij : i ≠ j) (a b : Fin n) :
    (commutator (skewGenerator i j) X a b) ^ 2 =
      (if a = i then (X j b) ^ 2 else 0) +
      (if a = j then (X i b) ^ 2 else 0) +
      (if b = i then (X j a) ^ 2 else 0) +
      (if b = j then (X i a) ^ 2 else 0) -
      (if a = i then (if b = i then 2 * (X i j) ^ 2 else 0) else 0) -
      (if a = j then (if b = j then 2 * (X i j) ^ 2 else 0) else 0) := by
  classical
  have hii : X i i = 0 := by have h := hX i i; linarith
  have hjj : X j j = 0 := by have h := hX j j; linarith
  have hji : X j i = -X i j := hX j i
  rw [commutator_entry X hX]
  clear hX
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp_all <;> ring

/-- Exact energy of one unnormalized elementary skew commutator. -/
theorem elementary_commutator_energy {n : ℕ} (X : Mat n)
    (hX : ∀ a b, X a b = -X b a) {i j : Fin n} (hij : i ≠ j) :
    entrySquareSum (commutator (skewGenerator i j) X) =
      2 * rowSquareSum X i + 2 * rowSquareSum X j - 4 * (X i j) ^ 2 := by
  classical
  unfold entrySquareSum
  simp_rw [commutator_entry_sq X hX hij]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
    rowSquareSum]
  ring

lemma diagonal_commutator_energy {n : ℕ} (X : Mat n) (i : Fin n) :
    entrySquareSum (commutator (skewGenerator i i) X) = 0 := by
  simp [entrySquareSum, commutator, skewGenerator]

lemma all_pair_energy_formula {n : ℕ} (X : Mat n)
    (hX : ∀ a b, X a b = -X b a) (i j : Fin n) :
    entrySquareSum (commutator (skewGenerator i j) X) =
      2 * rowSquareSum X i + 2 * rowSquareSum X j - 4 * (X i j) ^ 2 -
        (if i = j then 4 * rowSquareSum X i else 0) := by
  classical
  by_cases hij : i = j
  · subst j
    have hii : X i i = 0 := by have h := hX i i; linarith
    simp [diagonal_commutator_energy, hii]
    ring
  · simp [hij, elementary_commutator_energy X hX hij]

/-- The ordered-pair total counts each nontrivial skew direction twice. -/
theorem ordered_commutator_energy {n : ℕ} (X : Mat n)
    (hX : ∀ a b, X a b = -X b a) :
    (∑ i, ∑ j, entrySquareSum (commutator (skewGenerator i j) X)) =
      4 * ((n : ℝ) - 2) * entrySquareSum X := by
  classical
  simp_rw [all_pair_energy_formula X hX, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [← mul_assoc, ← Finset.mul_sum]
  unfold rowSquareSum entrySquareSum
  ring

private lemma symmetric_pair_sum {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2 * (∑ i, ∑ j, if i < j then f i j else 0) := by
  classical
  have hsplit (i j : Fin n) : f i j =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · subst j; simp [hdiag]
    · simp [h, not_lt_of_ge h.le]
  have hswap : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
  calc
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j,
        ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hsplit i j
    _ = (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if j < i then f i j else 0) := by
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ i, ∑ j, if i < j then f i j else 0) := by
      rw [hswap]
      ring

/-- Summing over one copy of each elementary skew direction gives the exact
entrywise Frobenius energy identity in every finite dimension. -/
theorem skew_commutator_energy_sum {n : ℕ} (X : Mat n) (hX : X.transpose = -X) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j then entrySquareSum (commutator (skewGenerator i j) X) else 0) =
      2 * ((n : ℝ) - 2) * entrySquareSum X := by
  classical
  have hs (a b : Fin n) : X a b = -X b a := by
    have h := congrArg (fun M : Mat n => M b a) hX
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hsym (i j : Fin n) :
      entrySquareSum (commutator (skewGenerator i j) X) =
        entrySquareSum (commutator (skewGenerator j i) X) := by
    by_cases hij : i = j
    · subst j; rfl
    · rw [elementary_commutator_energy X hs hij,
        elementary_commutator_energy X hs (Ne.symm hij), hs j i]
      ring
  have htotal := ordered_commutator_energy X hs
  have hhalf := symmetric_pair_sum
    (fun i j => entrySquareSum (commutator (skewGenerator i j) X)) hsym
    (diagonal_commutator_energy X)
  linarith

end NumStability.HDP.Geometry.SpecialOrthogonal.SkewCommutatorEnergy
