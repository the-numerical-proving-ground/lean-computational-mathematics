import ComputationalMathematics.HDP.Coding.ErrorCorrection
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The normalized Hamming cube and its uniform law

The carrier is the existing `Coding.BinaryWord`. The fair-bit product law is
identified with uniform probability and exact subset cardinality. The scalar
Lipschitz quantity is the literal infimum over real admissible constants;
nonemptiness, nonnegativity, attainment and minimality hold in positive dimension.
This module contains no concentration estimate.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace NumStability.HDP.Metric.Hamming
open NumStability.HDP.Coding

/-- The fair probability measure on a single binary digit. -/
def bitLaw : Measure (Fin 2) := Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))
instance : IsProbabilityMeasure bitLaw :=
  ⟨by simp [bitLaw, Measure.uniformOfFinset_apply, ENNReal.div_self]⟩

/-- The canonical product of independent fair-bit measures. -/
def cubeProductLaw (n : ℕ) : Measure (BinaryWord n) := Measure.pi (fun _ : Fin n => bitLaw)
/-- Uniform probability on the existing binary-word carrier. -/
def cubeUniformLaw (n : ℕ) : Measure (BinaryWord n) :=
  Measure.uniformOfFinset (Finset.univ : Finset (BinaryWord n))

instance (n : ℕ) : IsProbabilityMeasure (cubeProductLaw n) := by
  unfold cubeProductLaw
  infer_instance
instance (n : ℕ) : IsProbabilityMeasure (cubeUniformLaw n) :=
  ⟨by simp [cubeUniformLaw, Measure.uniformOfFinset_apply, ENNReal.div_self]⟩

/-- The independent fair-bit product is exactly normalized counting measure. -/
theorem product_eq_uniform (n : ℕ) : cubeProductLaw n = cubeUniformLaw n := by
  apply Measure.ext_of_singleton
  intro x
  rw [cubeProductLaw, Measure.pi_singleton]
  simp [cubeUniformLaw, bitLaw,
    BinaryWord, ENNReal.inv_pow]

/-- Every subset has its exact normalized cardinality as probability. -/
theorem uniform_apply (n : ℕ) (A : Set (BinaryWord n)) :
    cubeUniformLaw n A = (Nat.card A : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
  rw [cubeUniformLaw, Measure.uniformOfFinset_apply]
  simp [BinaryWord, Nat.card_eq_fintype_card]

/-- The fraction of coordinates on which two binary words disagree. -/
def normalizedDistance {n : ℕ} (x y : BinaryWord n) : ℝ :=
  (hammingDist x y : ℝ) / (n : ℝ)
/-- All real constants bounding scalar oscillation in the normalized Hamming distance. -/
def realLipschitzConstants {n : ℕ} (f : BinaryWord n → ℝ) : Set ℝ :=
  {L | ∀ x y, |f x - f y| ≤ L * normalizedDistance x y}

/-- Distinct words have positive normalized distance in positive dimension. -/
lemma normalizedDistance_pos {n : ℕ} (hn : 0 < n) {x y : BinaryWord n} (hxy : x ≠ y) :
    0 < normalizedDistance x y := by
  apply div_pos
  · exact_mod_cast Nat.pos_of_ne_zero (fun h => hxy (eq_of_hammingDist_eq_zero h))
  · exact_mod_cast hn

/-- Every real function on the finite positive-dimensional cube has an admissible constant. -/
theorem realLipschitzConstants_nonempty {n : ℕ} (hn : 0 < n) (f : BinaryWord n → ℝ) :
    (realLipschitzConstants f).Nonempty := by
  classical
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let S : ℝ := ∑ x : BinaryWord n, ∑ y : BinaryWord n, |f x - f y|
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _
  refine ⟨(n : ℝ) * S, ?_⟩
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [normalizedDistance]
  · have hd : 1 ≤ hammingDist x y :=
      Nat.one_le_iff_ne_zero.2 (fun h => hxy (eq_of_hammingDist_eq_zero h))
    have hdR : (1 : ℝ) ≤ (hammingDist x y : ℝ) := by exact_mod_cast hd
    have hterm : |f x - f y| ≤ S := by
      apply (Finset.single_le_sum (fun z _ => abs_nonneg (f x - f z)) (Finset.mem_univ y)).trans
      exact Finset.single_le_sum
        (fun z _ => Finset.sum_nonneg fun w _ => abs_nonneg (f z - f w)) (Finset.mem_univ x)
    calc
      |f x - f y| ≤ S := hterm
      _ ≤ S * (hammingDist x y : ℝ) := by nlinarith
      _ = ((n : ℝ) * S) * normalizedDistance x y := by
        dsimp [normalizedDistance]
        field_simp

/-- Every admissible real constant is nonnegative in positive dimension. -/
theorem realLipschitzConstant_nonneg {n : ℕ} (hn : 0 < n) {f : BinaryWord n → ℝ} {L : ℝ}
    (hL : L ∈ realLipschitzConstants f) : 0 ≤ L := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (BinaryWord n)
  have hd := normalizedDistance_pos hn hxy
  have hb := hL x y
  by_contra hneg
  have hm := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hd
  linarith [abs_nonneg (f x - f y)]

/-- The literal real Lipschitz infimum is itself admissible. -/
theorem sInf_mem_realLipschitzConstants {n : ℕ} (hn : 0 < n) (f : BinaryWord n → ℝ) :
    sInf (realLipschitzConstants f) ∈ realLipschitzConstants f := by
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [normalizedDistance]
  · have hd := normalizedDistance_pos hn hxy
    have hq : |f x - f y| / normalizedDistance x y ≤ sInf (realLipschitzConstants f) := by
      apply le_csInf (realLipschitzConstants_nonempty hn f)
      intro L hL
      exact (div_le_iff₀ hd).2 (hL x y)
    exact (div_le_iff₀ hd).1 hq

/-- The literal real Lipschitz infimum is no larger than any admissible constant. -/
theorem sInf_le_of_mem_realLipschitzConstants {n : ℕ} (hn : 0 < n) {f : BinaryWord n → ℝ} {L : ℝ}
    (hL : L ∈ realLipschitzConstants f) : sInf (realLipschitzConstants f) ≤ L :=
  csInf_le ⟨0, fun _K hK => realLipschitzConstant_nonneg hn hK⟩ hL

end NumStability.HDP.Metric.Hamming
