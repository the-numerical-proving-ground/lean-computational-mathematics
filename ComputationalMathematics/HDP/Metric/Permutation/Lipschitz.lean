import ComputationalMathematics.HDP.Metric.Permutation.Basic
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.Tactic

/-!
# Nonnegative real Lipschitz constants of finite permutations

Every real function on the finite permutation group has a nonnegative global
constant for the normalized Hamming distance. Its real admissible set has an
attained least element, using the generic metric-space optimality theorem.
For the one-symbol group that least element is zero.
-/
noncomputable section
open Equiv
open scoped BigOperators
namespace NumStability.HDP.Metric.Permutation
open NumStability.HDP.Metric

/-- Nonnegative real global constants for the normalized Hamming metric. -/
def nonnegativeLipschitzConstants {n : ℕ} (f : Perm (Fin n) → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ p q, |f p - f q| ≤ L * normalizedDistance p q}

/-- The normalized Hamming metric on the permutation carrier. -/
@[instance_reducible]
private def normalizedMetric (n : ℕ) (hn : 0 < n) : MetricSpace (Perm (Fin n)) where
  dist := normalizedDistance
  dist_self p := by simp [normalizedDistance]
  dist_comm p q := by simp only [normalizedDistance, hammingDist_comm]
  dist_triangle p q r := by
    have hnR : 0 ≤ (n : ℝ) := by positivity
    change (hammingDist p r : ℝ) / n ≤
      (hammingDist p q : ℝ) / n + (hammingDist q r : ℝ) / n
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hammingDist_triangle p q r) hnR
  eq_of_dist_eq_zero := by
    intro p q hpq
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hzero : (hammingDist p q : ℝ) = 0 := by
      change (hammingDist p q : ℝ) / n = 0 at hpq
      exact (div_eq_zero_iff.mp hpq).resolve_right hnR
    have hzeroN : hammingDist p q = 0 := by exact_mod_cast hzero
    apply Equiv.ext
    intro i
    exact congrFun (eq_of_hammingDist_eq_zero hzeroN) i

/-- Every real function on the finite permutation group has a nonnegative
normalized-Hamming Lipschitz witness, including n=1 and constant functions. -/
theorem nonnegativeLipschitzConstants_nonempty (n : ℕ) (hn : 0 < n)
    (f : Perm (Fin n) → ℝ) : (nonnegativeLipschitzConstants f).Nonempty := by
  classical
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let S : ℝ := ∑ p : Perm (Fin n), ∑ q : Perm (Fin n), |f p - f q|
  have hS : 0 ≤ S := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => abs_nonneg _
  refine ⟨(n : ℝ) * S, mul_nonneg hnR.le hS, ?_⟩
  intro p q
  by_cases hpq : p = q
  · subst q
    simp [normalizedDistance]
  · have hcount : 1 ≤ hammingDist p q := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hz
      apply hpq
      apply Equiv.ext
      intro i
      exact congrFun (eq_of_hammingDist_eq_zero hz) i
    have hcountR : (1 : ℝ) ≤ (hammingDist p q : ℝ) := by exact_mod_cast hcount
    have hterm : |f p - f q| ≤ S := by
      apply (Finset.single_le_sum (fun r _ => abs_nonneg (f p - f r)) (Finset.mem_univ q)).trans
      exact Finset.single_le_sum
        (fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg (f r - f s)) (Finset.mem_univ p)
    calc
      |f p - f q| ≤ S := hterm
      _ ≤ S * (hammingDist p q : ℝ) := by nlinarith
      _ = ((n : ℝ) * S) * normalizedDistance p q := by
        dsimp [normalizedDistance]
        field_simp

/-- With the private metric, the generic nonnegative set is exactly the
explicit nonnegative real set, with the same distance and carrier. -/
private lemma generic_set_eq (n : ℕ) (hn : 0 < n) (f : Perm (Fin n) → ℝ) :
    @LipschitzConstants.nonnegativeAdmissible (Perm (Fin n)) ℝ (normalizedMetric n hn)
      inferInstance f = nonnegativeLipschitzConstants f := by
  let : MetricSpace (Perm (Fin n)) := normalizedMetric n hn
  ext L
  change (0 ≤ L ∧ ∀ p q, dist (f p) (f q) ≤ L * normalizedDistance p q) ↔
    (0 ≤ L ∧ ∀ p q, |f p - f q| ≤ L * normalizedDistance p q)
  simp only [Real.dist_eq]

/-- The generic metric-space optimum theorem gives an actual attained least
REAL constant. No additional admissibility hypothesis is imposed on f. -/
theorem isLeast_sInf_nonnegativeLipschitzConstants (n : ℕ) (hn : 0 < n)
    (f : Perm (Fin n) → ℝ) :
    IsLeast (nonnegativeLipschitzConstants f) (sInf (nonnegativeLipschitzConstants f)) := by
  let : MetricSpace (Perm (Fin n)) := normalizedMetric n hn
  have heq : LipschitzConstants.nonnegativeAdmissible f = nonnegativeLipschitzConstants f :=
    generic_set_eq n hn f
  have hne : (LipschitzConstants.nonnegativeAdmissible f).Nonempty := by
    rw [heq]
    exact nonnegativeLipschitzConstants_nonempty n hn f
  simpa only [heq] using LipschitzConstants.isLeast_sInf_nonnegativeAdmissible f hne

theorem sInf_nonnegativeLipschitzConstants_mem (n : ℕ) (hn : 0 < n)
    (f : Perm (Fin n) → ℝ) :
    sInf (nonnegativeLipschitzConstants f) ∈ nonnegativeLipschitzConstants f :=
  (isLeast_sInf_nonnegativeLipschitzConstants n hn f).1

theorem sInf_nonnegativeLipschitzConstants_nonneg (n : ℕ) (hn : 0 < n)
    (f : Perm (Fin n) → ℝ) : 0 ≤ sInf (nonnegativeLipschitzConstants f) :=
  (sInf_nonnegativeLipschitzConstants_mem n hn f).1

theorem sInf_nonnegativeLipschitzConstants_le (n : ℕ) (hn : 0 < n)
    (f : Perm (Fin n) → ℝ) (L : ℝ) (hL : L ∈ nonnegativeLipschitzConstants f) :
    sInf (nonnegativeLipschitzConstants f) ≤ L :=
  (isLeast_sInf_nonnegativeLipschitzConstants n hn f).2 hL

/-- The nonnegative admissible set on the one-symbol permutation group
is exactly [0,infinity). -/
theorem nonnegativeLipschitzConstants_one_eq_Ici (f : Perm (Fin 1) → ℝ) :
    nonnegativeLipschitzConstants f = Set.Ici 0 := by
  let : MetricSpace (Perm (Fin 1)) := normalizedMetric 1 (by decide)
  rw [← generic_set_eq 1 (by decide) f]
  exact LipschitzConstants.nonnegativeAdmissible_eq_Ici f

theorem sInf_nonnegativeLipschitzConstants_one (f : Perm (Fin 1) → ℝ) :
    sInf (nonnegativeLipschitzConstants f) = 0 := by
  rw [nonnegativeLipschitzConstants_one_eq_Ici]
  exact csInf_Ici

end NumStability.HDP.Metric.Permutation
