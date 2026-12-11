import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Binomial family size and its actual base-two logarithm

A direct consequence of the genuine descending-factorial bound gives a
uniform lower bound for choosing k points among n when 2k≤n. The actual
logarithmic bounds apply to one support or an ordered tuple of supports.
These are numerical inequalities for actual binomial coefficients, with no
supplied encoding, cardinality, or optimality profile.
-/
noncomputable section
set_option autoImplicit false
namespace NumStability.HDP.Combinatorics.BinomialEntropyLowerBound

/-- A uniform lower bound for the actual binomial coefficient, with the
harmless factor two made explicit rather than hidden in asymptotic notation. -/
theorem pow_div_two_mul_le_choose {n k : ℕ} (hk : 0 < k) (hnk : 2 * k ≤ n) :
    ((n : ℝ) / (2 * (k : ℝ))) ^ k ≤ (n.choose k : ℝ) := by
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfactor : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast Nat.factorial_le_pow k
  have hkn : k ≤ n + 1 := by omega
  have hbase : (n : ℝ) / 2 ≤ ((n + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkn, Nat.cast_add, Nat.cast_one]
    have hcast : 2 * (k : ℝ) ≤ n := by exact_mod_cast hnk
    linarith only [hcast]
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) hbase k
  calc
    ((n : ℝ) / (2 * (k : ℝ))) ^ k = ((n : ℝ) / 2) ^ k / (k : ℝ) ^ k := by
      rw [div_mul_eq_div_div, div_pow]
    _ ≤ (((n + 1 - k : ℕ) : ℝ) ^ k) / (k : ℝ) ^ k :=
      div_le_div_of_nonneg_right hpow (pow_nonneg hkreal.le k)
    _ ≤ (((n + 1 - k : ℕ) : ℝ) ^ k) / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hfac hfactor
    _ ≤ (n.choose k : ℝ) := by
      simpa only [Nat.cast_pow] using (Nat.pow_le_choose (α := ℝ) k n)

/-- The logarithm is taken of the genuine positive binomial coefficient,
with all positivity hypotheses proved from the natural cardinality range. -/
theorem mul_logb_div_two_mul_le_logb_choose {n k : ℕ}
    (hk : 0 < k) (hnk : 2 * k ≤ n) :
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (2 * (k : ℝ))) ≤
      Real.logb 2 (n.choose k : ℝ) := by
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  have hnreal : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbase : 0 < (n : ℝ) / (2 * (k : ℝ)) := div_pos hnreal (by positivity)
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (pow_pos hbase k) (pow_div_two_mul_le_choose hk hnk)
  simpa only [Real.logb_pow] using h

/-- The actual ordered Q-tuple family has binomial-power cardinality; its
actual logarithm obeys the corresponding multiplicative lower bound. -/
theorem ordered_family_logb_lower_bound {n k : ℕ} (Q : ℕ)
    (hk : 0 < k) (hnk : 2 * k ≤ n) :
    (Q : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (2 * (k : ℝ))) ≤
      Real.logb 2 ((n.choose k : ℝ) ^ Q) := by
  rw [Real.logb_pow]
  have h := mul_le_mul_of_nonneg_left
    (mul_logb_div_two_mul_le_logb_choose hk hnk) (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
  simpa only [mul_assoc] using h

end NumStability.HDP.Combinatorics.BinomialEntropyLowerBound
