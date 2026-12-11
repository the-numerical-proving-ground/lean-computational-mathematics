import ComputationalMathematics.HDP.Metric.RoundedAnchor
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Integer sparse size, signal bounds and the literal threshold decoder

The sparse size is the actual natural floor of 1/(256 eta^2). Its signal lies
between 16eta and 23eta in the stated small-distortion range. The decoder is
the actual set of coordinates exceeding 8eta. Six-eta anchor error followed
by eta net error recovers the support, rather than assuming a decoder.

The finite-map corollary derives the six-eta estimate from actual squared
distortion. Its explicit source inner-product formula is geometric data that
must later be established for the canonical sparse vectors. No JL lower bound
or complete encoder/cardinality statement is asserted here.
-/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace NumStability.HDP.Metric.FloorSignalDecode

/-- The integer auxiliary size; no real-valued surrogate replaces the floor. -/
def sparseSize (η : ℝ) : ℕ := Nat.floor (1 / (256 * η ^ 2))

/-- Uniform integer rounding bounds, with the two explicit primary constants. -/
theorem sparseSize_floor_bounds (η : ℝ) (hη : 0 < η) (hη32 : η ≤ 1 / 32) :
    1 ≤ sparseSize η ∧
      1 / (512 * η ^ 2) ≤ (sparseSize η : ℝ) ∧
      (sparseSize η : ℝ) ≤ 1 / (256 * η ^ 2) := by
  let x : ℝ := 1 / (256 * η ^ 2)
  have hden : 0 < 256 * η ^ 2 := by positivity
  have hsq : η ^ 2 ≤ (1 / 32 : ℝ) ^ 2 :=
    (sq_le_sq₀ hη.le (by norm_num)).mpr hη32
  have hx2 : 2 ≤ x := by
    apply (le_div_iff₀ hden).mpr
    nlinarith only [hsq]
  have hfloor : (sparseSize η : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hnext : x < (sparseSize η : ℝ) + 1 := Nat.lt_floor_add_one x
  have hhalf : x / 2 ≤ (sparseSize η : ℝ) := by linarith only [hx2, hnext]
  have hk1 : 1 ≤ sparseSize η := by
    have h : (1 : ℝ) ≤ (sparseSize η : ℝ) := by linarith only [hx2, hhalf]
    exact_mod_cast h
  have hhalf_eq : 1 / (512 * η ^ 2) = x / 2 := by
    dsimp [x]
    field_simp [hη.ne']
    ring
  refine ⟨hk1, ?_, hfloor⟩
  rw [hhalf_eq]
  exact hhalf

/-- The actual reciprocal square root of the floored size retains the
signal gap, including the enlarged upper margin needed after rounding. -/
theorem sparseSize_signal_bounds (η : ℝ) (hη : 0 < η) (hη32 : η ≤ 1 / 32) :
    16 * η ≤ 1 / Real.sqrt (sparseSize η : ℝ) ∧
      1 / Real.sqrt (sparseSize η : ℝ) < 23 * η := by
  obtain ⟨hk1, hklo, hkhi⟩ := sparseSize_floor_bounds η hη hη32
  have hkpos : (0 : ℝ) < (sparseSize η : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans_le hk1)
  have hspos : 0 < Real.sqrt (sparseSize η : ℝ) := Real.sqrt_pos.mpr hkpos
  have hsq : Real.sqrt (sparseSize η : ℝ) ^ 2 = (sparseSize η : ℝ) :=
    Real.sq_sqrt hkpos.le
  have hupper : (sparseSize η : ℝ) * (256 * η ^ 2) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 256 * η ^ 2)).mp hkhi
  have hlower : 1 ≤ (sparseSize η : ℝ) * (512 * η ^ 2) :=
    (div_le_iff₀ (by positivity : 0 < 512 * η ^ 2)).mp hklo
  constructor
  · apply (le_div_iff₀ hspos).mpr
    have hp : ((16 * η) * Real.sqrt (sparseSize η : ℝ)) ^ 2 ≤ 1 := by
      calc
        _ = (sparseSize η : ℝ) * (256 * η ^ 2) := by
          rw [mul_pow, hsq, mul_pow]
          ring
        _ ≤ 1 := hupper
    exact (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hp)
  · apply (div_lt_iff₀ hspos).mpr
    have hp : 1 < ((23 * η) * Real.sqrt (sparseSize η : ℝ)) ^ 2 := by
      calc
        1 ≤ (sparseSize η : ℝ) * (512 * η ^ 2) := hlower
        _ < (sparseSize η : ℝ) * (529 * η ^ 2) :=
          mul_lt_mul_of_pos_left (by nlinarith only [sq_pos_of_pos hη]) hkpos
        _ = ((23 * η) * Real.sqrt (sparseSize η : ℝ)) ^ 2 := by
          rw [mul_pow, hsq, mul_pow]
          ring
    have hnonneg : 0 ≤ (23 * η) * Real.sqrt (sparseSize η : ℝ) := by positivity
    exact (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hnonneg).mp (by simpa using hp)

/-- The decoder is an explicit threshold set, with no supplied decoding map. -/
def decodedSupport {Δ : ℕ} (η : ℝ) (c : Fin Δ → ℝ) : Finset (Fin Δ) := by
  classical
  exact Finset.univ.filter (fun j => 8 * η < c j)

/-- Two actual numerical approximation stages recover the support through
the literal threshold8eta, using the floored-size signal proved above. -/
theorem decodedSupport_eq_of_two_errors {Δ : ℕ} (S : Finset (Fin Δ))
    (η : ℝ) (hη : 0 < η) (hη32 : η ≤ 1 / 32) (p c : Fin Δ → ℝ)
    (hanchor : ∀ j, |p j - (if j ∈ S then 1 / Real.sqrt (sparseSize η : ℝ) else 0)| ≤ 6 * η)
    (hnet : ∀ j, |c j - p j| ≤ η) :
    decodedSupport η c = S := by
  classical
  have hsignal := (sparseSize_signal_bounds η hη hη32).1
  ext j
  simp only [decodedSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  have herr : |c j - (if j ∈ S then 1 / Real.sqrt (sparseSize η : ℝ) else 0)| ≤ 7 * η := by
    calc
      _ = |(c j - p j) +
          (p j - (if j ∈ S then 1 / Real.sqrt (sparseSize η : ℝ) else 0))| := by
        congr 1
        ring
      _ ≤ |c j - p j| +
          |p j - (if j ∈ S then 1 / Real.sqrt (sparseSize η : ℝ) else 0)| := abs_add_le _ _
      _ ≤ η + 6 * η := add_le_add (hnet j) (hanchor j)
      _ = 7 * η := by ring
  constructor
  · intro hlarge
    by_contra hj
    rw [ite_eq_right hj, sub_zero] at herr
    have hhi := (abs_le.mp herr).2
    linarith only [hlarge, hhi, hη]
  · intro hj
    rw [ite_eq_left hj] at herr
    have hlo := (abs_le.mp herr).1
    linarith only [hlo, hsignal, hη]

/-- For a map on the actual finite set, the anchor error is derived from its
three genuine squared-distortion inequalities. The source signal formula is
explicit geometric input; an encoder or a decoder profile is not an input. -/
theorem finiteMap_decodedSupport_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Δ : ℕ} (T : Finset E) (f : T → F) (S : Finset (Fin Δ))
    (η : ℝ) (hη : 0 < η) (hη32 : η ≤ 1 / 32)
    (hDist : ∀ p q : T,
      (1 - η) * ‖(p : E) - (q : E)‖ ^ 2 ≤ ‖f p - f q‖ ^ 2 ∧
      ‖f p - f q‖ ^ 2 ≤ (1 + η) * ‖(p : E) - (q : E)‖ ^ 2)
    (b y : T) (x : Fin Δ → T)
    (hxunit : ∀ j, ‖(x j : E) - (b : E)‖ = 1)
    (hyunit : ‖(y : E) - (b : E)‖ = 1)
    (hsignal : ∀ j, ⟪(x j : E) - (b : E), (y : E) - (b : E)⟫_ℝ =
      if j ∈ S then 1 / Real.sqrt (sparseSize η : ℝ) else 0)
    (a : Fin Δ → F) (ha : ∀ j, ‖a j - (f (x j) - f b)‖ ≤ η)
    (c : Fin Δ → ℝ) (hc : ∀ j, |c j - ⟪a j, f y - f b⟫_ℝ| ≤ η) :
    decodedSupport η c = S := by
  apply decodedSupport_eq_of_two_errors S η hη hη32 (fun j => ⟪a j, f y - f b⟫_ℝ) c
  · intro j
    have h := RoundedAnchor.finiteMap_rounded_anchor_inner_error_le_six
      T f η hη.le (by linarith only [hη32]) hDist b (x j) y (hxunit j) hyunit (a j) (ha j)
    simpa only [hsignal j] using h
  · exact hc

end NumStability.HDP.Metric.FloorSignalDecode
