import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ComputationalMathematics.Analysis.FloatingPointArithmetic.MidpointRounding.DecimalTieExamples
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.Arithmetic.ElementaryOperations.SquareRootIdentities.Basic

/-!
# HypotenuseNormalization Basic

Canonical destination for material split out of
`NumStability.Analysis.` by wave W12 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

noncomputable section

namespace NumStability

/-- The exact real ratio underlying. -/
def hypotenuseNormalization_exactRatio (x y : ℝ) : ℝ :=
  x / Real.sqrt (x ^ 2 + y ^ 2)

/-- The exact real component ratio in has magnitude at most one.
The rounded counterexamples below are therefore genuinely rounding artifacts,
not failures of the underlying Euclidean inequality. -/
theorem hypotenuseNormalization_exactRatio_abs_le_one (x y : ℝ) :
    |hypotenuseNormalization_exactRatio x y| ≤ 1 := by
  let d : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hs_nonneg : 0 ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg y]
  have hd_nonneg : 0 ≤ d := by
    simp [d]
  have hx_abs_le_d : |x| ≤ d := by
    have hsq : |x| ^ 2 ≤ d ^ 2 := by
      have hd_sq : d ^ 2 = x ^ 2 + y ^ 2 := by
        simpa [d] using Real.sq_sqrt hs_nonneg
      rw [hd_sq]
      have hsqabs : |x| ^ 2 = x ^ 2 := by
        rw [sq_abs]
      rw [hsqabs]
      nlinarith [sq_nonneg y]
    have h := (sq_le_sq).mp hsq
    simpa [abs_of_nonneg hd_nonneg] using h
  by_cases hd_zero : d = 0
  · have hx_abs_zero : |x| = 0 :=
      le_antisymm (by simpa [hd_zero] using hx_abs_le_d) (abs_nonneg x)
    have hx : x = 0 := abs_eq_zero.mp hx_abs_zero
    simp [hypotenuseNormalization_exactRatio, hx]
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd_zero)
    have hdiv : |x| / d ≤ 1 := by
      rw [div_le_one hd_pos]
      exact hx_abs_le_d
    have habs_div : |x / d| = |x| / d := by
      rw [abs_div, abs_of_pos hd_pos]
    simpa [hypotenuseNormalization_exactRatio, d, habs_div]

/-- One-sided source form of the exact Euclidean ratio bound. -/
theorem hypotenuseNormalization_exactRatio_le_one (x y : ℝ) :
    hypotenuseNormalization_exactRatio x y ≤ 1 :=
  (abs_le.mp (hypotenuseNormalization_exactRatio_abs_le_one x y)).2

/-- The rounded operation sequence used by the naive computation of
`x / sqrt(x^2 + y^2)`. -/
def hypotenuseNormalization_computedRatio (fp : FPModel) (x y : ℝ) : ℝ :=
  let xx := fp.fl_mul x x
  let yy := fp.fl_mul y y
  let s := fp.fl_add xx yy
  let r := fp.fl_sqrt s
  fp.fl_div x r

/-- The same naive operation sequence at the concrete finite round-to-even
selector layer. -/
def hypotenuseNormalization_finiteComputedRatio
    (fmt : FloatingPointFormat) (x y : ℝ) : ℝ :=
  let xx := fmt.finiteRoundToEvenOp BasicOp.mul x x
  let yy := fmt.finiteRoundToEvenOp BasicOp.mul y y
  let s := fmt.finiteRoundToEvenOp BasicOp.add xx yy
  let r := fmt.finiteRoundToEvenSqrt s
  fmt.finiteRoundToEvenOp BasicOp.div x r

/-- For the witness inputs, the exact real ratio is exactly `1`. -/
theorem hypotenuseNormalization_exact_witness_ratio_eq_one :
    hypotenuseNormalization_exactRatio (11 / 10 : ℝ) 0 = 1 := by
  have hsqrt :
      Real.sqrt ((11 / 10 : ℝ) ^ 2 + 0 ^ 2) = 11 / 10 := by
    have h := Real.sqrt_sq_eq_abs (11 / 10 : ℝ)
    simpa [abs_of_nonneg (by norm_num : 0 ≤ (11 / 10 : ℝ))] using h
  rw [hypotenuseNormalization_exactRatio, hsqrt]
  norm_num

/-- A concrete finite-selector witness input also has exact real ratio `1`. -/
theorem hypotenuseNormalization_exact_three_halves_zero_ratio_eq_one :
    hypotenuseNormalization_exactRatio (3 / 2 : ℝ) 0 = 1 := by
  have hsqrt :
      Real.sqrt ((3 / 2 : ℝ) ^ 2 + 0 ^ 2) = 3 / 2 := by
    have h := Real.sqrt_sq_eq_abs (3 / 2 : ℝ)
    simpa [abs_of_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ))] using h
  rw [hypotenuseNormalization_exactRatio, hsqrt]
  norm_num

/-- The concrete one-digit finite-selector trace below is intentionally not a
finite-input trace: `3/2` lies between one-digit decimal values and rounds to
`2`, so it is not itself in that finite system. -/
theorem hypotenuseNormalization_decimalOneDigitThreeExponent_three_halves_not_finiteSystem :
    ¬ FloatingPointFormat.decimalOneDigitThreeExponentFormat.finiteSystem
        (3 / 2 : ℝ) := by
  intro hfin
  have hfix :
      FloatingPointFormat.decimalOneDigitThreeExponentFormat.finiteRoundToEven
          (3 / 2 : ℝ) =
        (3 / 2 : ℝ) :=
    FloatingPointFormat.finiteRoundToEven_eq_self_of_finiteSystem
      (fmt := FloatingPointFormat.decimalOneDigitThreeExponentFormat) hfin
  have hround :
      FloatingPointFormat.decimalOneDigitThreeExponentFormat.finiteRoundToEven
          (3 / 2 : ℝ) = 2 := by
    have h :=
      FloatingPointFormat.decimalOneDigitThreeExponent_midpoint_one_two_rounds_to_two
    norm_num at h
    exact h
  rw [hround] at hfix
  norm_num at hfix

namespace FloatingPointFormat

/-- A two-digit decimal finite format used only to certify that the
standard-model witness uses floating-point input values. -/
def hypotenuseNormalization_decimalTwoDigitThreeExponentFormat : FloatingPointFormat where
  beta := 10
  t := 2
  emin := 0
  emax := 2
  beta_ge_two := by norm_num
  t_pos := by norm_num
  emin_le_emax := by norm_num

/-- The standard-model witness input `11/10` is a finite value of
the local two-digit decimal format. -/
theorem hypotenuseNormalization_decimalTwoDigitThreeExponentFormat_finiteSystem_eleven_tenths :
    hypotenuseNormalization_decimalTwoDigitThreeExponentFormat.finiteSystem
      (11 / 10 : ℝ) := by
  refine Or.inr (Or.inl ?_)
  have hrepr :
      hypotenuseNormalization_decimalTwoDigitThreeExponentFormat.normalizedExponentRepresentation
        (11 / 10 : ℝ) 1 := by
    refine ⟨false, 11, ?_, ?_, ?_⟩
    · norm_num [hypotenuseNormalization_decimalTwoDigitThreeExponentFormat,
        normalizedMantissa, mantissaInRange, minNormalMantissa]
    · norm_num [hypotenuseNormalization_decimalTwoDigitThreeExponentFormat,
        exponentInRange]
    · norm_num [hypotenuseNormalization_decimalTwoDigitThreeExponentFormat,
        normalizedValue, signValue, betaR]
  exact
    hypotenuseNormalization_decimalTwoDigitThreeExponentFormat.normalizedExponentRepresentation_normalizedSystem
      hrepr

/-- The source no-underflow audit for the two squared inputs in the naive
 computation. This is intentionally only the square-stage
underflow condition, not a full hardware exception model for every operation. -/
def hypotenuseNormalization_noSquareUnderflowInputs
    (fmt : FloatingPointFormat) (x y : ℝ) : Prop :=
  ¬ fmt.finiteUnderflowRange (BasicOp.exact BasicOp.mul x x) ∧
    ¬ fmt.finiteUnderflowRange (BasicOp.exact BasicOp.mul y y)

/-- In the repository's range predicate, an exact zero square is always in the
finite-underflow range. Thus any witness satisfying a
no-square-underflow side condition cannot use a zero component. -/
theorem hypotenuseNormalization_zero_square_finiteUnderflowRange
    (fmt : FloatingPointFormat) :
    fmt.finiteUnderflowRange (BasicOp.exact BasicOp.mul (0 : ℝ) 0) := by
  rw [finiteUnderflowRange]
  simpa [BasicOp.exact] using fmt.minNormalMagnitude_pos

theorem hypotenuseNormalization_first_square_underflows_of_x_eq_zero
    (fmt : FloatingPointFormat) {x : ℝ} (hx : x = 0) :
    fmt.finiteUnderflowRange (BasicOp.exact BasicOp.mul x x) := by
  subst hx
  simpa using fmt.hypotenuseNormalization_zero_square_finiteUnderflowRange

theorem hypotenuseNormalization_second_square_underflows_of_y_eq_zero
    (fmt : FloatingPointFormat) {y : ℝ} (hy : y = 0) :
    fmt.finiteUnderflowRange (BasicOp.exact BasicOp.mul y y) := by
  subst hy
  simpa using fmt.hypotenuseNormalization_zero_square_finiteUnderflowRange

theorem hypotenuseNormalization_components_ne_zero_of_no_square_underflow
    (fmt : FloatingPointFormat) {x y : ℝ}
    (hxx : ¬ fmt.finiteUnderflowRange (BasicOp.exact BasicOp.mul x x))
    (hyy : ¬ fmt.finiteUnderflowRange (BasicOp.exact BasicOp.mul y y)) :
    x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · intro hx
    exact hxx (fmt.hypotenuseNormalization_first_square_underflows_of_x_eq_zero hx)
  · intro hy
    exact hyy (fmt.hypotenuseNormalization_second_square_underflows_of_y_eq_zero hy)

theorem hypotenuseNormalization_components_ne_zero_of_noSquareUnderflowInputs
    (fmt : FloatingPointFormat) {x y : ℝ}
    (h : fmt.hypotenuseNormalization_noSquareUnderflowInputs x y) :
    x ≠ 0 ∧ y ≠ 0 :=
  fmt.hypotenuseNormalization_components_ne_zero_of_no_square_underflow h.1 h.2

/-- In the one-digit decimal format, `(3/2)*(3/2) = 9/4` rounds down to `2`. -/
theorem hypotenuseNormalization_decimalOneDigitThreeExponent_mul_three_halves_rounds_to_two :
    decimalOneDigitThreeExponentFormat.finiteRoundToEvenOp
        BasicOp.mul (3 / 2 : ℝ) (3 / 2) = 2 := by
  let fmt := decimalOneDigitThreeExponentFormat
  let a : ℝ := fmt.normalizedValue false 2 1
  let b : ℝ := fmt.normalizedValue false 3 1
  let x : ℝ := (9 / 4 : ℝ)
  have hm : fmt.normalizedMantissa 2 := by
    norm_num [fmt, decimalOneDigitThreeExponentFormat, normalizedMantissa,
      mantissaInRange, minNormalMantissa]
  have hmnext : fmt.normalizedMantissa (2 + 1) := by
    norm_num [fmt, decimalOneDigitThreeExponentFormat, normalizedMantissa,
      mantissaInRange, minNormalMantissa]
  have hadj : fmt.realOrderAdjacentNormalized a b :=
    fmt.realOrderAdjacentNormalized_of_sameExponentAdjacentNormalized
      ⟨false, 2, (1 : ℤ), hm, hmnext, Or.inl ⟨rfl, rfl⟩⟩
  have hstrict : a < x ∧ x < b := by
    norm_num [x, a, b, fmt, decimalOneDigitThreeExponentFormat,
      normalizedValue, signValue, betaR]
  have hxrange : fmt.finiteNormalRange x := by
    rw [finiteNormalRange]
    have hxnonneg : 0 ≤ x := by norm_num [x]
    rw [abs_of_nonneg hxnonneg]
    constructor
    · norm_num [x, fmt, decimalOneDigitThreeExponentFormat,
        minNormalMagnitude, betaR]
    · have hmax : fmt.maxFiniteMagnitude = 90 := by
        norm_num [fmt, decimalOneDigitThreeExponentFormat,
          maxFiniteMagnitude, betaR]
        rfl
      simpa [x, hmax] using (by norm_num : (9 / 4 : ℝ) ≤ 90)
  have hpolicy :
      fmt.sourceRoundToEvenEvidence x (fmt.finiteRoundToEven x) :=
    fmt.finiteRoundToEven_sourceRoundToEvenEvidence_of_finiteNormalRange hxrange
  have hleftCloser : |x - a| < |x - b| := by
    norm_num [x, a, b, fmt, decimalOneDigitThreeExponentFormat,
      normalizedValue, signValue, betaR]
  have hround : fmt.finiteRoundToEven x = a :=
    fmt.sourceRoundToEvenEvidence_eq_left_of_realOrderAdjacent_strict_between_left_closer
      hpolicy hadj hstrict hleftCloser
  have htarget :
      fmt.finiteRoundToEven ((3 / 2 : ℝ) * (3 / 2)) = a := by
    have hxmul : ((3 / 2 : ℝ) * (3 / 2)) = x := by norm_num [x]
    rw [hxmul]
    exact hround
  have ha : a = (2 : ℝ) := by
    norm_num [a, fmt, decimalOneDigitThreeExponentFormat, normalizedValue,
      signValue, betaR]
  simpa [finiteRoundToEvenOp, BasicOp.exact, ha] using htarget

/-- The zero square in the finite trace is exact. -/
theorem hypotenuseNormalization_decimalOneDigitThreeExponent_zero_square_exact :
    decimalOneDigitThreeExponentFormat.finiteRoundToEvenOp
        BasicOp.mul (0 : ℝ) 0 = 0 := by
  have hfin :
      decimalOneDigitThreeExponentFormat.finiteSystem
        (BasicOp.exact BasicOp.mul (0 : ℝ) 0) := by
    norm_num [BasicOp.exact]
    exact decimalOneDigitThreeExponentFormat.finiteSystem_zero
  have hround :=
    decimalOneDigitThreeExponentFormat.finiteRoundToEvenOp_eq_exact_of_finiteSystem
      (op := BasicOp.mul) (x := (0 : ℝ)) (y := (0 : ℝ)) hfin
  change decimalOneDigitThreeExponentFormat.finiteRoundToEvenOp
      BasicOp.mul (0 : ℝ) 0 = (0 : ℝ) * 0 at hround
  norm_num at hround
  exact hround

/-- Adding the rounded zero square to the rounded first square is exact. -/
theorem hypotenuseNormalization_decimalOneDigitThreeExponent_add_two_zero_exact :
    decimalOneDigitThreeExponentFormat.finiteRoundToEvenOp
        BasicOp.add (2 : ℝ) 0 = 2 := by
  have hfin :
      decimalOneDigitThreeExponentFormat.finiteSystem
        (BasicOp.exact BasicOp.add (2 : ℝ) 0) := by
    norm_num [BasicOp.exact]
    exact decimalOneDigitThreeExponentFormat_finiteSystem_two
  have hround :=
    decimalOneDigitThreeExponentFormat.finiteRoundToEvenOp_eq_exact_of_finiteSystem
      (op := BasicOp.add) (x := (2 : ℝ)) (y := (0 : ℝ)) hfin
  change decimalOneDigitThreeExponentFormat.finiteRoundToEvenOp
      BasicOp.add (2 : ℝ) 0 = (2 : ℝ) + 0 at hround
  norm_num at hround
  exact hround

/-- The final division `(3/2)/1` is a midpoint tie and rounds to `2`. -/
theorem hypotenuseNormalization_decimalOneDigitThreeExponent_div_three_halves_one_rounds_to_two :
    decimalOneDigitThreeExponentFormat.finiteRoundToEvenOp
        BasicOp.div (3 / 2 : ℝ) 1 = 2 := by
  change decimalOneDigitThreeExponentFormat.finiteRoundToEven
      ((3 / 2 : ℝ) / 1) = 2
  have harg : ((3 / 2 : ℝ) / 1) = (((1 : ℝ) + 2) / 2) := by
    norm_num
  rw [harg]
  exact decimalOneDigitThreeExponent_midpoint_one_two_rounds_to_two

/-- Range audit for the concrete one-digit selector trace. The
nonzero exact intermediates used by the trace are finite-normal, but the exact
zero square is in the finite underflow range of this source predicate. -/
theorem hypotenuseNormalization_decimalOneDigitThreeExponent_exact_trace_range_audit :
    decimalOneDigitThreeExponentFormat.finiteNormalRange
        (BasicOp.exact BasicOp.mul (3 / 2 : ℝ) (3 / 2)) ∧
      decimalOneDigitThreeExponentFormat.finiteUnderflowRange
        (BasicOp.exact BasicOp.mul (0 : ℝ) 0) ∧
      decimalOneDigitThreeExponentFormat.finiteNormalRange
        (BasicOp.exact BasicOp.add (2 : ℝ) 0) ∧
      decimalOneDigitThreeExponentFormat.finiteNormalRange (Real.sqrt (2 : ℝ)) ∧
      decimalOneDigitThreeExponentFormat.finiteNormalRange
        (BasicOp.exact BasicOp.div (3 / 2 : ℝ) 1) := by
  let fmt := decimalOneDigitThreeExponentFormat
  have hmul :
      fmt.finiteNormalRange
        (BasicOp.exact BasicOp.mul (3 / 2 : ℝ) (3 / 2)) := by
    rw [finiteNormalRange]
    constructor
    · norm_num [BasicOp.exact, fmt, decimalOneDigitThreeExponentFormat,
        minNormalMagnitude, betaR]
    · have hmax : fmt.maxFiniteMagnitude = (90 : ℝ) := by
        norm_num [fmt, decimalOneDigitThreeExponentFormat,
          maxFiniteMagnitude, betaR]
        rfl
      rw [hmax]
      norm_num [BasicOp.exact]
  have hzero :
      fmt.finiteUnderflowRange (BasicOp.exact BasicOp.mul (0 : ℝ) 0) := by
    rw [finiteUnderflowRange]
    norm_num [BasicOp.exact, fmt, decimalOneDigitThreeExponentFormat,
      minNormalMagnitude, betaR]
  have hadd :
      fmt.finiteNormalRange (BasicOp.exact BasicOp.add (2 : ℝ) 0) := by
    rw [finiteNormalRange]
    constructor
    · norm_num [BasicOp.exact, fmt, decimalOneDigitThreeExponentFormat,
        minNormalMagnitude, betaR]
    · have hmax : fmt.maxFiniteMagnitude = (90 : ℝ) := by
        norm_num [fmt, decimalOneDigitThreeExponentFormat,
          maxFiniteMagnitude, betaR]
        rfl
      rw [hmax]
      norm_num [BasicOp.exact]
  have hsqrt : fmt.finiteNormalRange (Real.sqrt (2 : ℝ)) := by
    rw [finiteNormalRange]
    rw [abs_of_nonneg (Real.sqrt_nonneg 2)]
    constructor
    · have hroot_gt_one : (1 : ℝ) < Real.sqrt 2 := by
        exact Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
      have hmin : fmt.minNormalMagnitude = (1 / 10 : ℝ) := by
        norm_num [fmt, decimalOneDigitThreeExponentFormat,
          minNormalMagnitude, betaR]
      rw [hmin]
      linarith
    · have hroot_lt_two : Real.sqrt (2 : ℝ) < 2 := by
        rw [Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2)
          (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hmax : fmt.maxFiniteMagnitude = (90 : ℝ) := by
        norm_num [fmt, decimalOneDigitThreeExponentFormat,
          maxFiniteMagnitude, betaR]
        rfl
      rw [hmax]
      linarith
  have hdiv :
      fmt.finiteNormalRange (BasicOp.exact BasicOp.div (3 / 2 : ℝ) 1) := by
    rw [finiteNormalRange]
    constructor
    · norm_num [BasicOp.exact, fmt, decimalOneDigitThreeExponentFormat,
        minNormalMagnitude, betaR]
    · have hmax : fmt.maxFiniteMagnitude = (90 : ℝ) := by
        norm_num [fmt, decimalOneDigitThreeExponentFormat,
          maxFiniteMagnitude, betaR]
        rfl
      rw [hmax]
      norm_num [BasicOp.exact]
  exact ⟨hmul, hzero, hadd, hsqrt, hdiv⟩

/-- A concrete finite round-to-even trace of the naive path:
the exact ratio for `(3/2,0)` is `1`, but the rounded operation sequence
returns `2`. -/
theorem hypotenuseNormalization_decimalOneDigitThreeExponent_computed_ratio_eq_two :
    hypotenuseNormalization_finiteComputedRatio decimalOneDigitThreeExponentFormat
        (3 / 2 : ℝ) 0 = 2 := by
  simp [hypotenuseNormalization_finiteComputedRatio,
    hypotenuseNormalization_decimalOneDigitThreeExponent_mul_three_halves_rounds_to_two,
    hypotenuseNormalization_decimalOneDigitThreeExponent_zero_square_exact,
    hypotenuseNormalization_decimalOneDigitThreeExponent_add_two_zero_exact,
    roundedSqrtSquare_decimalOneDigitThreeExponent_sqrt_two_rounds_to_one,
    hypotenuseNormalization_decimalOneDigitThreeExponent_div_three_halves_one_rounds_to_two]

/-- The concrete finite round-to-even trace exceeds `1`. -/
theorem hypotenuseNormalization_decimalOneDigitThreeExponent_computed_ratio_gt_one :
    1 <
      hypotenuseNormalization_finiteComputedRatio decimalOneDigitThreeExponentFormat
        (3 / 2 : ℝ) 0 := by
  rw [hypotenuseNormalization_decimalOneDigitThreeExponent_computed_ratio_eq_two]
  norm_num

/--  's phenomenon occurs for a concrete finite round-to-even
selector operation sequence, not only for an abstract standard-model witness. -/
theorem hypotenuseNormalization_decimalOneDigitThreeExponent_finite_selector_counterexample :
    ∃ fmt : FloatingPointFormat, ∃ x y : ℝ,
      hypotenuseNormalization_exactRatio x y = 1 ∧
        1 < hypotenuseNormalization_finiteComputedRatio fmt x y := by
  exact
    ⟨decimalOneDigitThreeExponentFormat, (3 / 2 : ℝ), 0,
      hypotenuseNormalization_exact_three_halves_zero_ratio_eq_one,
      hypotenuseNormalization_decimalOneDigitThreeExponent_computed_ratio_gt_one⟩

theorem hypotenuseNormalization_decimalOneDigitThreeExponent_trace_not_noSquareUnderflowInputs :
    ¬ hypotenuseNormalization_noSquareUnderflowInputs
      decimalOneDigitThreeExponentFormat (3 / 2 : ℝ) 0 := by
  intro h
  exact h.2
    (decimalOneDigitThreeExponentFormat.hypotenuseNormalization_second_square_underflows_of_y_eq_zero
      rfl)

theorem hypotenuseNormalization_decimalOneDigitThreeExponent_trace_exceeds_one_but_fails_source_audit :
    hypotenuseNormalization_exactRatio (3 / 2 : ℝ) 0 = 1 ∧
      1 < hypotenuseNormalization_finiteComputedRatio decimalOneDigitThreeExponentFormat
        (3 / 2 : ℝ) 0 ∧
      ¬ decimalOneDigitThreeExponentFormat.finiteSystem (3 / 2 : ℝ) ∧
      ¬ hypotenuseNormalization_noSquareUnderflowInputs
        decimalOneDigitThreeExponentFormat (3 / 2 : ℝ) 0 := by
  exact ⟨hypotenuseNormalization_exact_three_halves_zero_ratio_eq_one,
    hypotenuseNormalization_decimalOneDigitThreeExponent_computed_ratio_gt_one,
    hypotenuseNormalization_decimalOneDigitThreeExponent_three_halves_not_finiteSystem,
    hypotenuseNormalization_decimalOneDigitThreeExponent_trace_not_noSquareUnderflowInputs⟩

end FloatingPointFormat
end NumStability

end
