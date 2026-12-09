import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-!
# CalculatorWords Basic

Upside-down calculator digit decoding. See, *
citing
Smith [1051, 1975].
-/

namespace NumStability

/-- Glyphs readable from calculator digits after turning the display upside
down. -/
inductive CalculatorGlyph where
  | O | I | E | H | S | G | L | B
  deriving DecidableEq, Repr

/-- Upside-down interpretation of a single calculator digit.  Both `6` and
`9` are read as `G`. -/
def invertedCalculatorDigit : Nat → Option CalculatorGlyph
  | 0 => some .O
  | 1 => some .I
  | 3 => some .E
  | 4 => some .H
  | 5 => some .S
  | 6 => some .G
  | 7 => some .L
  | 8 => some .B
  | 9 => some .G
  | _ => none

/-- Interpret a left-to-right calculator digit list after turning the display
upside down. -/
def calculatorInvertDigits : List Nat → Option (List CalculatorGlyph)
  | [] => some []
  | d :: ds => do
      let rest ← calculatorInvertDigits ds
      let g ← invertedCalculatorDigit d
      pure (rest ++ [g])

end NumStability
