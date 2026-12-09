/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Endpoint-bracket form of the autonomous integral law

 writes the endpoint difference as the negative
endpoint bracket. The premise is the ordinary section-mass derivative from
; this target records only the signed rewriting.
-/

open MeasureTheory

namespace NumStability.ConservationLaws

/-- The endpoint bracket in the relation has the sign of the mass balance in the relation. -/
def autonomousBracketBalanceTarget : Prop :=
  ∀ (q : ℝ → ℝ → ℝ) (flux : ℝ → ℝ) (a b t : ℝ),
    a < b →
      (HasDerivAt (fun τ => ∫ x in a..b, q x τ)
          (flux (q a t) - flux (q b t)) t ↔
        HasDerivAt (fun τ => ∫ x in a..b, q x τ)
          (-(flux (q b t) - flux (q a t))) t)

end NumStability.ConservationLaws
