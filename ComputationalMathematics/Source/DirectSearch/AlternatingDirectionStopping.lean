/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import Mathlib.Basic.Real.Basic

namespace NumStability

/-! # Alternating Direction Stopping

The relative-increase stopping predicate for alternating-directions search.
-/

/-- the alternating-
directions relative-increase stopping test. -/
def adConverged (tol fPrev fNow : ℝ) : Prop :=
  fNow - fPrev ≤ tol * |fPrev|

end NumStability
