/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.DirectSearch.Multidirectional.InitialSimplexGeometry
import ComputationalMathematics.Source.DirectSearch.Multidirectional.Simplex
import Mathlib.Tactic

namespace NumStability

/-! # Right-Angled Initial Simplex

The right-angled initial-simplex construction from and its edge geometry.
-/

/--   / Torczon right-angled starting simplex: it contains `x₀`
as its base and adds one scaled coordinate vector for each other vertex. -/
noncomputable def directSearchRightAngledSimplex {n : Nat}
    (x0 : RVec n) : MDSSimplex n where
  base := x0
  other := fun i j =>
    x0 j + if j = i then MDSInitialScale x0 else 0

@[simp] theorem RightAngledSimplex_base {n : Nat} (x0 : RVec n) :
    (directSearchRightAngledSimplex x0).base = x0 := rfl

/-- Every right-angled edge joined to `x₀` has the printed scale as its
Euclidean length (squared form). -/
theorem RightAngledSimplex_edge_sq {n : Nat}
    (x0 : RVec n) (i : Fin n) :
    SquaredDistance ((directSearchRightAngledSimplex x0).other i) x0 =
      MDSInitialScale x0 ^ 2 := by
  unfold SquaredDistance directSearchRightAngledSimplex
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- Euclidean edge-length form of the same scaling statement. -/
theorem RightAngledSimplex_edge_length {n : Nat}
    (x0 : RVec n) (i : Fin n) :
    Real.sqrt
        (SquaredDistance ((directSearchRightAngledSimplex x0).other i) x0) =
      MDSInitialScale x0 := by
  rw [RightAngledSimplex_edge_sq]
  exact Real.sqrt_sq (MDSInitialScale_nonneg x0)

/-- Distinct coordinate edges of the constructed simplex are orthogonal,
which justifies the source term “right-angled”. -/
theorem RightAngledSimplex_edges_orthogonal {n : Nat}
    (x0 : RVec n) (i k : Fin n) (hik : i ≠ k) :
    edgeDot x0
      ((directSearchRightAngledSimplex x0).other i)
      ((directSearchRightAngledSimplex x0).other k) = 0 := by
  unfold edgeDot directSearchRightAngledSimplex
  apply Finset.sum_eq_zero
  intro j _
  by_cases hji : j = i <;> by_cases hjk : j = k
  · subst j
    exact (hik hjk).elim
  · subst j
    simp [hik]
  · subst j
    simp [Ne.symm hik]
  · simp [hji, hjk]

end NumStability
