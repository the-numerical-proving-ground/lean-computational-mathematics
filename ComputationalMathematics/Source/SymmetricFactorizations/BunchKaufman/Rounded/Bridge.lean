import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.ActualSelector
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.Exact.Trace
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.CompletePivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.PartialPivoting

/-!
# BunchKaufmanRoundedBridge

Canonical owner materialized from the reviewed route contract.
-/

/-
the source-honest bridge from the actual selected
two-by-two GEPP solve to.

The older `FlMixedPivots` interface contains an additional exact absolute
coupling

  |w_i| |c_j| <= |w_i| |E| |w_j|.

That inequality is true for an exact solve `E w_j = c_j`, but it is not a
consequence of the rounded-solve premise `(E + Delta E) w_j = c_j`.
This file records the implication that *is* valid, transports it to the actual
finite selector/GEPP producer, and gives a concrete small-unit-roundoff witness
showing why the stronger coupling cannot be used as the recursive handoff.
-/

open scoped BigOperators

namespace NumStability

/-! ## The exact consequence of -/

/-- The absolute matrix-vector row envelope appearing in the componentwise
residual consequence of the relation. -/
noncomputable def twoByTwoAbsRow
    (E : Fin 2 -> Fin 2 -> Real) (y : Fin 2 -> Real) (p : Fin 2) : Real :=
  ∑ q : Fin 2, |E p q| * |y q|

/-- Absolute bilinear envelope `|x|^T |E| |y|`. -/
noncomputable def twoByTwoAbsBilinear
    (x : Fin 2 -> Real) (E : Fin 2 -> Fin 2 -> Real)
    (y : Fin 2 -> Real) : Real :=
  ∑ p : Fin 2, ∑ q : Fin 2, |x p| * |E p q| * |y q|

/-- A componentwise backward-stable two-by-two solve gives the corresponding
componentwise residual bound.  This is the source-honest bridge from
`(E + Delta E)y = f`, `|Delta E| <= c u |E|` to the relation's residual form. -/
theorem twoByTwoPivotSolveStable_residual
    (u c : Real) (E DeltaE : Fin 2 -> Fin 2 -> Real)
    (y f : Fin 2 -> Real)
    (hstable : twoByTwoPivotSolveStable u c E DeltaE)
    (heq : ∀ p : Fin 2, ∑ q : Fin 2, (E p q + DeltaE p q) * y q = f p) :
    ∀ p : Fin 2,
      |(∑ q : Fin 2, E p q * y q) - f p| <=
        c * u * twoByTwoAbsRow E y p := by
  intro p
  have hres :
      (∑ q : Fin 2, E p q * y q) - f p =
        -(∑ q : Fin 2, DeltaE p q * y q) := by
    rw [← heq p]
    simp_rw [add_mul, Finset.sum_add_distrib]
    ring
  rw [hres, abs_neg]
  calc
    |∑ q : Fin 2, DeltaE p q * y q| <=
        ∑ q : Fin 2, |DeltaE p q * y q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q : Fin 2, |DeltaE p q| * |y q| := by
      apply Finset.sum_congr rfl
      intro q _
      rw [abs_mul]
    _ <= ∑ q : Fin 2, (c * u * |E p q|) * |y q| := by
      apply Finset.sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_right (hstable p q) (abs_nonneg _)
    _ = c * u * twoByTwoAbsRow E y p := by
      simp only [twoByTwoAbsRow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring

/-- The corrected additive absolute coupling.  A rounded solve gives

`|x|^T |f| <= |x|^T |E| |y| + |x|^T |Delta E| |y|`,

not the same statement with the second term deleted. -/
theorem twoByTwoSolve_abs_coupling_additive
    (E DeltaE : Fin 2 -> Fin 2 -> Real) (x y f : Fin 2 -> Real)
    (heq : ∀ p : Fin 2, ∑ q : Fin 2, (E p q + DeltaE p q) * y q = f p) :
    (∑ p : Fin 2, |x p| * |f p|) <=
      twoByTwoAbsBilinear x E y +
        twoByTwoAbsBilinear x DeltaE y := by
  calc
    (∑ p : Fin 2, |x p| * |f p|) <=
        ∑ p : Fin 2, |x p| *
          (twoByTwoAbsRow E y p +
            twoByTwoAbsRow DeltaE y p) := by
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [← heq p]
      simp_rw [add_mul, Finset.sum_add_distrib]
      calc
        |(∑ q : Fin 2, E p q * y q) +
            ∑ q : Fin 2, DeltaE p q * y q| <=
            |∑ q : Fin 2, E p q * y q| +
              |∑ q : Fin 2, DeltaE p q * y q| := abs_add_le _ _
        _ <= (∑ q : Fin 2, |E p q * y q|) +
            ∑ q : Fin 2, |DeltaE p q * y q| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _)
            (Finset.abs_sum_le_sum_abs _ _)
        _ = twoByTwoAbsRow E y p +
            twoByTwoAbsRow DeltaE y p := by
          simp only [twoByTwoAbsRow, abs_mul]
    _ = twoByTwoAbsBilinear x E y +
        twoByTwoAbsBilinear x DeltaE y := by
      simp only [twoByTwoAbsRow,
        twoByTwoAbsBilinear, mul_add, Finset.sum_add_distrib]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      · apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring

/-- The perturbation term in the corrected coupling is controlled by the
componentwise perturbation budget. -/
theorem twoByTwoAbsBilinear_perturbation_le
    (u c : Real) (E DeltaE : Fin 2 -> Fin 2 -> Real)
    (x y : Fin 2 -> Real)
    (hstable : twoByTwoPivotSolveStable u c E DeltaE) :
    twoByTwoAbsBilinear x DeltaE y <=
      c * u * twoByTwoAbsBilinear x E y := by
  calc
    twoByTwoAbsBilinear x DeltaE y <=
        ∑ p : Fin 2, ∑ q : Fin 2,
          |x p| * (c * u * |E p q|) * |y q| := by
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hstable p q) (abs_nonneg _))
        (abs_nonneg _)
    _ = c * u * twoByTwoAbsBilinear x E y := by
      simp only [twoByTwoAbsBilinear, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      ring

/-- Source-valid multiplicative form of the corrected absolute coupling. -/
theorem twoByTwoPivotSolveStable_abs_coupling
    (u c : Real) (E DeltaE : Fin 2 -> Fin 2 -> Real)
    (x y f : Fin 2 -> Real)
    (hstable : twoByTwoPivotSolveStable u c E DeltaE)
    (heq : ∀ p : Fin 2, ∑ q : Fin 2, (E p q + DeltaE p q) * y q = f p) :
    (∑ p : Fin 2, |x p| * |f p|) <=
      (1 + c * u) * twoByTwoAbsBilinear x E y := by
  calc
    (∑ p : Fin 2, |x p| * |f p|) <=
        twoByTwoAbsBilinear x E y +
          twoByTwoAbsBilinear x DeltaE y :=
      twoByTwoSolve_abs_coupling_additive E DeltaE x y f heq
    _ <= twoByTwoAbsBilinear x E y +
        c * u * twoByTwoAbsBilinear x E y :=
      add_le_add_right
        (twoByTwoAbsBilinear_perturbation_le
          u c E DeltaE x y hstable)
        (twoByTwoAbsBilinear x E y)
    _ = (1 + c * u) * twoByTwoAbsBilinear x E y := by ring

/-! ## Actual case-(4) producer -/

/-- The actual selected GEPP solve at a case-(4) node satisfies the residual
form of the equation, with the produced constant `36`. No residual or
perturbation conclusion is assumed: both come from the executable solve. -/
theorem flSelectedTwoByTwoSolve_residual
    (fp : FPModel) (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2)
    {n : Nat} (hn : 0 < n) (A : Fin n -> Fin n -> Real)
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch hn
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (hsecond : flSelectedTwoByTwoSecondPivot fp hn A ≠ 0)
    (z : Fin n -> Real) :
    ∀ p : Fin 2,
      |(∑ q : Fin 2,
          bunchKaufmanSelectedTwoBlock hn A p q *
            flSelectedTwoByTwoSolve fp hn A z q) -
        z (Fin.cases (firstIndex hn)
          (fun _ => bunchKaufmanMaxRow hn A) p)| <=
      36 * fp.u *
        twoByTwoAbsRow
          (bunchKaufmanSelectedTwoBlock hn A)
          (flSelectedTwoByTwoSolve fp hn A z) p := by
  obtain ⟨DeltaE, hstable, heq⟩ :=
    flSelectedTwoByTwoSolve_selected_tridiagonal fp hval9 hsmall9
      hn A hA z hbranch hsecond
  exact twoByTwoPivotSolveStable_residual
    fp.u 36 (bunchKaufmanSelectedTwoBlock hn A) DeltaE
    (flSelectedTwoByTwoSolve fp hn A z)
    (fun p => z (Fin.cases (firstIndex hn)
      (fun _ => bunchKaufmanMaxRow hn A) p))
    hstable heq

set_option maxHeartbeats 900000 in
/-- The actual selected GEPP solve supplies the corrected absolute coupling,
including the unavoidable `(1 + 36 u)` factor. -/
theorem flSelectedTwoByTwoSolve_abs_coupling
    (fp : FPModel) (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2)
    {n : Nat} (hn : 0 < n) (A : Fin n -> Fin n -> Real)
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch hn
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (hsecond : flSelectedTwoByTwoSecondPivot fp hn A ≠ 0)
    (z : Fin n -> Real) (x : Fin 2 -> Real) :
    (∑ p : Fin 2, |x p| *
      |z (Fin.cases (firstIndex hn)
        (fun _ => bunchKaufmanMaxRow hn A) p)|) <=
      (1 + 36 * fp.u) *
        twoByTwoAbsBilinear x
          (bunchKaufmanSelectedTwoBlock hn A)
          (flSelectedTwoByTwoSolve fp hn A z) := by
  obtain ⟨DeltaE, hstable, heq⟩ :=
    flSelectedTwoByTwoSolve_selected_tridiagonal fp hval9 hsmall9
      hn A hA z hbranch hsecond
  exact twoByTwoPivotSolveStable_abs_coupling
    fp.u 36 (bunchKaufmanSelectedTwoBlock hn A) DeltaE x
    (flSelectedTwoByTwoSolve fp hn A z)
    (fun p => z (Fin.cases (firstIndex hn)
      (fun _ => bunchKaufmanMaxRow hn A) p))
    hstable heq

/-- Residual-form certificate at every selected two-by-two node of an exact
 selector trace. This predicate deliberately records the local
rounded solve theorem, not the stronger `FlMixedPivots` absolute coupling. -/
noncomputable def ExactBunchKaufmanPivotTrace.allSelectedTwoResidualsBounded
    (fp : FPModel) : {n : Nat} ->
    {A : BunchKaufmanMatrix n} ->
    ExactBunchKaufmanPivotTrace A -> Prop
  | _, _, .nil _ => True
  | _, _, .noAction _ _ _ tail => tail.allSelectedTwoResidualsBounded fp
  | _, _, .case1 _ _ _ tail => tail.allSelectedTwoResidualsBounded fp
  | _, _, .case2 _ _ _ tail => tail.allSelectedTwoResidualsBounded fp
  | _, _, .case3 _ _ _ tail => tail.allSelectedTwoResidualsBounded fp
  | _, _, .case4 A _ _ tail =>
      (∀ z : Fin (_ + 2) -> Real, ∀ p : Fin 2,
        |(∑ q : Fin 2,
            bunchKaufmanSelectedTwoBlock (by omega) A p q *
              flSelectedTwoByTwoSolve fp (by omega) A z q) -
          z (Fin.cases (firstIndex (by omega))
            (fun _ => bunchKaufmanMaxRow (by omega) A) p)| <=
        36 * fp.u *
          twoByTwoAbsRow
            (bunchKaufmanSelectedTwoBlock (by omega) A)
            (flSelectedTwoByTwoSolve fp (by omega) A z) p) ∧
      tail.allSelectedTwoResidualsBounded fp

/-- The actual recursive selector trace produces the source-valid residual
certificate at every case-(4) node under the genuine GEPP run domain. -/
theorem ExactBunchKaufmanPivotTrace.allSelectedTwoResidualsBounded_of_runDomain
    (fp : FPModel) (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) :
    ∀ {n : Nat} {A : BunchKaufmanMatrix n}
      (trace : ExactBunchKaufmanPivotTrace A),
      trace.twoSolveRunDomain fp -> trace.allSelectedTwoResidualsBounded fp := by
  intro n A trace
  induction trace with
  | nil => simp [ExactBunchKaufmanPivotTrace.twoSolveRunDomain,
      ExactBunchKaufmanPivotTrace.allSelectedTwoResidualsBounded]
  | noAction A hA hbranch tail ih =>
      simpa [ExactBunchKaufmanPivotTrace.twoSolveRunDomain,
        ExactBunchKaufmanPivotTrace.allSelectedTwoResidualsBounded] using ih
  | case1 A hA hbranch tail ih =>
      simpa [ExactBunchKaufmanPivotTrace.twoSolveRunDomain,
        ExactBunchKaufmanPivotTrace.allSelectedTwoResidualsBounded] using ih
  | case2 A hA hbranch tail ih =>
      simpa [ExactBunchKaufmanPivotTrace.twoSolveRunDomain,
        ExactBunchKaufmanPivotTrace.allSelectedTwoResidualsBounded] using ih
  | case3 A hA hbranch tail ih =>
      simpa [ExactBunchKaufmanPivotTrace.twoSolveRunDomain,
        ExactBunchKaufmanPivotTrace.allSelectedTwoResidualsBounded] using ih
  | case4 A hA hbranch tail ih =>
      intro hrun
      rcases hrun with ⟨hsecond, htail⟩
      refine ⟨?_, ih htail⟩
      intro z p
      exact flSelectedTwoByTwoSolve_residual
        fp hval9 hsmall9 (by omega) A hA hbranch hsecond z p

/-- Corrected absolute-coupling certificate at every selected two-by-two node
of the recursive exact selector trace.  The factor `(1 + 36 u)` is essential:
the exact coefficient-one coupling in `FlMixedPivots` is not a consequence of
the rounded solve model. -/
noncomputable def ExactBunchKaufmanPivotTrace.allSelectedTwoCouplingsBounded
    (fp : FPModel) : {n : Nat} ->
    {A : BunchKaufmanMatrix n} ->
    ExactBunchKaufmanPivotTrace A -> Prop
  | _, _, .nil _ => True
  | _, _, .noAction _ _ _ tail => tail.allSelectedTwoCouplingsBounded fp
  | _, _, .case1 _ _ _ tail => tail.allSelectedTwoCouplingsBounded fp
  | _, _, .case2 _ _ _ tail => tail.allSelectedTwoCouplingsBounded fp
  | _, _, .case3 _ _ _ tail => tail.allSelectedTwoCouplingsBounded fp
  | _, _, .case4 A _ _ tail =>
      (∀ z : Fin (_ + 2) -> Real, ∀ x : Fin 2 -> Real,
        (∑ p : Fin 2, |x p| *
          |z (Fin.cases (firstIndex (by omega))
            (fun _ => bunchKaufmanMaxRow (by omega) A) p)|) <=
          (1 + 36 * fp.u) *
            twoByTwoAbsBilinear x
              (bunchKaufmanSelectedTwoBlock (by omega) A)
              (flSelectedTwoByTwoSolve fp (by omega) A z)) ∧
      tail.allSelectedTwoCouplingsBounded fp

/-- The actual recursive selector trace produces the corrected `(1 + 36 u)`
absolute coupling at every case-(4) node under the genuine GEPP run domain. -/
theorem ExactBunchKaufmanPivotTrace.allSelectedTwoCouplingsBounded_of_runDomain
    (fp : FPModel) (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) :
    ∀ {n : Nat} {A : BunchKaufmanMatrix n}
      (trace : ExactBunchKaufmanPivotTrace A),
      trace.twoSolveRunDomain fp -> trace.allSelectedTwoCouplingsBounded fp := by
  intro n A trace
  induction trace with
  | nil => simp [ExactBunchKaufmanPivotTrace.twoSolveRunDomain,
      ExactBunchKaufmanPivotTrace.allSelectedTwoCouplingsBounded]
  | noAction A hA hbranch tail ih =>
      simpa [ExactBunchKaufmanPivotTrace.twoSolveRunDomain,
        ExactBunchKaufmanPivotTrace.allSelectedTwoCouplingsBounded] using ih
  | case1 A hA hbranch tail ih =>
      simpa [ExactBunchKaufmanPivotTrace.twoSolveRunDomain,
        ExactBunchKaufmanPivotTrace.allSelectedTwoCouplingsBounded] using ih
  | case2 A hA hbranch tail ih =>
      simpa [ExactBunchKaufmanPivotTrace.twoSolveRunDomain,
        ExactBunchKaufmanPivotTrace.allSelectedTwoCouplingsBounded] using ih
  | case3 A hA hbranch tail ih =>
      simpa [ExactBunchKaufmanPivotTrace.twoSolveRunDomain,
        ExactBunchKaufmanPivotTrace.allSelectedTwoCouplingsBounded] using ih
  | case4 A hA hbranch tail ih =>
      intro hrun
      rcases hrun with ⟨hsecond, htail⟩
      refine ⟨?_, ih htail⟩
      intro z x
      exact flSelectedTwoByTwoSolve_abs_coupling
        fp hval9 hsmall9 (by omega) A hA hbranch hsecond z x

/-! ## Why the old exact absolute coupling is not a consequence of the relation -/

/-- Even with `u = 1/1000`, a solve can satisfy the literal componentwise
tridiagonal solve backward-error perturbation model while the exact absolute coupling used by
`FlMixedPivots` fails.  Here `E = I`, `Delta E = u I`,
`y = (1000/1001,0)`, and `f = (1,0)`.

Thus a producer of the premise cannot honestly discharge that
field without an additive `|w_i||Delta E||w_j|` allowance. -/
theorem stable_solve_does_not_imply_exact_abs_coupling :
    ∃ (u c : Real) (E DeltaE : Fin 2 -> Fin 2 -> Real)
      (y f : Fin 2 -> Real),
      u = 1 / 1000 ∧ c = 1 ∧
      twoByTwoPivotSolveStable u c E DeltaE ∧
      (∀ p : Fin 2, ∑ q : Fin 2, (E p q + DeltaE p q) * y q = f p) ∧
      ¬ (|y 0| * |f 0| + |y 1| * |f 1| <=
        ∑ p : Fin 2, ∑ q : Fin 2, |y p| * |E p q| * |y q|) := by
  let E : Fin 2 -> Fin 2 -> Real := fun i j => if i = j then 1 else 0
  let DeltaE : Fin 2 -> Fin 2 -> Real :=
    fun i j => if i = j then 1 / 1000 else 0
  let y : Fin 2 -> Real := fun i => if i = 0 then 1000 / 1001 else 0
  let f : Fin 2 -> Real := fun i => if i = 0 then 1 else 0
  refine ⟨1 / 1000, 1, E, DeltaE, y, f, rfl, rfl, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, DeltaE]
  · intro p
    fin_cases p <;>
      norm_num [E, DeltaE, y, f, Fin.sum_univ_two]
  · norm_num [E, y, f, Fin.sum_univ_two]

end NumStability
