import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.KahanMatrix
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Analysis.MatrixSpectral
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.Analysis.SubtractionFold
import ComputationalMathematics.Analysis.Summation.ErrorBounds
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.LUFactorization.Pivoting.ShiftedSystemsAndExamples
import ComputationalMathematics.Source.LUFactorization.Pivoting.PivotSelection
import ComputationalMathematics.Source.LUFactorization.Pivoting.RowInterchanges
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.BackwardError
import ComputationalMathematics.Source.LUFactorization.Pivoting.GrowthFactors
import ComputationalMathematics.Source.LUFactorization.Structured.DiagonalDominance
import ComputationalMathematics.Source.LUFactorization.Structured.TridiagonalAndNonnegative
import ComputationalMathematics.Source.LUFactorization.Pivoting.DiagonalScaling
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.StageEntryBounds
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.ResolventBounds

/-!
# KahanSharpness Limit

Canonical destination for material split out of
`NumStability.Algorithms.CholeskyKahanSharpness` by wave W03 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators Topology

namespace NumStability

/-- The exact columns of `R₁₁⁻¹ R₁₂` for the Kahan factor. -/
noncomputable def kahanW (r m : ℕ) (c : ℝ) :
    Fin r → Fin m → ℝ :=
  fun i _ => -c * (1 + c) ^ (r - 1 - i.val)

/-- Embed a leading-block index into all columns of the rectangular factor. -/
def KahanLeadCol {r m : ℕ} (i : Fin r) : Fin (r + m) :=
  Fin.castLE (Nat.le_add_right r m) i

theorem kahanR_above {r n : ℕ} (c s : ℝ)
    {i : Fin r} {j : Fin n} (hij : i.val < j.val) :
    kahanR r n c s i j = -c * s ^ i.val := by
  unfold kahanR
  rw [ite_eq_right (by omega), ite_eq_left hij]

theorem kahanR_below {r n : ℕ} (c s : ℝ)
    {i : Fin r} {j : Fin n} (hji : j.val < i.val) :
    kahanR r n c s i j = 0 := by
  unfold kahanR
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

@[simp] theorem KahanW_last (r m : ℕ) (c : ℝ)
    (j : Fin m) :
    kahanW (r + 1) m c (Fin.last r) j = -c := by
  simp [kahanW]

theorem KahanW_succ_castSucc (r m : ℕ) (c : ℝ)
    (i : Fin r) (j : Fin m) :
    kahanW (r + 1) m c i.castSucc j =
      (1 + c) * kahanW r m c i j := by
  unfold kahanW
  change -c * (1 + c) ^ (r + 1 - 1 - i.val) =
    (1 + c) * (-c * (1 + c) ^ (r - 1 - i.val))
  have he : r + 1 - 1 - i.val = (r - 1 - i.val) + 1 := by omega
  rw [he, pow_succ]
  ring

theorem kahanR_succ_castSucc_castSucc (r m : ℕ) (c s : ℝ)
    (i k : Fin r) :
    kahanR (r + 1) (r + 1 + m) c s i.castSucc
        (KahanLeadCol (r := r + 1) (m := m) k.castSucc) =
      kahanR r (r + m) c s i
        (KahanLeadCol (r := r) (m := m) k) := by
  simp [kahanR, KahanLeadCol]

/-- Every explicit Kahan column solves the leading triangular system against
each border column.  No inverse or target residual is assumed. -/
theorem KahanW_solve (r m : ℕ) (c s : ℝ) :
    ∀ (i : Fin r) (j : Fin m),
      (∑ k : Fin r,
        kahanR r (r + m) c s i
          (KahanLeadCol (r := r) (m := m) k) *
            kahanW r m c k j) =
      kahanR r (r + m) c s i
        ⟨r + j.val, by omega⟩ := by
  induction r with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ r ih =>
      intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.sum_univ_castSucc]
        have hzero :
            (∑ k : Fin r,
              kahanR (r + 1) (r + 1 + m) c s (Fin.last r)
                (KahanLeadCol (r := r + 1) (m := m) k.castSucc) *
                kahanW (r + 1) m c k.castSucc j) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hk :
              (KahanLeadCol (r := r + 1) (m := m) k.castSucc).val <
                (Fin.last r).val := by
            simp [KahanLeadCol]
          rw [kahanR_below c s hk]
          simp
        rw [hzero, zero_add]
        have hgt : r < r + 1 + j.val := by omega
        have hdiag :
            kahanR (r + 1) (r + 1 + m) c s (Fin.last r)
                (KahanLeadCol (r := r + 1) (m := m) (Fin.last r)) =
              s ^ r := by
          simp [kahanR, KahanLeadCol]
        have hborder :
            kahanR (r + 1) (r + 1 + m) c s (Fin.last r)
                ⟨r + 1 + j.val, by omega⟩ = -c * s ^ r :=
          kahanR_above c s hgt
        rw [hdiag, KahanW_last, hborder]
        ring
      · rw [Fin.sum_univ_castSucc]
        have hfirst :
            (∑ k : Fin r,
              kahanR (r + 1) (r + 1 + m) c s i.castSucc
                (KahanLeadCol (r := r + 1) (m := m) k.castSucc) *
                kahanW (r + 1) m c k.castSucc j) =
              (1 + c) *
                (∑ k : Fin r,
                  kahanR r (r + m) c s i
                    (KahanLeadCol (r := r) (m := m) k) *
                    kahanW r m c k j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [kahanR_succ_castSucc_castSucc,
            KahanW_succ_castSucc]
          ring
        rw [hfirst, ih i j]
        have hborderOld :
            kahanR r (r + m) c s i ⟨r + j.val, by omega⟩ =
              -c * s ^ i.val := by
          have hgt : i.val < r + j.val := by omega
          exact kahanR_above c s hgt
        have hlastR :
            kahanR (r + 1) (r + 1 + m) c s i.castSucc
                (KahanLeadCol (r := r + 1) (m := m) (Fin.last r)) =
              -c * s ^ i.val := by
          have hgt : i.val < r := i.isLt
          apply kahanR_above c s
          simp [KahanLeadCol]
        have hborderNew :
            kahanR (r + 1) (r + 1 + m) c s i.castSucc
                ⟨r + 1 + j.val, by omega⟩ = -c * s ^ i.val := by
          have hgt : i.val < r + 1 + j.val := by omega
          exact kahanR_above c s hgt
        rw [hborderOld, hlastR, KahanW_last, hborderNew]
        ring

/-- Squared Frobenius norm of the explicit Kahan solve. -/
noncomputable def KahanWFrobSq (r m : ℕ) (c : ℝ) : ℝ :=
  ∑ j : Fin m, ∑ i : Fin r, kahanW r m c i j ^ 2

theorem KahanWFrobSq_continuous (r m : ℕ) :
    Continuous (KahanWFrobSq r m) := by
  unfold KahanWFrobSq kahanW
  fun_prop

theorem KahanWFrobSq_one (r m : ℕ) :
    KahanWFrobSq r m 1 =
      (m : ℝ) * (((4 : ℝ) ^ r - 1) / 3) := by
  have hinner : ∀ j : Fin m,
      (∑ i : Fin r, kahanW r m 1 i j ^ 2) =
        (((4 : ℝ) ^ r - 1) / 3) := by
    intro j
    unfold kahanW
    norm_num only [neg_mul, one_mul, one_add_one_eq_two]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => (-(2 : ℝ) ^ (r - 1 - i)) ^ 2) r]
    have hreflect := Finset.sum_range_reflect (fun q : ℕ => (4 : ℝ) ^ q) r
    have hrewrite :
        (∑ i ∈ Finset.range r,
          (-(2 : ℝ) ^ (r - 1 - i)) ^ 2) =
            ∑ i ∈ Finset.range r, (4 : ℝ) ^ (r - 1 - i) := by
      apply Finset.sum_congr rfl
      intro i _
      norm_num [pow_two, ← mul_pow]
    rw [hrewrite, hreflect]
    have hgeom := geom_sum_mul (4 : ℝ) r
    norm_num at hgeom
    calc
      (∑ i ∈ Finset.range r, (4 : ℝ) ^ i) =
          ((∑ i ∈ Finset.range r, (4 : ℝ) ^ i) * 3) / 3 := by ring
      _ = ((4 : ℝ) ^ r - 1) / 3 :=
        congrArg (fun x : ℝ => x / 3) hgeom
  unfold KahanWFrobSq
  simp_rw [hinner]
  simp

/-- The squared Frobenius norm reaches the constant in
the Kahan limit `c → 1`. -/
theorem kahan_frobenius_sq_tendsto (r m : ℕ) :
    Filter.Tendsto (KahanWFrobSq r m) (𝓝 1)
      (𝓝 ((m : ℝ) * (((4 : ℝ) ^ r - 1) / 3))) := by
  have h : ContinuousAt (KahanWFrobSq r m) 1 :=
    (KahanWFrobSq_continuous r m).continuousAt
  change Filter.Tendsto (KahanWFrobSq r m) (𝓝 1)
    (𝓝 (KahanWFrobSq r m 1)) at h
  simpa only [KahanWFrobSq_one] using h

/-- Source parametrization `c = cos θ`: as `θ → 0`, the same squared norm
tends to the printed sharp constant. -/
theorem kahan_theta_frobenius_sq_tendsto (r m : ℕ) :
    Filter.Tendsto
      (fun θ : ℝ => KahanWFrobSq r m (Real.cos θ))
      (𝓝 0) (𝓝 ((m : ℝ) * (((4 : ℝ) ^ r - 1) / 3))) := by
  have hcos : Filter.Tendsto Real.cos (𝓝 0) (𝓝 1) := by
    have h : ContinuousAt Real.cos 0 := Real.continuous_cos.continuousAt
    change Filter.Tendsto Real.cos (𝓝 0) (𝓝 (Real.cos 0)) at h
    simpa only [Real.cos_zero] using h
  exact (kahan_frobenius_sq_tendsto r m).comp hcos

/-- Norm (rather than squared-norm) form in. -/
theorem kahan_theta_frobenius_tendsto (r m : ℕ) :
    Filter.Tendsto
      (fun θ : ℝ => Real.sqrt
        (KahanWFrobSq r m (Real.cos θ)))
      (𝓝 0)
      (𝓝 (Real.sqrt ((m : ℝ) * (((4 : ℝ) ^ r - 1) / 3)))) := by
  have hsqrt : Filter.Tendsto Real.sqrt
      (𝓝 ((m : ℝ) * (((4 : ℝ) ^ r - 1) / 3)))
      (𝓝 (Real.sqrt ((m : ℝ) * (((4 : ℝ) ^ r - 1) / 3)))) :=
    Real.continuous_sqrt.continuousAt
  exact hsqrt.comp (kahan_theta_frobenius_sq_tendsto r m)

end NumStability
