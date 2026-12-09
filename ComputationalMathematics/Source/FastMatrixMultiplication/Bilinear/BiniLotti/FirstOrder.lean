/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.Basic
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.BiniLotti.ExactMajorant
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.BiniLotti.Execution
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.BiniLotti.RecursiveAlgebra
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.MillerWeights
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.Recurrences
import ComputationalMathematics.Source.FastMatrixMultiplication.ErrorAnalysis.GammaAsymptotics

namespace NumStability

open scoped Topology BigOperators
open Filter

/-!
# Bini--Lotti first-order bound

First-order coefficients, quadratic remainders, and the bound for.
-/

/-! ### First-order coefficient and the genuine quadratic remainder -/

/-- The exact majorant with unit roundoff exposed as a variable. -/
noncomputable def BiniMajorantFamily
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) : ℕ → ℝ → ℝ
  | 0, u => u
  | depth + 1, u =>
      BiniStepMajorant (MillerWeightTotal alg)
        (((h ^ depth : ℕ) : ℝ)) (BiniMajorantFamily alg depth u)
        (MillerGammaFamily (h * h) u)
        (MillerGammaFamily t u)

/-- The derivative at zero of the exact Bini--Lotti majorant. -/
noncomputable def BiniFirstOrderCoefficient
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) : ℕ → ℝ
  | 0 => 1
  | depth + 1 =>
      MillerWeightTotal alg *
        (BiniFirstOrderCoefficient alg depth +
          (((h ^ depth : ℕ) : ℝ)) *
            (2 * (((h * h : ℕ) : ℝ)) + (t : ℝ)))

noncomputable def BiniMajorantRemainder
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) (depth : ℕ) (u : ℝ) : ℝ :=
  BiniMajorantFamily alg depth u -
    BiniFirstOrderCoefficient alg depth * u

theorem biniExactMajorant_eq_family
    (fp : FPModel) {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t)
    (hLinear : gammaValid fp (h * h)) (hOutput : gammaValid fp t) :
    ∀ depth, BiniExactMajorant fp alg depth =
      BiniMajorantFamily alg depth fp.u
  | 0 => rfl
  | depth + 1 => by
      rw [BiniExactMajorant, BiniMajorantFamily,
        biniExactMajorant_eq_family fp alg hLinear hOutput depth,
        gamma_split fp (h * h) hLinear,
        gamma_split fp t hOutput]
      rfl

/-- A polynomial one-step lemma: after the displayed linear term is removed,
the Bini--Lotti step is quadratic whenever each incoming remainder is. -/
theorem biniStepRemainder_isBigO_u_sq
    (K N s τ c : ℝ) (e g gt : ℝ → ℝ)
    (he : e =O[𝓝 0] (fun u : ℝ ↦ u))
    (hg : g =O[𝓝 0] (fun u : ℝ ↦ u))
    (hgt : gt =O[𝓝 0] (fun u : ℝ ↦ u))
    (heR : (fun u : ℝ ↦ e u - c * u) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2))
    (hgR : (fun u : ℝ ↦ g u - s * u) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2))
    (hgtR : (fun u : ℝ ↦ gt u - τ * u) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2)) :
    (fun u : ℝ ↦ BiniStepMajorant K N (e u) (g u) (gt u) -
      K * (c + N * (2 * s + τ)) * u) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
  have hu : (fun u : ℝ ↦ u) =O[𝓝 0] (fun u : ℝ ↦ u) :=
    Asymptotics.isBigO_refl _ _
  have huOne : (fun u : ℝ ↦ u) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    continuousAt_id.isBigO_one ℝ
  have huSqOu : (fun u : ℝ ↦ u ^ 2) =O[𝓝 0] (fun u : ℝ ↦ u) := by
    simpa only [pow_two, mul_one] using hu.mul huOne
  have hgSq : (fun u : ℝ ↦ g u ^ 2) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    simpa only [pow_two] using hg.mul hg
  have heg : (fun u : ℝ ↦ e u * g u) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    simpa only [pow_two] using he.mul hg
  have hegSq : (fun u : ℝ ↦ e u * g u ^ 2)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    have heOne := he.trans huOne
    simpa only [one_mul] using heOne.mul hgSq
  have hPE :=
    (((hgR.const_mul_left (2 * N)).add heR).add
      (hgSq.const_mul_left N)).add
      ((heg.const_mul_left 2).add hegSq)
  have hPE : (fun u : ℝ ↦
      (2 * N) * (g u - s * u) + (e u - c * u) + N * g u ^ 2 +
        2 * (e u * g u) + e u * g u ^ 2)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    simpa only [add_assoc] using hPE
  have hBracket : (fun u : ℝ ↦
      e u + 2 * N * g u + 2 * e u * g u + N * g u ^ 2 +
        e u * g u ^ 2) =O[𝓝 0] (fun u : ℝ ↦ u) := by
    have hlin := he.add (hg.const_mul_left (2 * N))
    have hquad := ((heg.const_mul_left 2).add
      (hgSq.const_mul_left N)).add hegSq
    have hsum := hlin.add (hquad.trans huSqOu)
    apply hsum.congr'
    · exact Filter.Eventually.of_forall fun u ↦ by ring
    · exact Filter.EventuallyEq.rfl
  have hOutputNonlinear : (fun u : ℝ ↦ gt u *
      (e u + 2 * N * g u + 2 * e u * g u + N * g u ^ 2 +
        e u * g u ^ 2)) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    simpa only [pow_two] using hgt.mul hBracket
  have hOutput := (hgtR.const_mul_left N).add hOutputNonlinear
  have hTotal := (hPE.add hOutput).const_mul_left K
  apply hTotal.congr'
  · exact Filter.Eventually.of_forall fun u ↦ by
      unfold BiniStepMajorant BiniProductErrorCore
        BiniProductNormCore
      ring
  · exact Filter.EventuallyEq.rfl

theorem biniMajorantRemainder_isBigO_u_sq
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) :
    ∀ depth, (fun u : ℝ ↦ BiniMajorantRemainder alg depth u)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2)
  | 0 => by
      simp only [BiniMajorantRemainder, BiniMajorantFamily,
        BiniFirstOrderCoefficient, one_mul, sub_self]
      exact Asymptotics.isBigO_zero _ _
  | depth + 1 => by
      let K := MillerWeightTotal alg
      let N : ℝ := (((h ^ depth : ℕ) : ℝ))
      let s : ℝ := (((h * h : ℕ) : ℝ))
      let τ : ℝ := (t : ℝ)
      let c := BiniFirstOrderCoefficient alg depth
      let e : ℝ → ℝ := BiniMajorantFamily alg depth
      let g : ℝ → ℝ := MillerGammaFamily (h * h)
      let gt : ℝ → ℝ := MillerGammaFamily t
      have hu : (fun u : ℝ ↦ u) =O[𝓝 0] (fun u : ℝ ↦ u) :=
        Asymptotics.isBigO_refl _ _
      have huOne : (fun u : ℝ ↦ u) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        continuousAt_id.isBigO_one ℝ
      have huSqOu : (fun u : ℝ ↦ u ^ 2) =O[𝓝 0] (fun u : ℝ ↦ u) := by
        simpa only [pow_two, mul_one] using hu.mul huOne
      have heR : (fun u : ℝ ↦ e u - c * u)
          =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
        simpa [e, c, BiniMajorantRemainder] using
          biniMajorantRemainder_isBigO_u_sq alg depth
      have he : e =O[𝓝 0] (fun u : ℝ ↦ u) := by
        have hlin := hu.const_mul_left c
        have hsum := hlin.add (heR.trans huSqOu)
        apply hsum.congr'
        · exact Filter.Eventually.of_forall fun u ↦ by
            dsimp [e, c, BiniMajorantRemainder]
            ring
        · exact Filter.EventuallyEq.rfl
      have hgR : (fun u : ℝ ↦ g u - s * u)
          =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
        simpa [g, s, MillerGammaFamily] using
          gammaRemainder_isBigO_u_sq (h * h)
      have hgtR : (fun u : ℝ ↦ gt u - τ * u)
          =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
        simpa [gt, τ, MillerGammaFamily] using
          gammaRemainder_isBigO_u_sq t
      have hg : g =O[𝓝 0] (fun u : ℝ ↦ u) := by
        have hlin := hu.const_mul_left s
        have hsum := hlin.add (hgR.trans huSqOu)
        apply hsum.congr'
        · exact Filter.Eventually.of_forall fun u ↦ by ring
        · exact Filter.EventuallyEq.rfl
      have hgt : gt =O[𝓝 0] (fun u : ℝ ↦ u) := by
        have hlin := hu.const_mul_left τ
        have hsum := hlin.add (hgtR.trans huSqOu)
        apply hsum.congr'
        · exact Filter.Eventually.of_forall fun u ↦ by ring
        · exact Filter.EventuallyEq.rfl
      have hStep := biniStepRemainder_isBigO_u_sq
        K N s τ c e g gt he hg hgt heR hgR hgtR
      simpa [BiniMajorantRemainder, BiniMajorantFamily,
        BiniFirstOrderCoefficient, K, N, s, τ, c, e, g, gt]
        using hStep

/--  for the literal recursive evaluator, split into its explicit
first-order recurrence coefficient and a genuine `O(u²)` remainder. -/
theorem biniLotti_firstOrder
    (fp : FPModel) {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t)
    (halg : alg.IsNoncommutativeCorrect)
    (hLinear : gammaValid fp (h * h)) (hOutput : gammaValid fp t)
    (depth : ℕ) (A B : BiniMatrix h depth) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : BiniNormLe h depth A a)
    (hB : BiniNormLe h depth B b) :
    BiniErrorLe h depth (biniMul h depth A B)
      (BiniFlEvaluate fp alg depth A B)
      ((BiniFirstOrderCoefficient alg depth * fp.u +
        BiniMajorantRemainder alg depth fp.u) * a * b) := by
  have hExact := biniLotti_exactMajorant
    fp alg halg hLinear hOutput depth A B a b ha hb hA hB
  rw [biniExactMajorant_eq_family fp alg hLinear hOutput depth] at hExact
  have hsplit : BiniMajorantFamily alg depth fp.u =
      BiniFirstOrderCoefficient alg depth * fp.u +
        BiniMajorantRemainder alg depth fp.u := by
    unfold BiniMajorantRemainder
    ring
  rwa [hsplit] at hExact

/-- An explicit algorithm-dependent `α` for the relation. -/
noncomputable def BiniLottiAlpha
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) : ℝ :=
  1 + MillerWeightTotal alg *
    (2 * (((h * h : ℕ) : ℝ)) + (t : ℝ))

/-- An explicit algorithm-dependent `β` for the relation. -/
noncomputable def BiniLottiBeta
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) : ℝ :=
  1 + MillerWeightTotal alg + (h : ℝ)

theorem biniWeightTotal_nonneg
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) :
    0 ≤ MillerWeightTotal alg := by
  unfold MillerWeightTotal
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    miller_weight_nonneg alg i j

theorem biniFirstOrderCoefficient_nonneg
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) :
    ∀ depth, 0 ≤ BiniFirstOrderCoefficient alg depth
  | 0 => by simp [BiniFirstOrderCoefficient]
  | depth + 1 => by
      rw [BiniFirstOrderCoefficient]
      have hK := biniWeightTotal_nonneg alg
      have hc := biniFirstOrderCoefficient_nonneg alg depth
      positivity

theorem biniLottiAlpha_nonneg
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) :
    0 ≤ BiniLottiAlpha alg := by
  unfold BiniLottiAlpha
  have hK := biniWeightTotal_nonneg alg
  positivity

theorem biniLottiBeta_nonneg
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) :
    0 ≤ BiniLottiBeta alg := by
  unfold BiniLottiBeta
  have hK := biniWeightTotal_nonneg alg
  positivity

/-- The recurrence coefficient is bounded by the source shape
`α β^depth depth = α n^(log_h β) log_h n` at every positive depth. -/
theorem biniFirstOrderCoefficient_le_source
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) :
    ∀ depth,
      BiniFirstOrderCoefficient alg (depth + 1) ≤
        BiniLottiCoefficient (BiniLottiAlpha alg)
          (BiniLottiBeta alg) h (depth + 1)
  | 0 => by
      let K := MillerWeightTotal alg
      let S : ℝ := 2 * (((h * h : ℕ) : ℝ)) + (t : ℝ)
      let q := K * S
      let α := BiniLottiAlpha alg
      let β := BiniLottiBeta alg
      have hK : 0 ≤ K := by simpa [K] using biniWeightTotal_nonneg alg
      have hS : 0 ≤ S := by dsimp [S]; positivity
      have hq : 0 ≤ q := mul_nonneg hK hS
      have hcast : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
      have hid : α * β = (K + q) +
          (1 + (h : ℝ) + q * K + q * (h : ℝ)) := by
        dsimp [α, β, q, K, S, BiniLottiAlpha,
          BiniLottiBeta]
        ring
      have hbase : K * (1 + S) ≤ α * β := by
        calc
          _ = K + q := by dsimp [q]; ring
          _ ≤ _ := by
            rw [hid]
            have hp : 0 ≤ 1 + (h : ℝ) + q * K + q * (h : ℝ) := by positivity
            linarith
      simpa [BiniFirstOrderCoefficient, BiniLottiCoefficient,
        K, S, α, β, Nat.cast_pow, Nat.cast_mul] using hbase
  | depth + 1 => by
      let K := MillerWeightTotal alg
      let S : ℝ := 2 * (((h * h : ℕ) : ℝ)) + (t : ℝ)
      let q := K * S
      let α := BiniLottiAlpha alg
      let β := BiniLottiBeta alg
      have hK : 0 ≤ K := by simpa [K] using biniWeightTotal_nonneg alg
      have hS : 0 ≤ S := by dsimp [S]; positivity
      have hq : 0 ≤ q := mul_nonneg hK hS
      have hα : 0 ≤ α := by simpa [α] using biniLottiAlpha_nonneg alg
      have hβ : 0 ≤ β := by simpa [β] using biniLottiBeta_nonneg alg
      have hKβ : K ≤ β := by
        dsimp [K, β, BiniLottiBeta]
        have hK0 := biniWeightTotal_nonneg alg
        have hh0 : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
        linarith
      have hhβ : (h : ℝ) ≤ β := by
        dsimp [β, BiniLottiBeta]
        have hK0 := biniWeightTotal_nonneg alg
        linarith
      have hqαβ : q ≤ α * β := by
        have hβone : 1 ≤ β := by
          dsimp [β, BiniLottiBeta]
          have hK0 := biniWeightTotal_nonneg alg
          have hh0 : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
          linarith
        have hqα : q ≤ α := by
          dsimp [q, α, K, S, BiniLottiAlpha]
          linarith
        exact hqα.trans (by
          have := mul_le_mul_of_nonneg_left hβone hα
          simpa using this)
      have ih := biniFirstOrderCoefficient_le_source alg depth
      have ih' : BiniFirstOrderCoefficient alg (depth + 1) ≤
          α * β ^ (depth + 1) * ((depth + 1 : ℕ) : ℝ) := by
        simpa [BiniLottiCoefficient, α, β] using ih
      have hPow : ((h : ℝ) ^ (depth + 1)) ≤ β ^ (depth + 1) := by
        gcongr
      have hKterm : K * BiniFirstOrderCoefficient alg (depth + 1) ≤
          α * β ^ (depth + 2) * ((depth + 1 : ℕ) : ℝ) := by
        calc
          _ ≤ K * (α * β ^ (depth + 1) * ((depth + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left ih' hK
          _ ≤ β * (α * β ^ (depth + 1) * ((depth + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hKβ (by positivity)
          _ = _ := by rw [pow_succ]; ring
      have hqterm : q * (h : ℝ) ^ (depth + 1) ≤
          α * β ^ (depth + 2) := by
        calc
          _ ≤ q * β ^ (depth + 1) := mul_le_mul_of_nonneg_left hPow hq
          _ ≤ (α * β) * β ^ (depth + 1) :=
            mul_le_mul_of_nonneg_right hqαβ (by positivity)
          _ = _ := by rw [pow_succ]; ring
      have hfinal : K * (BiniFirstOrderCoefficient alg (depth + 1) +
          ((h : ℝ) ^ (depth + 1)) * S) ≤
          α * β ^ (depth + 2) * ((depth + 2 : ℕ) : ℝ) := by
        calc
          _ = K * BiniFirstOrderCoefficient alg (depth + 1) +
              q * (h : ℝ) ^ (depth + 1) := by dsimp [q]; ring
          _ ≤ α * β ^ (depth + 2) * ((depth + 1 : ℕ) : ℝ) +
              α * β ^ (depth + 2) := add_le_add hKterm hqterm
          _ = _ := by push_cast; ring
      simpa [BiniFirstOrderCoefficient, BiniLottiCoefficient,
        K, S, α, β, Nat.cast_pow, Nat.cast_mul, Nat.add_assoc] using hfinal

/--  with explicit algorithm-dependent `α` and `β`, for the
literal recursive bilinear evaluator. -/
theorem biniLotti
    (fp : FPModel) {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t)
    (halg : alg.IsNoncommutativeCorrect)
    (hLinear : gammaValid fp (h * h)) (hOutput : gammaValid fp t)
    (depth : ℕ) (A B : BiniMatrix h (depth + 1)) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : BiniNormLe h (depth + 1) A a)
    (hB : BiniNormLe h (depth + 1) B b) :
    BiniErrorLe h (depth + 1)
      (biniMul h (depth + 1) A B)
      (BiniFlEvaluate fp alg (depth + 1) A B)
      ((BiniLottiCoefficient (BiniLottiAlpha alg)
          (BiniLottiBeta alg) h (depth + 1) * fp.u +
        BiniMajorantRemainder alg (depth + 1) fp.u) * a * b) := by
  have hFirst := biniLotti_firstOrder fp alg halg
    hLinear hOutput (depth + 1) A B a b ha hb hA hB
  apply biniError_mono h (depth + 1) _ _ hFirst
  have hCoeff := biniFirstOrderCoefficient_le_source alg depth
  have hScale := mul_le_mul_of_nonneg_right hCoeff fp.u_nonneg
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  calc
    _ = (BiniFirstOrderCoefficient alg (depth + 1) * fp.u +
        BiniMajorantRemainder alg (depth + 1) fp.u) * (a * b) := by ring
    _ ≤ (BiniLottiCoefficient (BiniLottiAlpha alg)
          (BiniLottiBeta alg) h (depth + 1) * fp.u +
        BiniMajorantRemainder alg (depth + 1) fp.u) * (a * b) :=
      mul_le_mul_of_nonneg_right (add_le_add hScale le_rfl) hab
    _ = _ := by ring

theorem biniLotti_scaledRemainder_isBigO_u_sq
    {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) (depth : ℕ) (a b : ℝ) :
    (fun u : ℝ ↦ BiniMajorantRemainder alg depth u * a * b)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
  have hR := (biniMajorantRemainder_isBigO_u_sq alg depth).const_mul_left
    (a * b)
  apply hR.congr'
  · exact Filter.Eventually.of_forall fun u ↦ by ring
  · exact Filter.EventuallyEq.rfl

end NumStability
