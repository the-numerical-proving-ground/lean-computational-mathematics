/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FourierMethods.CirculantSolves.MixedStability

namespace NumStability

open scoped Matrix.Norms.L2Operator

/-!
# The forward-error consequence after the

The paragraph says that standard perturbation theory
bounds the forward error by a multiple of `kappa_2(C) * u`.  This file supplies
the missing bridge.  It first proves a finite common-radius perturbation lemma,
then converts the theorem's generator perturbation into an operator-norm
matrix perturbation, and finally instantiates the literal four-stage solver.

The multiplier below is deliberately explicit.  It depends on the fixed FFT
length and on the coefficient controlling the twiddle error, but not on the
unit roundoff.
-/

private theorem finEuclideanNorm_add_le {n : Nat}
    (x y : Fin n -> Complex) :
    FinEuclideanNorm (x + y) <=
      FinEuclideanNorm x + FinEuclideanNorm y := by
  simpa [FinEuclideanNorm] using
    norm_add_le
      (WithLp.toLp (2 : ENNReal) x : EuclideanSpace Complex (Fin n))
      (WithLp.toLp (2 : ENNReal) y : EuclideanSpace Complex (Fin n))

private theorem finEuclideanNorm_sub_le {n : Nat}
    (x y : Fin n -> Complex) :
    FinEuclideanNorm (x - y) <=
      FinEuclideanNorm x + FinEuclideanNorm y := by
  simpa [FinEuclideanNorm] using
    norm_sub_le
      (WithLp.toLp (2 : ENNReal) x : EuclideanSpace Complex (Fin n))
      (WithLp.toLp (2 : ENNReal) y : EuclideanSpace Complex (Fin n))

/-- The `2`-norm condition number represented by an explicitly supplied
inverse.  The inverse equations are hypotheses of the theorems that use it. -/
noncomputable def Condition2 {n : Nat}
    (C Cinv : Matrix (Fin n) (Fin n) Complex) : Real :=
  ‖C‖ * ‖Cinv‖

/-- A two-sided inverse has condition number at least one on a nonempty
finite-dimensional space. -/
theorem one_le_condition2_of_rightInverse {n : Nat} [NeZero n]
    (C Cinv : Matrix (Fin n) (Fin n) Complex)
    (hRight : C * Cinv = 1) :
    1 <= Condition2 C Cinv := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  calc
    1 = ‖(1 : Matrix (Fin n) (Fin n) Complex)‖ := by
      rw [show (1 : Matrix (Fin n) (Fin n) Complex) =
          Matrix.diagonal 1 by ext i j; simp [Matrix.one_apply],
        Matrix.l2_opNorm_diagonal]
      simp
    _ = ‖C * Cinv‖ := by rw [hRight]
    _ <= ‖C‖ * ‖Cinv‖ := Matrix.l2_opNorm_mul C Cinv
    _ = Condition2 C Cinv := rfl

/-- Standard finite perturbation theory in the precise form needed after


All three relative perturbations have common radius `r`.  If both `r` and
`kappa_2(C) r` are at most one half, the computed vector has relative forward
error at most `10 kappa_2(C) r`.  The proof includes the theorem's additional
solution perturbation `deltaX`, which is measured relative to `xHat`. -/
theorem mixed_forward_error_le_ten_condition_radius
    {n : Nat} [NeZero n]
    (C Cinv DeltaC : Matrix (Fin n) (Fin n) Complex)
    (b xHat deltaB deltaX : Fin n -> Complex) (r : Real)
    (hLeft : Cinv * C = 1) (hRight : C * Cinv = 1)
    (hEquation : (C + DeltaC).mulVec (xHat + deltaX) = b + deltaB)
    (hDeltaC : ‖DeltaC‖ <= r * ‖C‖)
    (hDeltaB : FinEuclideanNorm deltaB <=
      r * FinEuclideanNorm b)
    (hDeltaX : FinEuclideanNorm deltaX <=
      r * FinEuclideanNorm xHat)
    (hr : 0 <= r) (hrHalf : r <= 1 / 2)
    (hConditionHalf : Condition2 C Cinv * r <= 1 / 2) :
    let x := Cinv.mulVec b
    FinEuclideanNorm (xHat - x) <=
      10 * Condition2 C Cinv * r *
        FinEuclideanNorm x := by
  dsimp only
  let x : Fin n -> Complex := Cinv.mulVec b
  let y : Fin n -> Complex := xHat + deltaX
  let kappa : Real := Condition2 C Cinv
  let nx : Real := FinEuclideanNorm x
  let ny : Real := FinEuclideanNorm y
  let d : Real := FinEuclideanNorm (y - x)
  let e : Real := FinEuclideanNorm (xHat - x)
  have hxEquation : C.mulVec x = b := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, hRight, Matrix.one_mulVec]
  have hResidual : C.mulVec (y - x) = deltaB - DeltaC.mulVec y := by
    rw [Matrix.mulVec_sub, hxEquation]
    have h := hEquation
    rw [Matrix.add_mulVec] at h
    change C.mulVec y + DeltaC.mulVec y = b + deltaB at h
    exact sub_eq_iff_eq_add.mpr (by
      calc
        C.mulVec y = b + deltaB - DeltaC.mulVec y :=
          eq_sub_of_add_eq h
        _ = b + (deltaB - DeltaC.mulVec y) := by abel
        _ = (deltaB - DeltaC.mulVec y) + b := add_comm _ _)
  have hInverseResidual : y - x =
      Cinv.mulVec (deltaB - DeltaC.mulVec y) := by
    calc
      y - x = (1 : Matrix (Fin n) (Fin n) Complex).mulVec (y - x) := by simp
      _ = (Cinv * C).mulVec (y - x) := by rw [hLeft]
      _ = Cinv.mulVec (C.mulVec (y - x)) := by
        rw [Matrix.mulVec_mulVec]
      _ = Cinv.mulVec (deltaB - DeltaC.mulVec y) := by rw [hResidual]
  have hbNorm : FinEuclideanNorm b <= ‖C‖ * nx := by
    simpa [nx, x, hxEquation] using l2OpNorm_mulVec_norm_le C x
  have hDeltaBNorm : FinEuclideanNorm deltaB <=
      r * ‖C‖ * nx := by
    calc
      FinEuclideanNorm deltaB <=
          r * FinEuclideanNorm b := hDeltaB
      _ <= r * (‖C‖ * nx) := mul_le_mul_of_nonneg_left hbNorm hr
      _ = r * ‖C‖ * nx := by ring
  have hDeltaCYNorm : FinEuclideanNorm (DeltaC.mulVec y) <=
      r * ‖C‖ * ny := by
    calc
      FinEuclideanNorm (DeltaC.mulVec y) <=
          ‖DeltaC‖ * FinEuclideanNorm y :=
        l2OpNorm_mulVec_norm_le DeltaC y
      _ <= (r * ‖C‖) * FinEuclideanNorm y :=
        mul_le_mul_of_nonneg_right hDeltaC (norm_nonneg _)
      _ = r * ‖C‖ * ny := by rfl
  have hDiffNorm : FinEuclideanNorm
      (deltaB - DeltaC.mulVec y) <=
        r * ‖C‖ * nx + r * ‖C‖ * ny := by
    exact (finEuclideanNorm_sub_le deltaB (DeltaC.mulVec y)).trans
      (add_le_add hDeltaBNorm hDeltaCYNorm)
  have hdMain : d <= kappa * r * (nx + ny) := by
    calc
      d = FinEuclideanNorm
          (Cinv.mulVec (deltaB - DeltaC.mulVec y)) := by
        dsimp [d]
        rw [hInverseResidual]
      _ <= ‖Cinv‖ * FinEuclideanNorm
          (deltaB - DeltaC.mulVec y) :=
        l2OpNorm_mulVec_norm_le Cinv _
      _ <= ‖Cinv‖ * (r * ‖C‖ * nx + r * ‖C‖ * ny) :=
        mul_le_mul_of_nonneg_left hDiffNorm (norm_nonneg _)
      _ = kappa * r * (nx + ny) := by
        dsimp [kappa, Condition2]
        ring
  have hySplit : y = x + (y - x) := by abel
  have hny : ny <= nx + d := by
    dsimp [ny]
    rw [hySplit]
    simpa [nx, d] using finEuclideanNorm_add_le x (y - x)
  have hkappa0 : 0 <= kappa := by
    dsimp [kappa, Condition2]
    positivity
  have hq0 : 0 <= kappa * r := mul_nonneg hkappa0 hr
  have hdPre : d <= kappa * r * (2 * nx + d) := by
    calc
      d <= kappa * r * (nx + ny) := hdMain
      _ <= kappa * r * (nx + (nx + d)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hny nx) hq0
      _ = kappa * r * (2 * nx + d) := by ring
  have hd0 : 0 <= d := by
    dsimp [d, FinEuclideanNorm]
    exact norm_nonneg _
  have hqD : kappa * r * d <= (1 / 2 : Real) * d :=
    mul_le_mul_of_nonneg_right hConditionHalf hd0
  have hdFour : d <= 4 * kappa * r * nx := by
    nlinarith
  have hxHatSplit : xHat - x = (y - x) - deltaX := by
    dsimp [y]
    abel
  have heBasic : e <= d + r * FinEuclideanNorm xHat := by
    calc
      e = FinEuclideanNorm ((y - x) - deltaX) := by
        dsimp [e]
        rw [hxHatSplit]
      _ <= FinEuclideanNorm (y - x) +
          FinEuclideanNorm deltaX :=
        finEuclideanNorm_sub_le (y - x) deltaX
      _ <= d + r * FinEuclideanNorm xHat :=
        add_le_add_right hDeltaX d
  have hxHatNorm : FinEuclideanNorm xHat <= nx + e := by
    have hxHat : xHat = x + (xHat - x) := by abel
    rw [hxHat]
    simpa [nx, e] using finEuclideanNorm_add_le x (xHat - x)
  have hePre : e <= d + r * (nx + e) := by
    exact heBasic.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hxHatNorm hr) d)
  have he0 : 0 <= e := by
    dsimp [e, FinEuclideanNorm]
    exact norm_nonneg _
  have hrE : r * e <= (1 / 2 : Real) * e :=
    mul_le_mul_of_nonneg_right hrHalf he0
  have heTwo : e <= 2 * d + 2 * r * nx := by
    nlinarith
  have hkappaOne : 1 <= kappa := by
    dsimp [kappa]
    exact one_le_condition2_of_rightInverse C Cinv hRight
  have hrNx : r * nx <= kappa * r * nx := by
    have hnx0 : 0 <= nx := by
      dsimp [nx, FinEuclideanNorm]
      exact norm_nonneg _
    have hrle : r <= kappa * r := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hkappaOne) hr]
    exact mul_le_mul_of_nonneg_right hrle hnx0
  change e <= 10 * kappa * r * nx
  nlinarith

/-- The spectral norm of a length-`2^t` circulant is bounded by `sqrt(2^t)`
times the Euclidean norm of its generator. -/
theorem circulant_l2OpNorm_le_sqrt_card_mul
    (t : Nat) (c : Fin (2 ^ t) -> Complex) :
    ‖fourierCirculant c‖ <=
      Real.sqrt (((2 ^ t : Nat) : Real)) * FinEuclideanNorm c := by
  let s : Real := Real.sqrt (((2 ^ t : Nat) : Real))
  let v : Fin (2 ^ t) -> Complex := dFTApply c
  have hs : 0 < s := by dsimp [s]; positivity
  have hpi : ‖v‖ <= FinEuclideanNorm v := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    dsimp [v, FinEuclideanNorm]
    exact PiLp.norm_apply_le
      (WithLp.toLp (2 : ENNReal) (dFTApply c)) i
  have hfac := dftInverse_diagonal_dft_eq_circulant t v
  have hinv : DFTInverseApply v = c := by
    dsimp [v]
    exact inverse_after_forward c
  rw [hinv] at hfac
  rw [← hfac]
  calc
    ‖DFTInverse (2 ^ t) * Matrix.diagonal v * fourierDFT (2 ^ t)‖ <=
        ‖DFTInverse (2 ^ t) * Matrix.diagonal v‖ *
          ‖fourierDFT (2 ^ t)‖ :=
      Matrix.l2_opNorm_mul _ _
    _ <= (‖DFTInverse (2 ^ t)‖ * ‖Matrix.diagonal v‖) *
          ‖fourierDFT (2 ^ t)‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
        (norm_nonneg _)
    _ = (s⁻¹ * ‖v‖) * s := by
      rw [dftInverse_l2_opNorm, Matrix.l2_opNorm_diagonal,
        dft_l2_opNorm]
    _ = ‖v‖ := by field_simp [hs.ne']
    _ <= FinEuclideanNorm v := hpi
    _ = s * FinEuclideanNorm c := by
      exact dftApply_finEuclideanNorm_eq t c

/-- The generator, being the first column, has Euclidean norm at most the
circulant's spectral norm. -/
theorem generator_norm_le_circulant_l2OpNorm
    (t : Nat) (c : Fin (2 ^ t) -> Complex) :
    FinEuclideanNorm c <= ‖fourierCirculant c‖ := by
  let e : Fin (2 ^ t) -> Complex := Pi.single 0 1
  have he : FinEuclideanNorm e = 1 := by
    simp [e, FinEuclideanNorm]
  have haction : (fourierCirculant c).mulVec e = c := by
    change (fourierCirculant c).mulVec (Pi.single 0 1) = c
    rw [Matrix.mulVec_single_one]
    funext i
    exact Matrix.circulant_col_zero_eq c i
  have h := l2OpNorm_mulVec_norm_le (fourierCirculant c) e
  simpa [haction, he] using h

/-- A relative Euclidean perturbation of a circulant generator produces a
relative spectral-norm matrix perturbation with the explicit factor
`sqrt(2^t)`. -/
theorem circulant_generator_perturbation_l2OpNorm_le
    (t : Nat) (c deltaC : Fin (2 ^ t) -> Complex) (r : Real)
    (hr : 0 <= r)
    (hdelta : FinEuclideanNorm deltaC <=
      r * FinEuclideanNorm c) :
    ‖fourierCirculant deltaC‖ <=
      (Real.sqrt (((2 ^ t : Nat) : Real)) * r) *
        ‖fourierCirculant c‖ := by
  let s : Real := Real.sqrt (((2 ^ t : Nat) : Real))
  have hs0 : 0 <= s := by dsimp [s]; positivity
  calc
    ‖fourierCirculant deltaC‖ <=
        s * FinEuclideanNorm deltaC :=
      circulant_l2OpNorm_le_sqrt_card_mul t deltaC
    _ <= s * (r * FinEuclideanNorm c) :=
      mul_le_mul_of_nonneg_left hdelta hs0
    _ <= s * (r * ‖fourierCirculant c‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (generator_norm_le_circulant_l2OpNorm t c) hr) hs0
    _ = (s * r) * ‖fourierCirculant c‖ := by ring

/-- The explicit coefficient multiplying `u` in the first-order radius used
by the forward-error theorem. -/
noncomputable def ForwardRadiusLinearCoefficient
    (t : Nat) (cMu : Real) : Real :=
  (t : Real) * EtaLinearCoefficient cMu + 6 +
    FourierLiteralQuadraticCoefficient t cMu

theorem eta_le_linearCoefficient_mul_u
    (fp : FPModel)
    (mu cMu : Real) (hmu : 0 <= mu) (hcMu : 0 <= cMu)
    (hmuLinear : mu <= cMu * fp.u)
    (hfourHalf : (4 : Real) * fp.u <= 1 / 2) :
    fourierEta mu (gamma fp 4) <=
      EtaLinearCoefficient cMu * fp.u := by
  have hgamma8 : gamma fp 4 <= 8 * fp.u := by
    (convert gamma_le_two_mul_n_u_of_nu_le_half fp 4 hfourHalf using 1; ring)
  have huOne : fp.u <= 1 := by linarith [fp.u_nonneg]
  have hmuC : mu <= cMu := by
    exact hmuLinear.trans (by
      nlinarith [mul_nonneg hcMu (sub_nonneg.mpr huOne)])
  have hfactor0 : 0 <= Real.sqrt 2 + mu :=
    add_nonneg (Real.sqrt_nonneg _) hmu
  calc
    fourierEta mu (gamma fp 4) =
        mu + gamma fp 4 * (Real.sqrt 2 + mu) := rfl
    _ <= cMu * fp.u + (8 * fp.u) * (Real.sqrt 2 + cMu) := by
      exact add_le_add hmuLinear
        (mul_le_mul hgamma8 (by linarith) hfactor0
          (mul_nonneg (by norm_num) fp.u_nonneg))
    _ = EtaLinearCoefficient cMu * fp.u := by
      dsimp [EtaLinearCoefficient]
      ring

theorem quadraticCoefficient_nonneg
    (t : Nat) (cMu : Real) (hcMu : 0 <= cMu) :
    0 <= FourierLiteralQuadraticCoefficient t cMu := by
  dsimp [FourierLiteralQuadraticCoefficient,
    EtaLinearCoefficient]
  positivity

/-- The explicit quadratic-radius form of is bounded by one
fixed coefficient times `u`. -/
theorem quadraticRadius_le_forwardLinearCoefficient_mul_u
    (fp : FPModel)
    (t : Nat) (mu cMu : Real) (hmu : 0 <= mu) (hcMu : 0 <= cMu)
    (hmuLinear : mu <= cMu * fp.u)
    (hfourHalf : (4 : Real) * fp.u <= 1 / 2) :
    (t : Real) * fourierEta mu (gamma fp 4) + 6 * fp.u +
        FourierLiteralQuadraticCoefficient t cMu * fp.u ^ 2 <=
      ForwardRadiusLinearCoefficient t cMu * fp.u := by
  have heta := eta_le_linearCoefficient_mul_u
    fp mu cMu hmu hcMu hmuLinear hfourHalf
  have huOne : fp.u <= 1 := by linarith [fp.u_nonneg]
  have hK0 := quadraticCoefficient_nonneg t cMu hcMu
  have hEtaTerm : (t : Real) * fourierEta mu (gamma fp 4) <=
      (t : Real) * EtaLinearCoefficient cMu * fp.u := by
    calc
      (t : Real) * fourierEta mu (gamma fp 4) <=
          (t : Real) * (EtaLinearCoefficient cMu * fp.u) :=
        mul_le_mul_of_nonneg_left heta (Nat.cast_nonneg _)
      _ = _ := by ring
  have hQuadratic :
      FourierLiteralQuadraticCoefficient t cMu * fp.u ^ 2 <=
        FourierLiteralQuadraticCoefficient t cMu * fp.u := by
    have huu : fp.u ^ 2 <= fp.u := by nlinarith [fp.u_nonneg]
    exact mul_le_mul_of_nonneg_left huu hK0
  dsimp [ForwardRadiusLinearCoefficient]
  linarith

/-- **Forward-error paragraph, for the literal solver.**

The exact solution is `Cinv * b`, `kappa` is the spectral condition number
`‖C(c)‖₂ ‖Cinv‖₂`, and the displayed multiplier is independent of `fp.u`.
The smallness hypotheses are the standard finite interpretation of the
source's first-order statement. -/
theorem literal_forward_error_multiple_kappa_u
    (fp : FPModel) (hgamma4 : gammaValid fp 4)
    (weight : forall s, RadixTwoBitIndex s -> Complex)
    (mu cMu : Real) (hmu : 0 <= mu) (hcMu : 0 <= cMu)
    (hmuLinear : mu <= cMu * fp.u)
    (hw : forall s (p : RadixTwoBitIndex s),
      WeightApproximation
        (FourierRoot (2 ^ s) ^ BitIndexBEValue s p)
        (weight s p) mu)
    (t : Nat) (c b : Fin (2 ^ t) -> Complex)
    (hfourHalf : (4 : Real) * fp.u <= 1 / 2)
    (haHalf : (t : Real) * fourierEta mu (gamma fp 4) <= 1 / 2)
    (hsigmaHalf : Real.sqrt 2 * gamma fp 4 <= 1 / 2)
    (hrhoHalf : RelativeFFTBound t
      (fourierEta mu (gamma fp 4)) <= 1 / 2)
    (hd : forall i,
      LiteralRoundedCirculantEigenvalues fp weight t c i ≠ 0)
    (Cinv : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) Complex)
    (hLeft : Cinv * fourierCirculant c = 1)
    (hRight : fourierCirculant c * Cinv = 1)
    (hRadiusHalf :
      Real.sqrt (((2 ^ t : Nat) : Real)) *
          ForwardRadiusLinearCoefficient t cMu * fp.u <= 1 / 2)
    (hConditionHalf :
      Condition2 (fourierCirculant c) Cinv *
        (Real.sqrt (((2 ^ t : Nat) : Real)) *
          ForwardRadiusLinearCoefficient t cMu * fp.u) <= 1 / 2) :
    let x := Cinv.mulVec b
    let xHat := LiteralRoundedCirculantSolve fp weight t c b
    let kappa := Condition2 (fourierCirculant c) Cinv
    let multiple := 10 * Real.sqrt (((2 ^ t : Nat) : Real)) *
      ForwardRadiusLinearCoefficient t cMu
    FinEuclideanNorm (xHat - x) <=
      multiple * kappa * fp.u * FinEuclideanNorm x := by
  dsimp only
  let radius : Real :=
    (t : Real) * fourierEta mu (gamma fp 4) + 6 * fp.u +
      FourierLiteralQuadraticCoefficient t cMu * fp.u ^ 2
  let s : Real := Real.sqrt (((2 ^ t : Nat) : Real))
  let linear : Real := ForwardRadiusLinearCoefficient t cMu
  let C : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) Complex := fourierCirculant c
  let kappa : Real := Condition2 C Cinv
  have hradiusLinear : radius <= linear * fp.u := by
    exact quadraticRadius_le_forwardLinearCoefficient_mul_u
      fp t mu cMu hmu hcMu hmuLinear hfourHalf
  have heta0 : 0 <= fourierEta mu (gamma fp 4) := by
    dsimp [fourierEta]
    exact add_nonneg hmu
      (mul_nonneg (gamma_nonneg fp hgamma4)
        (add_nonneg (Real.sqrt_nonneg _) hmu))
  have hradius0 : 0 <= radius := by
    dsimp [radius]
    exact add_nonneg
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) heta0)
        (mul_nonneg (by norm_num) fp.u_nonneg))
      (mul_nonneg (quadraticCoefficient_nonneg t cMu hcMu)
        (sq_nonneg _))
  have hsOne : 1 <= s := by
    dsimp [s]
    rw [Real.one_le_sqrt]
    exact_mod_cast (Nat.one_le_pow t 2 (by norm_num))
  have hcommon0 : 0 <= s * radius :=
    mul_nonneg (le_trans (by norm_num) hsOne) hradius0
  have hcommonHalf : s * radius <= 1 / 2 := by
    calc
      s * radius <= s * (linear * fp.u) :=
        mul_le_mul_of_nonneg_left hradiusLinear (le_trans (by norm_num) hsOne)
      _ = s * linear * fp.u := by ring
      _ <= 1 / 2 := hRadiusHalf
  have hkappa0 : 0 <= kappa := by
    dsimp [kappa, Condition2]
    positivity
  have hconditionActual : kappa * (s * radius) <= 1 / 2 := by
    calc
      kappa * (s * radius) <= kappa * (s * (linear * fp.u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hradiusLinear
            (le_trans (by norm_num) hsOne)) hkappa0
      _ = kappa * (s * linear * fp.u) := by ring
      _ <= 1 / 2 := hConditionHalf
  obtain ⟨deltaC, deltaX, deltaB, hEq, hC, hB, hX⟩ :=
    literal_quadraticRemainder
      fp hgamma4 weight mu cMu hmu hcMu hmuLinear hw t c b
        hfourHalf haHalf hsigmaHalf hrhoHalf hd
  have hMatrix : ‖fourierCirculant deltaC‖ <=
      (s * radius) * ‖C‖ := by
    simpa [s, radius, C] using
      circulant_generator_perturbation_l2OpNorm_le
        t c deltaC radius hradius0 hC
  have hBCommon : FinEuclideanNorm deltaB <=
      (s * radius) * FinEuclideanNorm b := by
    calc
      FinEuclideanNorm deltaB <=
          radius * FinEuclideanNorm b := hB
      _ <= (s * radius) * FinEuclideanNorm b := by
        have : radius <= s * radius := by nlinarith
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hXCommon : FinEuclideanNorm deltaX <=
      (s * radius) * FinEuclideanNorm
        (LiteralRoundedCirculantSolve fp weight t c b) := by
    calc
      FinEuclideanNorm deltaX <= radius *
          FinEuclideanNorm
            (LiteralRoundedCirculantSolve fp weight t c b) := hX
      _ <= (s * radius) * FinEuclideanNorm
          (LiteralRoundedCirculantSolve fp weight t c b) := by
        have : radius <= s * radius := by nlinarith
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hEqMatrix : (C + fourierCirculant deltaC).mulVec
      (LiteralRoundedCirculantSolve fp weight t c b + deltaX) =
        b + deltaB := by
    simpa [C, fourierCirculant_add] using hEq
  have hforward := mixed_forward_error_le_ten_condition_radius
    C Cinv (fourierCirculant deltaC) b
      (LiteralRoundedCirculantSolve fp weight t c b)
      deltaB deltaX (s * radius) hLeft hRight hEqMatrix hMatrix
      hBCommon hXCommon hcommon0 hcommonHalf hconditionActual
  dsimp only at hforward
  calc
    FinEuclideanNorm
        (LiteralRoundedCirculantSolve fp weight t c b - Cinv.mulVec b) <=
      10 * kappa * (s * radius) * FinEuclideanNorm (Cinv.mulVec b) := by
        simpa [C, kappa] using hforward
    _ <= 10 * kappa * (s * (linear * fp.u)) *
        FinEuclideanNorm (Cinv.mulVec b) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hradiusLinear
            (le_trans (by norm_num) hsOne))
          (mul_nonneg (by norm_num) hkappa0))
        (norm_nonneg _)
    _ = (10 * s * linear) * kappa * fp.u *
        FinEuclideanNorm (Cinv.mulVec b) := by ring

end NumStability
