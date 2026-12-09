/-
(Notes and References): Turnbull--Aitken's rank-one
unitary map between equal-length vectors.

The source states that, when `‖x‖₂ = ‖y‖₂` and `x ≠ -y`, a unitary matrix
of the form `R = α z zᴴ - I` can be constructed so that `R x = y`.  The
construction below makes the witnesses explicit:

  z = x + y,    α = (zᴴ x)⁻¹,    R = α z zᴴ - I.

The coefficient is generally complex.  Thus this is a unitary rank-one
update, not necessarily a Hermitian Householder reflector.  A real
orthogonal specialization is provided at the end of the file.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import ComputationalMathematics.Analysis.VectorNorms.Basic
import ComputationalMathematics.Algorithms.LinearSystems.QR.HouseholderSpec

namespace NumStability

open scoped BigOperators Matrix

/-- The standard conjugate-linear-in-the-first-argument inner product on
finite complex coordinate vectors. -/
noncomputable def TurnbullAitkenInner {n : ℕ}
    (u v : CVec n) : ℂ :=
  ∑ i : Fin n, star (u i) * v i

@[simp] private lemma TurnbullAitkenInner_add_left
    {n : ℕ} (u v w : CVec n) :
    TurnbullAitkenInner (u + v) w =
      TurnbullAitkenInner u w +
        TurnbullAitkenInner v w := by
  simp [TurnbullAitkenInner, add_mul, Finset.sum_add_distrib]

@[simp] private lemma TurnbullAitkenInner_add_right
    {n : ℕ} (u v w : CVec n) :
    TurnbullAitkenInner u (v + w) =
      TurnbullAitkenInner u v +
        TurnbullAitkenInner u w := by
  simp [TurnbullAitkenInner, mul_add, Finset.sum_add_distrib]

@[simp] private lemma TurnbullAitkenInner_star
    {n : ℕ} (u v : CVec n) :
    star (TurnbullAitkenInner u v) =
      TurnbullAitkenInner v u := by
  simp [TurnbullAitkenInner, star_mul, mul_comm]

/-- Turnbull--Aitken's vector `z = x + y`. -/
noncomputable def TurnbullAitkenZ {n : ℕ}
    (x y : CVec n) : CVec n :=
  x + y

/-- Turnbull--Aitken's coefficient `α = (zᴴx)⁻¹`. -/
noncomputable def TurnbullAitkenAlpha {n : ℕ}
    (x y : CVec n) : ℂ :=
  (TurnbullAitkenInner (TurnbullAitkenZ x y) x)⁻¹

/-- The source's rank-one matrix `R = α z zᴴ - I`. -/
noncomputable def TurnbullAitkenMatrix {n : ℕ}
    (x y : CVec n) : Matrix (Fin n) (Fin n) ℂ :=
  TurnbullAitkenAlpha x y •
      Matrix.vecMulVec (TurnbullAitkenZ x y)
        (star (TurnbullAitkenZ x y)) -
    1

private lemma TurnbullAitkenInner_self_eq_of_twoNorm_eq
    {n : ℕ} {x y : CVec n}
    (hxy : complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) x =
      complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) y) :
    TurnbullAitkenInner x x =
      TurnbullAitkenInner y y := by
  have hnorm : ‖WithLp.toLp (2 : ENNReal) x‖ =
      ‖WithLp.toLp (2 : ENNReal) y‖ := by
    rw [complexVecLpNorm_two_eq_toLp, complexVecLpNorm_two_eq_toLp] at hxy
    exact hxy
  have hinner :
      inner ℂ (WithLp.toLp (2 : ENNReal) x) (WithLp.toLp (2 : ENNReal) x) =
        inner ℂ (WithLp.toLp (2 : ENNReal) y) (WithLp.toLp (2 : ENNReal) y) := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm]
  change (∑ i : Fin n, inner ℂ (x i) (x i)) =
    ∑ i : Fin n, inner ℂ (y i) (y i) at hinner
  simpa only [TurnbullAitkenInner, RCLike.inner_apply', starRingEnd_apply] using hinner

private lemma TurnbullAitkenZ_ne_zero
    {n : ℕ} {x y : CVec n} (hopp : x ≠ -y) :
    TurnbullAitkenZ x y ≠ 0 := by
  intro hz
  apply hopp
  ext i
  have hi := congrFun hz i
  simpa [TurnbullAitkenZ] using eq_neg_of_add_eq_zero_left hi

private lemma TurnbullAitkenInner_self_ne_zero
    {n : ℕ} {z : CVec n} (hz : z ≠ 0) :
    TurnbullAitkenInner z z ≠ 0 := by
  have hzLp : WithLp.toLp (2 : ENNReal) z ≠ 0 := by
    intro hz0
    apply hz
    exact (WithLp.toLp_eq_zero (2 : ENNReal)).mp hz0
  have hinner :
      inner ℂ (WithLp.toLp (2 : ENNReal) z) (WithLp.toLp (2 : ENNReal) z) ≠ 0 :=
    inner_self_ne_zero.mpr hzLp
  change (∑ i : Fin n, inner ℂ (z i) (z i)) ≠ 0 at hinner
  simpa only [TurnbullAitkenInner, RCLike.inner_apply', starRingEnd_apply] using hinner

private lemma TurnbullAitken_denominator_identity
    {n : ℕ} {x y : CVec n}
    (hxy : complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) x =
      complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) y) :
    let z := TurnbullAitkenZ x y
    TurnbullAitkenInner z z =
      TurnbullAitkenInner z x +
        star (TurnbullAitkenInner z x) := by
  dsimp only
  have hself := TurnbullAitkenInner_self_eq_of_twoNorm_eq hxy
  simp only [TurnbullAitkenZ,
    TurnbullAitkenInner_add_left,
    TurnbullAitkenInner_add_right, star_add,
    TurnbullAitkenInner_star] at hself ⊢
  rw [hself]
  ring

/-- The scalar `zᴴx` in the explicit construction is nonzero; no denominator
nonbreakdown premise is needed beyond the source assumptions. -/
theorem TurnbullAitken_denominator_ne_zero
    {n : ℕ} {x y : CVec n}
    (hxy : complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) x =
      complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) y)
    (hopp : x ≠ -y) :
    TurnbullAitkenInner (TurnbullAitkenZ x y) x ≠ 0 := by
  let z := TurnbullAitkenZ x y
  let s := TurnbullAitkenInner z x
  have hz : z ≠ 0 := TurnbullAitkenZ_ne_zero hopp
  have hzz : TurnbullAitkenInner z z ≠ 0 :=
    TurnbullAitkenInner_self_ne_zero hz
  have hid : TurnbullAitkenInner z z = s + star s := by
    simpa [z, s] using TurnbullAitken_denominator_identity hxy
  have hs : s ≠ 0 := by
    intro hs0
    apply hzz
    rw [hid, hs0]
    simp
  simpa [z, s] using hs

/-- The explicit Turnbull--Aitken rank-one update sends `x` exactly to `y`. -/
theorem TurnbullAitken_mulVec_eq
    {n : ℕ} {x y : CVec n}
    (hxy : complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) x =
      complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) y)
    (hopp : x ≠ -y) :
    TurnbullAitkenMatrix x y *ᵥ x = y := by
  let z := TurnbullAitkenZ x y
  let s := TurnbullAitkenInner z x
  have hs : s ≠ 0 := by
    simpa [z, s] using TurnbullAitken_denominator_ne_zero hxy hopp
  ext i
  simp only [TurnbullAitkenMatrix, TurnbullAitkenAlpha,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    Matrix.one_mulVec]
  change s⁻¹ * (z i * s) - x i = y i
  calc
    s⁻¹ * (z i * s) - x i = z i * (s⁻¹ * s) - x i := by ring
    _ = z i - x i := by rw [inv_mul_cancel₀ hs, mul_one]
    _ = y i := by simp [z, TurnbullAitkenZ]

private lemma TurnbullAitken_unitary_coefficient
    {n : ℕ} {x y : CVec n}
    (hxy : complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) x =
      complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) y)
    (hopp : x ≠ -y) :
    let z := TurnbullAitkenZ x y
    let s := TurnbullAitkenInner z x
    star s⁻¹ * s⁻¹ * TurnbullAitkenInner z z =
      star s⁻¹ + s⁻¹ := by
  dsimp only
  let z := TurnbullAitkenZ x y
  let s := TurnbullAitkenInner z x
  change star s⁻¹ * s⁻¹ * TurnbullAitkenInner z z =
    star s⁻¹ + s⁻¹
  have hs : s ≠ 0 := by
    simpa [z, s] using TurnbullAitken_denominator_ne_zero hxy hopp
  have hstars : star s ≠ 0 := by simpa using hs
  have hid : TurnbullAitkenInner z z = s + star s := by
    simpa [z, s] using TurnbullAitken_denominator_identity hxy
  rw [hid, star_inv₀]
  field_simp [hs, hstars]

/-- The explicit matrix `α z zᴴ - I` is unitary. -/
theorem TurnbullAitken_mem_unitaryGroup
    {n : ℕ} {x y : CVec n}
    (hxy : complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) x =
      complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) y)
    (hopp : x ≠ -y) :
    TurnbullAitkenMatrix x y ∈
      Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  let z := TurnbullAitkenZ x y
  let s := TurnbullAitkenInner z x
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec z (star z)
  have hcoef : star s⁻¹ * s⁻¹ * TurnbullAitkenInner z z =
      star s⁻¹ + s⁻¹ := by
    simpa [z, s] using TurnbullAitken_unitary_coefficient hxy hopp
  have hVstar : star V = V := by
    rw [Matrix.star_eq_conjTranspose]
    simp [V]
  have hVV : V * V = TurnbullAitkenInner z z • V := by
    ext i j
    simp only [V, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, TurnbullAitkenInner]
    calc
      (∑ k : Fin n, (z i * star (z k)) * (z k * star (z j))) =
          z i * (∑ k : Fin n, star (z k) * z k) * star (z j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _hk
            ring
      _ = (∑ k : Fin n, star (z k) * z k) *
          (z i * star (z j)) := by ring
  have hcoefAssoc :
      star s⁻¹ * (s⁻¹ * TurnbullAitkenInner z z) =
        star s⁻¹ + s⁻¹ := by
    rw [← mul_assoc]
    exact hcoef
  change star (s⁻¹ • V - 1) * (s⁻¹ • V - 1) = 1
  rw [star_sub, star_smul, hVstar, star_one]
  rw [Matrix.sub_mul, Matrix.mul_sub]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hVV]
  simp only [mul_one, one_mul, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, V]
  by_cases hij : i = j
  · subst j
    rw [hcoefAssoc]
    simp
    ring
  · simp only [hij, ↓reduceIte]
    rw [hcoefAssoc]
    simp only [smul_eq_mul]
    ring

/-- (Turnbull--Aitken).**

For equal Euclidean-length complex vectors with `x ≠ -y`, the displayed
witnesses

`z = x + y`, `α = (zᴴx)⁻¹`, and `R = α z zᴴ - I`

give a unitary matrix satisfying `R x = y`.  Both the rank-one form and the
action are conclusions of the construction, not caller-supplied properties. -/
theorem turnbullAitken_equal_norm_rankOne_unitary
    {n : ℕ} (x y : CVec n)
    (hxy : complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) x =
      complexVecLpNorm (ENNReal.ofReal (2 : ℝ)) y)
    (hopp : x ≠ -y) :
    let z := TurnbullAitkenZ x y
    let α := TurnbullAitkenAlpha x y
    let R := TurnbullAitkenMatrix x y
    α = (TurnbullAitkenInner z x)⁻¹ ∧
      R = α • Matrix.vecMulVec z (star z) - 1 ∧
      R ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      R *ᵥ x = y := by
  dsimp only
  exact ⟨rfl, rfl,
    TurnbullAitken_mem_unitaryGroup hxy hopp,
    TurnbullAitken_mulVec_eq hxy hopp⟩

/-! ### Real orthogonal specialization -/

/-- Real dot product used by the Turnbull--Aitken specialization. -/
noncomputable def TurnbullAitkenRealInner {n : ℕ}
    (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- The real specialization of `z = x + y`. -/
noncomputable def TurnbullAitkenRealZ {n : ℕ}
    (x y : Fin n → ℝ) : Fin n → ℝ :=
  x + y

/-- The real coefficient `(zᵀx)⁻¹`. -/
noncomputable def TurnbullAitkenRealAlpha {n : ℕ}
    (x y : Fin n → ℝ) : ℝ :=
  (TurnbullAitkenRealInner
    (TurnbullAitkenRealZ x y) x)⁻¹

/-- The real matrix `α z zᵀ - I`. -/
noncomputable def TurnbullAitkenRealMatrix {n : ℕ}
    (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  TurnbullAitkenRealAlpha x y •
      Matrix.vecMulVec (TurnbullAitkenRealZ x y)
        (TurnbullAitkenRealZ x y) -
    1

private lemma TurnbullAitkenRealInner_self_eq_of_norm_eq
    {n : ℕ} {x y : Fin n → ℝ} (hxy : vecNorm2 x = vecNorm2 y) :
    TurnbullAitkenRealInner x x =
      TurnbullAitkenRealInner y y := by
  have hsq := congrArg (fun t : ℝ => t ^ 2) hxy
  change vecNorm2 x ^ 2 = vecNorm2 y ^ 2 at hsq
  rw [vecNorm2_sq, vecNorm2_sq] at hsq
  simpa [TurnbullAitkenRealInner, vecNorm2Sq, pow_two] using hsq

private lemma TurnbullAitkenRealZ_ne_zero
    {n : ℕ} {x y : Fin n → ℝ} (hopp : x ≠ -y) :
    TurnbullAitkenRealZ x y ≠ 0 := by
  intro hz
  apply hopp
  ext i
  have hi := congrFun hz i
  simpa [TurnbullAitkenRealZ] using eq_neg_of_add_eq_zero_left hi

private lemma TurnbullAitkenRealInner_self_ne_zero
    {n : ℕ} {z : Fin n → ℝ} (hz : z ≠ 0) :
    TurnbullAitkenRealInner z z ≠ 0 := by
  intro hzero
  apply hz
  have hnormSq : vecNorm2Sq z = 0 := by
    simpa [TurnbullAitkenRealInner, vecNorm2Sq, pow_two] using hzero
  have hnorm : vecNorm2 z = 0 := by
    apply sq_eq_zero_iff.mp
    rw [vecNorm2_sq, hnormSq]
  exact funext ((vecNorm2_eq_zero_iff z).mp hnorm)

private lemma TurnbullAitkenReal_denominator_identity
    {n : ℕ} {x y : Fin n → ℝ} (hxy : vecNorm2 x = vecNorm2 y) :
    let z := TurnbullAitkenRealZ x y
    TurnbullAitkenRealInner z z =
      2 * TurnbullAitkenRealInner z x := by
  dsimp only
  have hself := TurnbullAitkenRealInner_self_eq_of_norm_eq hxy
  simp only [TurnbullAitkenRealInner,
    TurnbullAitkenRealZ, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib] at hself ⊢
  rw [hself]
  have hcross : (∑ i : Fin n, x i * y i) = ∑ i : Fin n, y i * x i := by
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [hcross]
  ring

/-- The real denominator `zᵀx` is nonzero under exactly the source
assumptions. -/
theorem TurnbullAitkenReal_denominator_ne_zero
    {n : ℕ} {x y : Fin n → ℝ}
    (hxy : vecNorm2 x = vecNorm2 y) (hopp : x ≠ -y) :
    TurnbullAitkenRealInner
      (TurnbullAitkenRealZ x y) x ≠ 0 := by
  let z := TurnbullAitkenRealZ x y
  let s := TurnbullAitkenRealInner z x
  have hz : z ≠ 0 := TurnbullAitkenRealZ_ne_zero hopp
  have hzz : TurnbullAitkenRealInner z z ≠ 0 :=
    TurnbullAitkenRealInner_self_ne_zero hz
  have hid : TurnbullAitkenRealInner z z = 2 * s := by
    simpa [z, s] using TurnbullAitkenReal_denominator_identity hxy
  have hs : s ≠ 0 := by
    intro hs0
    apply hzz
    rw [hid, hs0, mul_zero]
  simpa [z, s] using hs

private lemma TurnbullAitkenReal_alpha_mul_selfInner
    {n : ℕ} {x y : Fin n → ℝ}
    (hxy : vecNorm2 x = vecNorm2 y) (hopp : x ≠ -y) :
    TurnbullAitkenRealAlpha x y *
      TurnbullAitkenRealInner
        (TurnbullAitkenRealZ x y)
        (TurnbullAitkenRealZ x y) = 2 := by
  let z := TurnbullAitkenRealZ x y
  let s := TurnbullAitkenRealInner z x
  have hs : s ≠ 0 := by
    simpa [z, s] using
      TurnbullAitkenReal_denominator_ne_zero hxy hopp
  have hid : TurnbullAitkenRealInner z z = 2 * s := by
    simpa [z, s] using TurnbullAitkenReal_denominator_identity hxy
  change s⁻¹ * TurnbullAitkenRealInner z z = 2
  rw [hid]
  field_simp [hs]

/-- The real rank-one update sends `x` to `y`. -/
theorem TurnbullAitkenReal_mulVec_eq
    {n : ℕ} {x y : Fin n → ℝ}
    (hxy : vecNorm2 x = vecNorm2 y) (hopp : x ≠ -y) :
    TurnbullAitkenRealMatrix x y *ᵥ x = y := by
  let z := TurnbullAitkenRealZ x y
  let s := TurnbullAitkenRealInner z x
  have hs : s ≠ 0 := by
    simpa [z, s] using
      TurnbullAitkenReal_denominator_ne_zero hxy hopp
  ext i
  simp only [TurnbullAitkenRealMatrix,
    TurnbullAitkenRealAlpha, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Matrix.one_mulVec]
  change s⁻¹ * (z i * s) - x i = y i
  calc
    s⁻¹ * (z i * s) - x i = z i * (s⁻¹ * s) - x i := by ring
    _ = z i - x i := by rw [inv_mul_cancel₀ hs, mul_one]
    _ = y i := by simp [z, TurnbullAitkenRealZ]

private lemma TurnbullAitkenRealMatrix_eq_neg_householder
    {n : ℕ} (x y : Fin n → ℝ) :
    TurnbullAitkenRealMatrix x y =
      -householder n (TurnbullAitkenRealZ x y)
        (TurnbullAitkenRealAlpha x y) := by
  ext i j
  simp only [TurnbullAitkenRealMatrix, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
    Pi.neg_apply, householder]
  unfold idMatrix
  by_cases hij : i = j <;> simp [hij] <;> ring

private lemma IsOrthogonal.neg {n : ℕ} {U : Fin n → Fin n → ℝ}
    (hU : IsOrthogonal n U) : IsOrthogonal n (-U) := by
  constructor
  · intro i j
    simpa [matTranspose] using hU.1 i j
  · intro i j
    simpa [matTranspose] using hU.2 i j

/-- The real specialization is orthogonal. -/
theorem TurnbullAitkenReal_isOrthogonal
    {n : ℕ} {x y : Fin n → ℝ}
    (hxy : vecNorm2 x = vecNorm2 y) (hopp : x ≠ -y) :
    IsOrthogonal n (TurnbullAitkenRealMatrix x y) := by
  let z := TurnbullAitkenRealZ x y
  let α := TurnbullAitkenRealAlpha x y
  have hα : α * (∑ k : Fin n, z k * z k) = 2 := by
    simpa [z, α, TurnbullAitkenRealInner] using
      TurnbullAitkenReal_alpha_mul_selfInner hxy hopp
  have hP : IsOrthogonal n (householder n z α) :=
    householder_orthogonal n z α hα
  rw [TurnbullAitkenRealMatrix_eq_neg_householder]
  exact hP.neg

/-- Real orthogonal corollary of the source-facing complex construction. -/
theorem turnbullAitken_equal_norm_rankOne_orthogonal
    {n : ℕ} (x y : Fin n → ℝ)
    (hxy : vecNorm2 x = vecNorm2 y) (hopp : x ≠ -y) :
    let z := TurnbullAitkenRealZ x y
    let α := TurnbullAitkenRealAlpha x y
    let R := TurnbullAitkenRealMatrix x y
    α = (TurnbullAitkenRealInner z x)⁻¹ ∧
      R = α • Matrix.vecMulVec z z - 1 ∧
      IsOrthogonal n R ∧
      R *ᵥ x = y := by
  dsimp only
  exact ⟨rfl, rfl,
    TurnbullAitkenReal_isOrthogonal hxy hopp,
    TurnbullAitkenReal_mulVec_eq hxy hopp⟩

end NumStability
