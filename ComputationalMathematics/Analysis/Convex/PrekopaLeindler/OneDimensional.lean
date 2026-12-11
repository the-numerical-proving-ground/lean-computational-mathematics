import ComputationalMathematics.Analysis.Calculus.CumulativeTransport
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-dimensional midpoint Prékopa–Leindler

Monotone cumulative transport and the one-dimensional change-of-variables
formula prove the midpoint integral inequality. The equal-mass comparison is
followed by rescaling to arbitrary positive total masses.

The two density functions are continuous, strictly positive and integrable on
all of the real line. Their midpoint majorant is assumed only integrable and
satisfying the pointwise geometric-mean bound. No probability normalization,
concentration hypothesis or change-of-variables conclusion is assumed.
-/
noncomputable section
open MeasureTheory Set
open NumStability.CumulativeTransport

namespace NumStability.PrekopaLeindler.OneDimensional

/-- The scalar arithmetic-geometric mean estimate used with the transport
Jacobian in the midpoint integral comparison. -/
private lemma midpoint_jacobian_ge (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a ≤ ((1 + a / b) / 2) * Real.sqrt (a * b) := by
  have hq := Real.sqrt_nonneg (a * b)
  have hq2 := Real.sq_sqrt (mul_pos ha hb).le
  have hsum : 2 * Real.sqrt (a * b) ≤ a + b := by
    have hs : Real.sqrt (a * b) ≤ (a + b) / 2 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [sq_nonneg (a - b)]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsum hq
  rw [show ((1 + a / b) / 2) * Real.sqrt (a * b) =
      (a + b) * Real.sqrt (a * b) / (2 * b) by field_simp; ring]
  apply (le_div_iff₀ (by positivity : 0 < 2 * b)).mpr
  nlinarith [hq2]

/-- One-dimensional midpoint Prékopa–Leindler for equal positive masses.
The functions `f` and `g` are continuous, strictly positive and integrable;
`h` need only be integrable and satisfy the pointwise midpoint inequality. -/
lemma midpoint_equal_mass (f g h : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable f) (hgi : Integrable g) (hhi : Integrable h)
    (hfp : ∀ x, 0 < f x) (hgp : ∀ x, 0 < g x)
    (hm : (∫ x, f x) = ∫ x, g x)
    (hmid : ∀ x y, Real.sqrt (f x * g y) ≤ h ((x + y) / 2)) :
    (∫ x, f x) ≤ ∫ x, h x := by
  let T := transport f g hg hgi hgp
  let S := midpointMap T
  let D := fun x => (1 + f x / g (T x)) / 2
  have hT (x : ℝ) : HasDerivAt T (f x / g (T x)) x :=
    hasDerivAt_transport f g hf hg hfi hgi hfp hgp hm x
  have hmT : Monotone T :=
    (strictMono_transport f g hf hg hfi hgi hfp hgp hm).monotone
  have hcT : Continuous T := continuous_iff_continuousAt.mpr (fun x => (hT x).continuousAt)
  have hS (x : ℝ) : HasDerivAt S (D x) x := hasDerivAt_midpointMap (hT x)
  have hiS : Set.InjOn S univ := (strictMono_midpointMap T hmT).injective.injOn
  have hrS : S '' univ = univ := by
    rw [image_univ, (surjective_midpointMap T hcT hmT).range_eq]
  have hD (x : ℝ) : 0 < D x := by
    dsimp [D]
    exact div_pos (add_pos zero_lt_one (div_pos (hfp x) (hgp _))) (by norm_num)
  have hchange := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hS x).hasDerivWithinAt) hiS h
  have hint := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hS x).hasDerivWithinAt) hiS h
  have hchange' : (∫ x, h x) = ∫ x, D x * h (S x) := by
    simpa only [hrS, setIntegral_univ, smul_eq_mul,
      abs_of_pos (hD _)] using hchange
  have hint' : Integrable (fun x => D x * h (S x)) := by
    have hh : IntegrableOn h (S '' univ) := by simpa only [hrS, integrableOn_univ] using hhi
    simpa only [integrableOn_univ, smul_eq_mul, abs_of_pos (hD _)] using hint.mp hh
  rw [hchange']
  apply integral_mono hfi hint'
  intro x
  exact (midpoint_jacobian_ge (f x) (g (T x)) (hfp x) (hgp _)).trans
    (mul_le_mul_of_nonneg_left (hmid x (T x)) (hD x).le)

/-- A continuous strictly positive integrable real density has positive total mass. -/
private lemma integral_pos_of_continuous_pos (f : ℝ → ℝ) (hf : Continuous f)
    (hfi : Integrable f) (hfp : ∀ x, 0 < f x) : 0 < ∫ x, f x := by
  have h := mem_range_self (f := cumulativeIntegral f) 0
  rw [range_cumulativeIntegral f hf hfi hfp] at h
  exact h.1.trans h.2

/-- One-dimensional midpoint Prékopa–Leindler for arbitrary positive masses:
the integral of the midpoint majorant is at least the geometric mean of
the two integrals. Only `f` and `g` require continuity and strict positivity;
no continuity or positivity hypothesis on the integrable `h` is added. -/
lemma midpoint (f g h : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable f) (hgi : Integrable g) (hhi : Integrable h)
    (hfp : ∀ x, 0 < f x) (hgp : ∀ x, 0 < g x)
    (hmid : ∀ x y, Real.sqrt (f x * g y) ≤ h ((x + y) / 2)) :
    Real.sqrt ((∫ x, f x) * (∫ x, g x)) ≤ ∫ x, h x := by
  let a := ∫ x, f x
  let b := ∫ x, g x
  let c := Real.sqrt (a * b)
  have ha : 0 < a := integral_pos_of_continuous_pos f hf hfi hfp
  have hb : 0 < b := integral_pos_of_continuous_pos g hg hgi hgp
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hc2 : c * c = a * b := by simpa only [sq] using Real.sq_sqrt (mul_pos ha hb).le
  let F := fun x => (c / a) * f x
  let G := fun x => (c / b) * g x
  have hF : (∫ x, F x) = c := by
    rw [integral_const_mul]
    change c / a * a = c
    field_simp
  have hG : (∫ x, G x) = c := by
    rw [integral_const_mul]
    change c / b * b = c
    field_simp
  have hfg (x y : ℝ) : F x * G y = f x * g y := by
    dsimp [F, G]
    field_simp
    convert congrArg (fun z : ℝ => z * f x * g y) hc2 using 1 <;> ring
  have h := midpoint_equal_mass F G h (hf.const_mul _) (hg.const_mul _)
    (hfi.const_mul _) (hgi.const_mul _) hhi
    (fun x => mul_pos (div_pos hc ha) (hfp x))
    (fun x => mul_pos (div_pos hc hb) (hgp x)) (hF.trans hG.symm)
    (fun x y => by rw [hfg x y]; exact hmid x y)
  rwa [hF] at h

end NumStability.PrekopaLeindler.OneDimensional
