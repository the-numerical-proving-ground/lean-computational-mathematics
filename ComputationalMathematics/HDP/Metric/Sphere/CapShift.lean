import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Neighborhood witnesses for spherical caps

An explicit radius threshold gives a point in the original cap within a fixed
Euclidean distance of each point in a slightly shrunken shifted cap. The
threshold is uniform over real inner-product spaces and unit poles. The proof
uses the tangential component of the given point and includes every dimension.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace NumStability.HDP.Metric.Sphere.CapShift

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The tangential component supplied by the given point itself. -/
def tangent (p x : E) : E := x - (inner ℝ p x) • p

theorem tangent_orthogonal (p x : E) (hp : ‖p‖=1) :
    inner ℝ p (tangent p x)=0 := by
  simp only [tangent, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hp, one_pow, mul_one, sub_self]

theorem tangent_norm_sq (p x : E) (hp : ‖p‖=1) :
    ‖tangent p x‖^2=‖x‖^2-(inner ℝ p x)^2 := by
  simp only [tangent, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hp,
    mul_one, real_inner_smul_right, real_inner_comm x p, sq_abs]
  ring

/-- A quantitative cap witness from two explicit scalar lower bounds onR.
The pole and space do not enter either bound. -/
theorem cap_shift_of_radius_bounds (p x : E) (hp : ‖p‖=1)
    (b ε η R : ℝ) (hε : 0<ε) (hη : 0<η)
    (hR : 2*(|b|+ε+1) ≤ R)
    (herror : ε*(2*|b|+ε) ≤ η*R)
    (hx : ‖x‖=R) (hheight : inner ℝ p x ≤ b+ε-η) :
    ∃ y : E, ‖y‖=R ∧ inner ℝ p y ≤ b ∧ dist x y ≤ ε := by
  by_cases hxb : inner ℝ p x ≤ b
  · exact ⟨x,hx,hxb,by simpa only [dist_self] using hε.le⟩
  have hu_gt : b < inner ℝ p x := lt_of_not_ge hxb
  let u : ℝ := inner ℝ p x
  let A : ℝ := |b|+ε
  let w : E := tangent p x
  let t : ℝ := ‖w‖
  let β : ℝ := Real.sqrt (R^2-b^2)
  have hA : 0≤A := by dsimp [A]; positivity
  have hRpos : 0<R := by nlinarith only [hR,hε,abs_nonneg b]
  have hR2A : 2*A ≤ R := by dsimp [A]; linarith
  have hR2Asq : (2*A)^2 ≤ R^2 := (sq_le_sq₀ (by positivity) hRpos.le).2 hR2A
  have hu_abs : |u|≤A := by
    apply abs_le.mpr
    dsimp [u,A]
    constructor <;> linarith only [hheight,hu_gt,hε,hη,neg_abs_le b,le_abs_self b]
  have hu_sq : u^2≤A^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg u) hA).2 hu_abs
  have hb_abs : |b|≤A := by dsimp [A]; linarith
  have hb_sq : b^2≤A^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg b) hA).2 hb_abs
  have hw_sq : t^2=R^2-u^2 := by
    simpa only [t,w,u,hx] using tangent_norm_sq p x hp
  have ht_nonneg : 0≤t := norm_nonneg w
  have ht_half : R/2≤t := by
    apply (sq_le_sq₀ (by positivity) ht_nonneg).1
    nlinarith only [hR2Asq,hu_sq,hw_sq]
  have ht_pos : 0<t := lt_of_lt_of_le (by positivity) ht_half
  have hradicand : 0≤R^2-b^2 := by nlinarith only [hR2Asq,hb_sq]
  have hβ_sq : β^2=R^2-b^2 := Real.sq_sqrt hradicand
  have hβ_nonneg : 0≤β := Real.sqrt_nonneg _
  have hβ_half : R/2≤β := by
    apply (sq_le_sq₀ (by positivity) hβ_nonneg).1
    nlinarith only [hR2Asq,hb_sq,hβ_sq]
  have hpw : inner ℝ p w=0 := tangent_orthogonal p x hp
  let y : E := b • p + (β/t) • w
  have hscaled : ‖(β/t) • w‖=β := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hβ_nonneg ht_pos.le)]
    change β/t*t=β
    exact div_mul_cancel₀ β ht_pos.ne'
  have hcross : inner ℝ (b • p) ((β/t) • w)=0 := by
    rw [real_inner_smul_left,real_inner_smul_right,hpw]
    ring
  have hy_sq : ‖y‖^2=R^2 := by
    dsimp only [y]
    rw [norm_add_sq_real,hcross,hscaled,norm_smul,Real.norm_eq_abs,hp,mul_one]
    nlinarith only [hβ_sq,sq_abs b]
  have hy_norm : ‖y‖=R := (sq_eq_sq₀ (norm_nonneg y) hRpos.le).mp hy_sq
  have hy_height : inner ℝ p y=b := by
    dsimp only [y]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hpw,
      real_inner_self_eq_norm_sq,hp]
    ring
  have hdu : 0≤u-b := by dsimp [u]; linarith
  have hduε : u-b≤ε := by dsimp [u]; linarith
  have hsum_abs : |u+b|≤2*|b|+ε := by
    apply abs_le.mpr
    dsimp [u]
    constructor <;> linarith only [hheight,hu_gt,hε,hη,neg_abs_le b,le_abs_self b]
  have hnumerator : |u^2-b^2|≤ε*(2*|b|+ε) := by
    rw [show u^2-b^2=(u-b)*(u+b) by ring,abs_mul,abs_of_nonneg hdu]
    exact mul_le_mul hduε hsum_abs (abs_nonneg _) hε.le
  have hroot : |t-β| *(t+β)=|u^2-b^2| := by
    calc
      _ = |(t-β)*(t+β)| := by rw [abs_mul,abs_of_nonneg (by positivity : 0≤t+β)]
      _ = |b^2-u^2| := by congr 1; nlinarith only [hw_sq,hβ_sq]
      _ = _ := abs_sub_comm _ _
  have habserror : |t-β|≤η := by
    have hproduct : |t-β| *R≤η*R := by
      calc
        _ ≤ |t-β| *(t+β) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |u^2-b^2| := hroot
        _ ≤ ε*(2*|b|+ε) := hnumerator
        _ ≤ η*R := herror
    exact (mul_le_mul_iff_left₀ hRpos).mp hproduct
  have hdecomp : x-y=(u-b) • p+(1-β/t) • w := by
    dsimp [y,w,tangent,u]
    module
  have hfirst : ‖(u-b) • p‖=u-b := by
    rw [norm_smul,Real.norm_eq_abs,hp,mul_one,abs_of_nonneg hdu]
  have hsecond : ‖(1-β/t) • w‖=|t-β| := by
    rw [norm_smul,Real.norm_eq_abs,one_sub_div ht_pos.ne',abs_div,abs_of_pos ht_pos]
    change |t-β| /t*t=|t-β|
    exact div_mul_cancel₀ _ ht_pos.ne'
  refine ⟨y,hy_norm,hy_height.le,?_⟩
  calc
    dist x y = ‖x-y‖ := dist_eq_norm x y
    _ ≤ ‖(u-b) • p‖+‖(1-β/t) • w‖ := by rw [hdecomp]; exact norm_add_le _ _
    _ = (u-b)+|t-β| := by rw [hfirst,hsecond]
    _ ≤ ε := by dsimp only [u] at *; linarith only [hheight,habserror]

/-- Radius threshold independent of the space, dimension, pole and point. -/
def capShiftRadius (b ε η : ℝ) : ℝ :=
  max (2*(|b|+ε+1)) (ε*(2*|b|+ε)/η)

/-- Every slightly shrunken shifted cap lies in the actual witnessed closed
ε-neighborhood of the original cap on every sufficiently large-radius sphere.
The radius is chosen before the entire real inner-product space and unit pole. -/
theorem cap_shift_uniform (b ε η : ℝ) (hε : 0<ε) (hη : 0<η) :
    ∃ R₀ : ℝ, 0<R₀ ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (p : E), ‖p‖=1 → ∀ (R : ℝ), R₀≤R →
          ∀ x : E, ‖x‖=R → inner ℝ p x≤b+ε-η →
            ∃ y : E, ‖y‖=R ∧ inner ℝ p y≤b ∧ dist x y≤ε := by
  refine ⟨capShiftRadius b ε η,?_,?_⟩
  · have h := le_max_left (2*(|b|+ε+1)) (ε*(2*|b|+ε)/η)
    dsimp [capShiftRadius]
    exact lt_of_lt_of_le (by positivity) h
  · intro E _ _ p hp R hR x hx hh
    have hfirst : 2*(|b|+ε+1)≤R := (le_max_left _ _).trans hR
    have hsecond : ε*(2*|b|+ε)/η≤R := (le_max_right _ _).trans hR
    have herror : ε*(2*|b|+ε)≤η*R := by
      have h := (div_le_iff₀ hη).mp hsecond
      simpa only [mul_comm R η] using h
    exact cap_shift_of_radius_bounds p x hp b ε η R hε hη hfirst herror hx hh

end NumStability.HDP.Metric.Sphere.CapShift
