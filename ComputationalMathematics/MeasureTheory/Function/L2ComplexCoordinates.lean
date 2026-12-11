import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Actual real and imaginary coordinates in complex L2

The ordinary pointwise real and imaginary maps and real inclusion induce
bounded real-linear maps on the existing L2 spaces. Almost-everywhere
identities prove exact reconstruction and the genuine action of multiplication
by I. These coordinate identities prepare the actual complex extension of the
real energy resolvent for the available complex functional calculus. All L2
spaces retain their existing norms and scalar structures.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace NumStability.MeasureTheory.Function.L2ComplexCoordinates
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual real-part map on equivalence classes. -/
def realPart : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.reCLM.compLpL 2 μ
/-- The actual imaginary-part map on equivalence classes. -/
def imaginaryPart : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.imCLM.compLpL 2 μ
/-- The actual pointwise inclusion of real L2 into complex L2. -/
def ofReal : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpL 2 μ

/-- Real-part extraction is a left inverse to the actual inclusion. -/
theorem realPart_ofReal (f : Lp ℝ 2 μ) : realPart μ (ofReal μ f) = f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (ofReal μ f),
    Complex.ofRealCLM.coeFn_compLpL f] with a ha hb
  change (Complex.reCLM.compLpL 2 μ (Complex.ofRealCLM.compLpL 2 μ f)) a = f a
  dsimp only [realPart, imaginaryPart, ofReal] at *
  rw [ha, hb]
  rfl

/-- Included real functions have zero imaginary part as actual L2 classes. -/
theorem imaginaryPart_ofReal (f : Lp ℝ 2 μ) : imaginaryPart μ (ofReal μ f) = 0 := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLpL (ofReal μ f),
    Complex.ofRealCLM.coeFn_compLpL f, Lp.coeFn_zero ℝ 2 μ] with a ha hb hz
  change (Complex.imCLM.compLpL 2 μ (Complex.ofRealCLM.compLpL 2 μ f)) a = (0 : Lp ℝ 2 μ) a
  dsimp only [realPart, imaginaryPart, ofReal] at *
  rw [ha, hb, hz]
  rfl

/-- Exact reconstruction uses actual pointwise complex arithmetic. -/
theorem reconstruction (f : Lp ℂ 2 μ) :
    ofReal μ (realPart μ f) + Complex.I • ofReal μ (imaginaryPart μ f) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (ofReal μ (realPart μ f))
      (Complex.I • ofReal μ (imaginaryPart μ f)),
    Lp.coeFn_smul Complex.I (ofReal μ (imaginaryPart μ f)),
    Complex.ofRealCLM.coeFn_compLpL (realPart μ f),
    Complex.ofRealCLM.coeFn_compLpL (imaginaryPart μ f),
    Complex.reCLM.coeFn_compLpL f, Complex.imCLM.coeFn_compLpL f] with a hadd hsmul hre him hr hi
  change (ofReal μ (realPart μ f) + Complex.I • ofReal μ (imaginaryPart μ f)) a = f a
  dsimp only [realPart, imaginaryPart, ofReal] at *
  rw [hadd]
  change (ofReal μ (realPart μ f)) a + (Complex.I • ofReal μ (imaginaryPart μ f)) a = f a
  dsimp only [realPart, imaginaryPart, ofReal] at *
  rw [hre, hsmul]
  change ((realPart μ f) a : ℂ) + Complex.I * (ofReal μ (imaginaryPart μ f)) a = f a
  dsimp only [realPart, imaginaryPart, ofReal] at *
  rw [him, hr, hi]
  simpa only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply, mul_comm] using
    Complex.re_add_im (f a)

/-- The genuine two real coordinates determine the complex L2 class. -/
theorem coordinates_injective :
    Function.Injective (fun f : Lp ℂ 2 μ => (realPart μ f, imaginaryPart μ f)) := by
  intro f g h
  have hr : realPart μ f = realPart μ g := congrArg Prod.fst h
  have hi : imaginaryPart μ f = imaginaryPart μ g := congrArg Prod.snd h
  calc
    f = ofReal μ (realPart μ f) + Complex.I • ofReal μ (imaginaryPart μ f) :=
      (reconstruction μ f).symm
    _ = ofReal μ (realPart μ g) + Complex.I • ofReal μ (imaginaryPart μ g) := by rw [hr, hi]
    _ = g := reconstruction μ g

/-- Multiplication by I exchanges actual coordinates with the correct sign. -/
theorem realPart_I_smul (f : Lp ℂ 2 μ) :
    realPart μ (Complex.I • f) = -imaginaryPart μ f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (Complex.I • f),
    Lp.coeFn_smul Complex.I f, Lp.coeFn_neg (imaginaryPart μ f),
    Complex.imCLM.coeFn_compLpL f] with a ha hb hc hd
  change (Complex.reCLM.compLpL 2 μ (Complex.I • f)) a = (-imaginaryPart μ f) a
  dsimp only [realPart, imaginaryPart, ofReal] at *
  rw [ha, hb, hc]
  change (Complex.I * f a).re = -(imaginaryPart μ f) a
  dsimp only [realPart, imaginaryPart, ofReal] at *
  rw [hd]
  change (Complex.I * f a).re = -(f a).im
  simp

/-- Multiplication by I sends real coordinates to imaginary coordinates. -/
theorem imaginaryPart_I_smul (f : Lp ℂ 2 μ) :
    imaginaryPart μ (Complex.I • f) = realPart μ f := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLpL (Complex.I • f),
    Lp.coeFn_smul Complex.I f, Complex.reCLM.coeFn_compLpL f] with a ha hb hc
  change (Complex.imCLM.compLpL 2 μ (Complex.I • f)) a = (realPart μ f) a
  dsimp only [realPart, imaginaryPart, ofReal] at *
  rw [ha, hb, hc]
  change (Complex.I * f a).im = (f a).re
  simp

end NumStability.MeasureTheory.Function.L2ComplexCoordinates
