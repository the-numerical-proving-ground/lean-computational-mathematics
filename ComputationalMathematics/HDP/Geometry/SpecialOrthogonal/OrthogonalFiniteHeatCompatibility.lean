import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteSmoothHeat
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatComparison

/-!
# Compatibility of finite-dimensional canonical frame flows

The difference of two jointly continuous smooth-function evolution families
solves the same actual linear equation. Maximum comparison with initial upper
bound zero in both orders gives equality at nonnegative times.

Consequently, the actual finite-space power-series flows on any two finite
stable smooth-function subspaces agree when their underlying initial smooth
functions agree. The equalities hold as smooth functions, pointwise, and in
their actual continuous-function inclusions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatCompatibility
open OrthogonalLinearization OrthogonalFixedSkew Frobenius
  OrthogonalFrameScalarCalculus OrthogonalFiniteSmoothHeat
/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen charted-space structure on the special orthogonal group, modelled on
skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- The existing actual generator is linear on genuine smooth functions. -/
theorem specialFrameSumSquares_sub {n : ℕ} (f g : Smooth n) :
    specialFrameSumSquares (f - g) = specialFrameSumSquares f - specialFrameSumSquares g := by
  simpa only [generator_apply] using (generator n).map_sub f g

/-- The difference solves the actual scalar evolution equation by genuine derivative subtraction. -/
theorem solution_sub_hasDerivAt {n : ℕ} (u v : ℝ → Smooth n) (t : ℝ)
    (hu : ∀ A, HasDerivAt (fun r => u r A) (specialFrameSumSquares (u t) A) t)
    (hv : ∀ A, HasDerivAt (fun r => v r A) (specialFrameSumSquares (v t) A) t)
    (A : SpecialOrthogonal n) :
    HasDerivAt (fun r => (u r - v r) A) (specialFrameSumSquares (u t - v t) A) t := by
  simpa only [specialFrameSumSquares_sub, ContMDiffMap.coe_sub, Pi.sub_apply] using! (hu A).sub (hv A)

/-- Actual comparison gives uniqueness of genuine jointly continuous smooth-function solutions. -/
theorem solution_eq_of_initial_eq {n : ℕ} (u v : ℝ → Smooth n)
    (hu : Continuous (fun p : ℝ × SpecialOrthogonal n => u p.1 p.2))
    (hv : Continuous (fun p : ℝ × SpecialOrthogonal n => v p.1 p.2))
    (T : ℝ) (hT : 0 ≤ T)
    (hsolu : ∀ t ∈ Icc 0 T, ∀ A, HasDerivAt (fun r => u r A) (specialFrameSumSquares (u t) A) t)
    (hsolv : ∀ t ∈ Icc 0 T, ∀ A, HasDerivAt (fun r => v r A) (specialFrameSumSquares (v t) A) t)
    (hinit : u 0 = v 0) : u T = v T := by
  have huv : Continuous (fun p : ℝ × SpecialOrthogonal n => (u p.1 - v p.1) p.2) := by
    simpa only [ContMDiffMap.coe_sub, Pi.sub_apply] using! hu.sub hv
  have hvu : Continuous (fun p : ℝ × SpecialOrthogonal n => (v p.1 - u p.1) p.2) := by
    simpa only [ContMDiffMap.coe_sub, Pi.sub_apply] using! hv.sub hu
  have hduv : ∀ t ∈ Icc 0 T, ∀ A, HasDerivAt (fun r => (u r - v r) A)
      (specialFrameSumSquares (u t - v t) A) t := by
    intro t ht A
    exact solution_sub_hasDerivAt u v t (hsolu t ht) (hsolv t ht) A
  have hdvu : ∀ t ∈ Icc 0 T, ∀ A, HasDerivAt (fun r => (v r - u r) A)
      (specialFrameSumSquares (v t - u t) A) t := by
    intro t ht A
    exact solution_sub_hasDerivAt v u t (hsolv t ht) (hsolu t ht) A
  apply ContMDiffMap.ext
  intro A
  have hiuv : ∀ B : SpecialOrthogonal n, (u 0 - v 0) B ≤ (0 : ℝ) := by
    intro B
    have hh := congrArg (fun f : Smooth n => f B) hinit
    change u 0 B - v 0 B ≤ 0
    linarith
  have hivu : ∀ B : SpecialOrthogonal n, (v 0 - u 0) B ≤ (0 : ℝ) := by
    intro B
    have hh := congrArg (fun f : Smooth n => f B) hinit
    change v 0 B - u 0 B ≤ 0
    linarith
  have h₁ := OrthogonalFiniteHeatComparison.solution_le_initial
    (fun r => u r - v r) huv T hT hduv 0 hiuv A
  have h₂ := OrthogonalFiniteHeatComparison.solution_le_initial
    (fun r => v r - u r) hvu T hT hdvu 0 hivu A
  change u T A - v T A ≤ 0 at h₁
  change v T A - u T A ≤ 0 at h₂
  linarith

/-- Any two actual finite stable-space exponentials agree as actual smooth functions
when the underlying initial smooth functions agree. -/
theorem exponentialFlow_eq_of_initial_eq {n : ℕ}
    (E F : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hE : ∀ f ∈ E, specialFrameSumSquares f ∈ E)
    (hF : ∀ f ∈ F, specialFrameSumSquares f ∈ F)
    (e : E) (f : F) (hinit : e.val = f.val) (t : ℝ) (ht : 0 ≤ t) :
    (exponentialFlow E hE t e).val = (exponentialFlow F hF t f).val := by
  apply solution_eq_of_initial_eq
    (fun r => (exponentialFlow E hE r e).val)
    (fun r => (exponentialFlow F hF r f).val)
    (exponentialFlow_jointContinuous E hE e) (exponentialFlow_jointContinuous F hF f) t ht
  · intro s hs A
    exact exponentialFlow_scalar_hasDerivAt E hE e s A
  · intro s hs A
    exact exponentialFlow_scalar_hasDerivAt F hF f s A
  · simpa only [exponentialFlow_zero] using hinit

/-- Pointwise compatibility of the same actual finite flows. -/
theorem exponentialFlow_pointwise_eq_of_initial_eq {n : ℕ}
    (E F : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hE : ∀ f ∈ E, specialFrameSumSquares f ∈ E)
    (hF : ∀ f ∈ F, specialFrameSumSquares f ∈ F)
    (e : E) (f : F) (hinit : e.val = f.val) (t : ℝ) (ht : 0 ≤ t)
    (A : SpecialOrthogonal n) :
    (exponentialFlow E hE t e).val A = (exponentialFlow F hF t f).val A :=
  congrArg (fun q : Smooth n => q A) (exponentialFlow_eq_of_initial_eq E F hE hF e f hinit t ht)

/-- The actual continuous-function inclusions of compatible finite flows agree. -/
theorem continuousInclusion_exponentialFlow_eq {n : ℕ}
    (E F : Submodule ℝ (Smooth n)) [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hE : ∀ f ∈ E, specialFrameSumSquares f ∈ E)
    (hF : ∀ f ∈ F, specialFrameSumSquares f ∈ F)
    (e : E) (f : F) (hinit : e.val = f.val) (t : ℝ) (ht : 0 ≤ t) :
    continuousInclusion E (exponentialFlow E hE t e) =
      continuousInclusion F (exponentialFlow F hF t f) := by
  apply ContinuousMap.ext
  intro A
  exact exponentialFlow_pointwise_eq_of_initial_eq E F hE hF e f hinit t ht A

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatCompatibility
