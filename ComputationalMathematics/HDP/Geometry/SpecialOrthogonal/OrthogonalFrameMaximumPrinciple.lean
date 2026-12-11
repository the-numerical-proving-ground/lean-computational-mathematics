import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarIntegrationByParts
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Maximum principle for the canonical invariant-frame sum of squares

The genuine exponential orbits identify second real derivatives with repeated
canonical scalar derivatives. A necessary second-derivative condition follows
from the second-derivative test and local constancy at simultaneous local
maxima and minima.

Summing the resulting inequalities over the existing normalized basis proves
that the actual frame sum of squares is nonpositive at a local or global
maximum, in every natural dimension, including an empty basis.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameMaximumPrinciple
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalFrameScalarCalculus
  OrthogonalHaarIntegrationByParts Frobenius

/-- A necessary second-derivative condition at a local maximum. Positivity of
the second derivative would give a local minimum as well, hence local constancy. -/
theorem deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra h
  have hpos : 0 < deriv (deriv f) x := lt_of_not_ge h
  have hmin : IsLocalMin f x :=
    isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmax, hmin] with y hymax hymin
    exact le_antisymm hymax hymin
  have hzero : deriv (deriv f) x = 0 := by
    simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
  exact (not_lt_of_ge hzero.le) hpos

/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- Apply the genuine scalar orbit derivative theorem twice. -/
theorem specialOrbit_secondDeriv {n : ℕ} (K : Skew n)
    (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞)
    (A : SpecialOrthogonal n) :
    deriv (deriv (fun t => f (specialOrbit K A t))) 0 =
      specialFrameDeriv K (specialFrameDeriv K f) A := by
  have hfirst : deriv (fun t => f (specialOrbit K A t)) =
      fun t => specialFrameDeriv K f (specialOrbit K A t) :=
    funext fun t => (specialOrbit_scalar_hasDerivAt K f A t).deriv
  rw [hfirst]
  simpa only [specialOrbit_zero] using
    (specialOrbit_scalar_hasDerivAt K (specialFrameDeriv K f) A 0).deriv

/-- Every actual repeated frame derivative is nonpositive at a local maximum. -/
theorem specialFrameDeriv_twice_nonpos_of_isLocalMax {n : ℕ} (K : Skew n)
    (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞)
    (A : SpecialOrthogonal n) (hmax : IsLocalMax f A) :
    specialFrameDeriv K (specialFrameDeriv K f) A ≤ 0 := by
  have hm : IsLocalMax f (specialOrbit K A 0) := by
    simpa only [specialOrbit_zero] using hmax
  have horbit : IsLocalMax (fun t => f (specialOrbit K A t)) 0 :=
    hm.comp_continuous (specialOrbit_contMDiff K A).continuous.continuousAt
  have hreal := deriv_deriv_nonpos_of_isLocalMax horbit
    (specialOrbit_scalar_hasDerivAt K f A 0).continuousAt
  rw [specialOrbit_secondDeriv] at hreal
  exact hreal

/-- Evaluate the existing sum of squares on its actual normalized frame basis. -/
theorem specialFrameSumSquares_apply {n : ℕ}
    (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞)
    (A : SpecialOrthogonal n) :
    specialFrameSumSquares f A =
      ∑ p : SkewOrthonormalBasis.UpperPair n,
        specialFrameDeriv (SkewOrthonormalBasis.basis n p)
          (specialFrameDeriv (SkewOrthonormalBasis.basis n p) f) A := by
  let e : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞ →+* ℝ :=
    ContMDiffMap.evalRingHom A
  change e (∑ p : SkewOrthonormalBasis.UpperPair n,
      specialFrameDeriv (SkewOrthonormalBasis.basis n p)
        (specialFrameDeriv (SkewOrthonormalBasis.basis n p) f)) =
    ∑ p : SkewOrthonormalBasis.UpperPair n,
      e (specialFrameDeriv (SkewOrthonormalBasis.basis n p)
        (specialFrameDeriv (SkewOrthonormalBasis.basis n p) f))
  exact map_sum e _ _

/-- The actual frame sum-of-squares operator satisfies the positive maximum
principle at a local maximum, including empty normalized bases. -/
theorem specialFrameSumSquares_nonpos_of_isLocalMax {n : ℕ}
    (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞)
    (A : SpecialOrthogonal n) (hmax : IsLocalMax f A) :
    specialFrameSumSquares f A ≤ 0 := by
  rw [specialFrameSumSquares_apply]
  exact Finset.sum_nonpos fun p _ =>
    specialFrameDeriv_twice_nonpos_of_isLocalMax (SkewOrthonormalBasis.basis n p) f A hmax

/-- In particular, the actual operator is nonpositive at every global maximum. -/
theorem specialFrameSumSquares_nonpos_of_globalMax {n : ℕ}
    (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞)
    (A : SpecialOrthogonal n) (hmax : ∀ B, f B ≤ f A) :
    specialFrameSumSquares f A ≤ 0 := by
  apply specialFrameSumSquares_nonpos_of_isLocalMax f A
  exact Eventually.of_forall hmax

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameMaximumPrinciple
