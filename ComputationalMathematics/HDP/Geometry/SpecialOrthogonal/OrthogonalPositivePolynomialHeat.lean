import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatProperties
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatCompatibility
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalContinuousHeatStrongContinuity

/-!
# Positivity of actual polynomial heat curves

A strictly positive actual smooth real function on compact SO has a positive
uniform lower bound. The genuine finite heat comparison theorem preserves that
bound for every nonnegative time, hence actual polynomial heat remains strictly
positive. Its genuine continuous-function norm continuity also gives positivity
on a two-sided time neighborhood of every positive time slice. All finite
dimensions are retained; no positivity or heat profile is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPositivePolynomialHeat
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialHeatCompatibility OrthogonalFiniteSmoothHeat OrthogonalFiniteHeatProperties
/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen charts of the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

theorem smooth_positive_lower_bound {n : ℕ} (f : SmoothFunctions n) (hf : ∀ A, 0 < f A) :
    ∃ a : ℝ, 0 < a ∧ ∀ A, a ≤ f A := by
  obtain ⟨A, hA, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set (SpecialOrthogonal n)).Nonempty)
    f.contMDiff.continuous.continuousOn
  exact ⟨f A, hf A, fun B => hmin (Set.mem_univ B)⟩

theorem polynomialFlow_uniform_positive_lower_bound {n d : ℕ} (f : polynomialSpace n d)
    (hf : ∀ A, 0 < f.val A) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → ∀ A, a ≤ (polynomialFlow n d t f).val A := by
  obtain ⟨a, ha, hmin⟩ := smooth_positive_lower_bound f.val hf
  refine ⟨a, ha, fun t ht A => ?_⟩
  exact initial_le_exponentialFlow (polynomialSpace n d) (polynomialStable n d) f t ht a hmin A

theorem polynomialFlow_pos {n d : ℕ} (f : polynomialSpace n d)
    (hf : ∀ A, 0 < f.val A) (t : ℝ) (ht : 0 ≤ t) (A : SpecialOrthogonal n) :
    0 < (polynomialFlow n d t f).val A := by
  obtain ⟨a, ha, hbound⟩ := polynomialFlow_uniform_positive_lower_bound f hf
  exact ha.trans_le (hbound t ht A)

theorem polynomialFlow_eventually_pos {n d : ℕ} (f : polynomialSpace n d) (t : ℝ)
    (ht : ∀ A, 0 < (polynomialFlow n d t f).val A) :
    ∀ᶠ s in 𝓝 t, ∀ A, 0 < (polynomialFlow n d s f).val A := by
  obtain ⟨a, ha, hmin⟩ := smooth_positive_lower_bound (polynomialFlow n d t f).val ht
  let F : ℝ → C(SpecialOrthogonal n, ℝ) := fun r =>
    continuousInclusion (polynomialSpace n d) (polynomialFlow n d r f)
  have hc : ContinuousAt F t :=
    (OrthogonalContinuousHeatStrongContinuity.polynomialFlow_continuous n d f).continuousAt
  have hnear : ∀ᶠ s in 𝓝 t, dist (F s) (F t) < a / 2 :=
    hc.tendsto.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hnear] with s hs
  intro A
  have hn : ‖F t - F s‖ < a / 2 := by
    rw [← dist_eq_norm, dist_comm]
    exact hs
  have hp : F t A - F s A ≤ ‖F t - F s‖ := (F t - F s).apply_le_norm A
  have hm : a ≤ F t A := hmin A
  change 0 < F s A
  linarith

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPositivePolynomialHeat
