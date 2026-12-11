import ComputationalMathematics.HDP.Geometry.Grassmannian.RankOneSphereLaw
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Probability.HasLaw

/-!
# Lines in `ℝⁿ` as the sphere modulo antipodes, for arbitrary random variables

For every `n ≥ 1` (including `n = 1`), the span map `toLine` from the unit sphere of `ℝⁿ`,
with its chordal metric, onto the Grassmannian `G(n,1)` of lines is surjective and
measurable, its fibers are the antipodal pairs, and it pushes the uniform law of the sphere
to the canonical law of `G(n,1)`. A function on the sphere factors uniquely through `G(n,1)`
exactly when it is even, and pulling back or descending changes Lipschitz constants,
including optimal ones, by at most a factor `2`. These facts are unconditional. The last
clause is an implication: concentration with constant `C` for every random line with the
canonical law implies concentration with constant `2C` for even Lipschitz functions of every
random point with the uniform law of the sphere.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace NumStability.HDP.Contract.GrassmannianLineAntipodalQuotient
open NumStability.HDP.RealSubspace
open NumStability.HDP.RealSubspace.RankOneProjective
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
/-- The projection metric on the Grassmannian of lines. -/
local instance grassMetric (n : ℕ) : MetricSpace (Grassmannian n 1) :=
  ProjectionMetric.grassmannMetric n 1
/-- The Borel σ-algebra of the projection metric on the Grassmannian of lines. -/
local instance grassMeasurable (n : ℕ) : MeasurableSpace (Grassmannian n 1) :=
  grassmannBorel n 1

/-- Concentration with constant `C` on `G(n,1)`: for every random line `X` with the canonical
law and every Lipschitz `F`, `F(X)` is integrable and
`‖F(X) - E F(X)‖_{ψ₂} ≤ C ‖F‖_Lip / √n`. -/
def GrassmannProfile (C : ℝ) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Grassmannian n 1), Measurable X →
      HasLaw X (CanonicalLaw.intrinsicLaw n 1 (Nat.succ_le_of_lt hn)) P →
      ∀ F : Grassmannian n 1 → ℝ, (nonnegativeAdmissible F).Nonempty →
        let Z : Ω → ℝ := fun ω => F (X ω)
        Integrable Z P ∧ PsiTwoNorm P (fun ω => Z ω - ∫ z, Z z ∂P) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible F) / Real.sqrt n)

/-- Concentration with constant `C` for even Lipschitz functions of every random point with
the uniform law of the unit sphere, at scale `C ‖f‖_Lip / √n`. -/
def EvenSphereProfile (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → UnitSphere n), Measurable X →
      HasLaw X (NumStability.HDP.Metric.Sphere.unitArea n) P →
      ∀ f : UnitSphere n → ℝ, (nonnegativeAdmissible f).Nonempty →
        (∀ v, f (antipode v) = f v) →
        let Z : Ω → ℝ := fun ω => f (X ω)
        Integrable Z P ∧ PsiTwoNorm P (fun ω => Z ω - ∫ z, Z z ∂P) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible f) / Real.sqrt n)

/-- The antipodal quotient geometry and law of `G(n,1)`, unique descent of even functions, the
factor-two Lipschitz transfers, and the implication from concentration with constant `C` on
`G(n,1)` to concentration with constant `2C` for even functions on the sphere. -/
def Statement : Prop :=
  (∀ (n : ℕ) (hn : 0 < n),
    (∀ v : UnitSphere n, (toLine n v).val = ℝ ∙ v.val) ∧
    Function.Surjective (toLine n) ∧
    (∀ v w : UnitSphere n, toLine n v = toLine n w ↔ v = w ∨ v = antipode w) ∧
    Measurable (toLine n) ∧
    (NumStability.HDP.Metric.Sphere.unitArea n).map (toLine n) =
      CanonicalLaw.intrinsicLaw n 1 (Nat.succ_le_of_lt hn) ∧
    (∀ f : UnitSphere n → ℝ,
      (∃! F : Grassmannian n 1 → ℝ, ∀ v, F (toLine n v) = f v) ↔
        ∀ v, f (antipode v) = f v) ∧
    (∀ (L : ℝ≥0) (F : Grassmannian n 1 → ℝ), LipschitzWith L F →
      LipschitzWith (2 * L) (fun v => F (toLine n v)) ∧
        ∀ v, F (toLine n (antipode v)) = F (toLine n v)) ∧
    (∀ (L : ℝ≥0) (f : UnitSphere n → ℝ), LipschitzWith L f →
      (∀ v, f (antipode v) = f v) →
      ∃ F : Grassmannian n 1 → ℝ,
        (∀ v, F (toLine n v) = f v) ∧ LipschitzWith (2 * L) F) ∧
    (∀ F : Grassmannian n 1 → ℝ, (nonnegativeAdmissible F).Nonempty →
      (nonnegativeAdmissible (fun v => F (toLine n v))).Nonempty ∧
        sInf (nonnegativeAdmissible (fun v => F (toLine n v))) ≤
          2 * sInf (nonnegativeAdmissible F)) ∧
    (∀ f : UnitSphere n → ℝ, (nonnegativeAdmissible f).Nonempty →
      (∀ v, f (antipode v) = f v) →
      ∃ F : Grassmannian n 1 → ℝ, (∀ v, F (toLine n v) = f v) ∧
        (nonnegativeAdmissible F).Nonempty ∧
          sInf (nonnegativeAdmissible F) ≤ 2 * sInf (nonnegativeAdmissible f))) ∧
    ∀ C : ℝ, 0 < C → GrassmannProfile.{u} C → EvenSphereProfile.{u} (2 * C)
end NumStability.HDP.Contract.GrassmannianLineAntipodalQuotient
