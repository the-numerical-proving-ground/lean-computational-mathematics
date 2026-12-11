import ComputationalMathematics.HDP.Geometry.Grassmannian.CanonicalProbability
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionMetric
import ComputationalMathematics.HDP.Metric.Sphere.Defs
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic

/-!
# Lines in `ℝⁿ` as the sphere modulo antipodes, on the canonical probability spaces

For `n ≥ 1`, the map `v ↦ span{v}` from the unit sphere of `ℝⁿ` to the Grassmannian `G(n,1)`
of lines identifies `G(n,1)` with the quotient of the sphere by `v ~ -v`: it is surjective
and measurable, its fibers are the antipodal pairs, and it pushes the uniform law of the
sphere to the canonical law of `G(n,1)`. A function on the sphere factors uniquely through
`G(n,1)` exactly when it is even, and pulling back or descending changes Lipschitz constants
(chordal distance on the sphere, projection distance on `G(n,1)`), including optimal ones, by
at most a factor `2`. `G(1,1)` is a single point. Finally, concentration with constant `C`
for Lipschitz functions on `G(n,1)`, at scale `C ‖F‖_Lip / √n`, implies concentration with
constant `2C` for even Lipschitz functions on the sphere. The concentration bounds are stated
on the canonical probability spaces themselves.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract.GrassmannianLineCanonicalProfile

open NumStability.HDP.RealSubspace
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- The unit sphere of `ℝⁿ`, as a subtype. -/
abbrev UnitSphere (n : ℕ) := {v : Euclidean n // ‖v‖ = 1}

/-- Negation on the Euclidean unit sphere. -/
def opposite {n : ℕ} (v : UnitSphere n) : UnitSphere n :=
  ⟨-v.val, by simpa only [norm_neg] using v.property⟩

/-- The line spanned by a unit vector. -/
def lineOf (n : ℕ) (v : UnitSphere n) : Grassmannian n 1 :=
  ⟨ℝ ∙ v.val, finrank_span_singleton (by
    intro h
    simpa [h] using v.property)⟩

/-- The projection metric on the Grassmannian of lines. -/
local instance (n : ℕ) : MetricSpace (Grassmannian n 1) :=
  ProjectionMetric.grassmannMetric n 1

/-- The Borel σ-algebra of the projection metric on the Grassmannian of lines. -/
local instance (n : ℕ) : MeasurableSpace (Grassmannian n 1) :=
  grassmannBorel n 1

/-- Concentration with constant `C` on `G(n,1)` under its canonical law: every Lipschitz `F`
is integrable and `‖F - E F‖_{ψ₂} ≤ C ‖F‖_Lip / √n`. -/
def GrassmannProfile (C : ℝ) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n), ∀ F : Grassmannian n 1 → ℝ,
    (nonnegativeAdmissible F).Nonempty →
    let P := CanonicalLaw.intrinsicLaw n 1 (Nat.succ_le_of_lt hn)
    Integrable F P ∧ PsiTwoNorm P (fun E => F E - ∫ V, F V ∂P) ≤
      ENNReal.ofReal (C * sInf (nonnegativeAdmissible F) / Real.sqrt n)

/-- Concentration with constant `C` for even Lipschitz functions on the unit sphere under its
uniform law (normalized surface area), at scale `C ‖f‖_Lip / √n`. -/
def EvenSphereProfile (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ f : UnitSphere n → ℝ,
    (nonnegativeAdmissible f).Nonempty → (∀ v, f (opposite v) = f v) →
    let P := NumStability.HDP.Metric.Sphere.unitArea n
    Integrable f P ∧ PsiTwoNorm P (fun v => f v - ∫ w, f w ∂P) ≤
      ENNReal.ofReal (C * sInf (nonnegativeAdmissible f) / Real.sqrt n)

/-- The antipodal quotient description of `G(n,1)` and of its law, unique descent of even
functions, the factor-two Lipschitz transfers, the one-point case `G(1,1)`, and the transfer
of concentration from `G(n,1)` with constant `C` to even functions on the sphere with
constant `2C`. -/
def Statement : Prop :=
  (∀ (n : ℕ) (hn : 0 < n),
    (∀ v : UnitSphere n, (lineOf n v).val = ℝ ∙ v.val) ∧
    Function.Surjective (lineOf n) ∧
    (∃ e : Quotient (Setoid.ker (lineOf n)) ≃ Grassmannian n 1,
      ∀ v : UnitSphere n, e (Quotient.mk _ v) = lineOf n v) ∧
    (∀ v w : UnitSphere n, lineOf n v = lineOf n w ↔ v = w ∨ v = opposite w) ∧
    Measurable (lineOf n) ∧
    (NumStability.HDP.Metric.Sphere.unitArea n).map (lineOf n) =
      CanonicalLaw.intrinsicLaw n 1 (Nat.succ_le_of_lt hn) ∧
    (∀ f : UnitSphere n → ℝ,
      (∃! F : Grassmannian n 1 → ℝ, ∀ v, F (lineOf n v) = f v) ↔
        ∀ v, f (opposite v) = f v) ∧
    (∀ (L : ℝ≥0) (F : Grassmannian n 1 → ℝ), LipschitzWith L F →
      LipschitzWith (2 * L) (fun v => F (lineOf n v)) ∧
        ∀ v, F (lineOf n (opposite v)) = F (lineOf n v)) ∧
    (∀ (L : ℝ≥0) (f : UnitSphere n → ℝ), LipschitzWith L f →
      (∀ v, f (opposite v) = f v) →
      ∃ F : Grassmannian n 1 → ℝ,
        (∀ v, F (lineOf n v) = f v) ∧ LipschitzWith (2 * L) F) ∧
    (∀ F : Grassmannian n 1 → ℝ, (nonnegativeAdmissible F).Nonempty →
      (nonnegativeAdmissible (fun v => F (lineOf n v))).Nonempty ∧
        sInf (nonnegativeAdmissible (fun v => F (lineOf n v))) ≤
          2 * sInf (nonnegativeAdmissible F)) ∧
    (∀ f : UnitSphere n → ℝ, (nonnegativeAdmissible f).Nonempty →
      (∀ v, f (opposite v) = f v) →
      ∃ F : Grassmannian n 1 → ℝ, (∀ v, F (lineOf n v) = f v) ∧
        (nonnegativeAdmissible F).Nonempty ∧
          sInf (nonnegativeAdmissible F) ≤ 2 * sInf (nonnegativeAdmissible f))) ∧
    (∀ E F : Grassmannian 1 1, E = F) ∧
    ∀ C : ℝ, 0 < C → GrassmannProfile C → EvenSphereProfile (2 * C)

end NumStability.HDP.Contract.GrassmannianLineCanonicalProfile
