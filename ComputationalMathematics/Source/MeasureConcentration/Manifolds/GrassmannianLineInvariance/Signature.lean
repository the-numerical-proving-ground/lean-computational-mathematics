import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianLineCanonicalProfile.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.IntrinsicAction

/-!
# Lines in `ℝⁿ` as the sphere modulo antipodes, with explicit distances and invariant law

For `n ≥ 1`, the span map from the unit sphere of `ℝⁿ` onto the Grassmannian `G(n,1)` of
lines is surjective and measurable, induces a bijection from the quotient of the sphere by
`v ~ -v`, and has the antipodal pairs as fibers. The pushforward of the uniform law of the
sphere is a probability on `G(n,1)` invariant under every orthogonal transformation, and it
is the only such probability. A function on the sphere factors uniquely through `G(n,1)`
exactly when it is even. Lipschitz constants are taken relative to explicit real distances,
the chordal distance on the sphere and the operator norm of the difference of orthogonal
projections on `G(n,1)`; pulling back or descending changes them, including optimal ones,
by at most a factor `2`. `G(1,1)` is a single point. Concentration is expressed by the
square-exponential moment `E exp((F - E F)²/b²) ≤ 2` (with `F = E F` almost surely when
`b = 0`), and concentration with constant `C` on `G(n,1)` implies concentration with
constant `2C` for even Lipschitz functions on the sphere.
-/

noncomputable section

open MeasureTheory
open NumStability.HDP.RealSubspace
open NumStability.EuclideanProjection
open NumStability.HDP.Contract.GrassmannianLineCanonicalProfile (UnitSphere opposite lineOf)
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract.GrassmannianLineInvariance

/-- The Borel σ-algebra of the projection metric on the Grassmannian of lines. -/
local instance (n : ℕ) : MeasurableSpace (Grassmannian n 1) := grassmannBorel n 1

/-- Invariance of a measure on `G(n,1)` under every orthogonal transformation. -/
def IsInvariant (n : ℕ) (μ : Measure (Grassmannian n 1)) : Prop :=
  ∀ Q : NumStability.RealOrthogonalGroup n, μ.map (CanonicalLaw.rotateGrassmannian n 1 Q) = μ

/-- The law of a uniform random line: the pushforward of the uniform law of the sphere under
the span map. -/
def lineLaw (n : ℕ) : Measure (Grassmannian n 1) :=
  (NumStability.HDP.Metric.Sphere.unitArea n).map (lineOf n)

/-- The nonnegative Lipschitz constants of `f` relative to a real-valued distance `d`. -/
def admissible {α : Type*} (d : α → α → ℝ) (f : α → ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ x y, |f x - f y| ≤ c * d x y}

/-- Chordal distance on the Euclidean unit sphere. -/
def chordDistance {n : ℕ} (v w : UnitSphere n) : ℝ := ‖v.val - w.val‖

/-- The operator norm of the difference of the orthogonal projections. -/
def lineDistance {n : ℕ} (E F : Grassmannian n 1) : ℝ := projectionDistance n E.val F.val

/-- Square-exponential concentration at scale `b`: `f` is integrable, and the centered
function vanishes almost surely if `b = 0`, while `E exp((f - E f)²/b²) ≤ 2` if `b > 0`. -/
def CenteredBound {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (b : ℝ) : Prop :=
  Integrable f μ ∧
    let Z := fun x => f x - ∫ y, f y ∂μ
    (b = 0 → Z =ᵐ[μ] (fun _ => 0)) ∧
    (0 < b →
      Integrable (fun x => Real.exp (Z x ^ 2 / b ^ 2)) μ ∧
        (∫ x, Real.exp (Z x ^ 2 / b ^ 2) ∂μ) ≤ 2)

/-- The antipodal quotient of the sphere onto `G(n,1)`, the invariance and uniqueness of the
law of a uniform random line, unique descent of even functions, and the factor-two
Lipschitz transfers. -/
def Geometry : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ v : UnitSphere n, (lineOf n v).val = ℝ ∙ v.val) ∧
    Function.Surjective (lineOf n) ∧
    (∃ e : Quotient (Setoid.ker (lineOf n)) ≃ Grassmannian n 1,
      ∀ v : UnitSphere n, e (Quotient.mk _ v) = lineOf n v) ∧
    (∀ v w : UnitSphere n, lineOf n v = lineOf n w ↔ v = w ∨ v = opposite w) ∧
    Measurable (lineOf n) ∧
    IsProbabilityMeasure (lineLaw n) ∧ IsInvariant n (lineLaw n) ∧
    (∀ μ : Measure (Grassmannian n 1), IsProbabilityMeasure μ → IsInvariant n μ → μ = lineLaw n) ∧
    (∀ f : UnitSphere n → ℝ,
      (∃! F : Grassmannian n 1 → ℝ, ∀ v, F (lineOf n v) = f v) ↔
        ∀ v, f (opposite v) = f v) ∧
    (∀ (c : ℝ) (F : Grassmannian n 1 → ℝ), c ∈ admissible lineDistance F →
      2 * c ∈ admissible chordDistance (fun v => F (lineOf n v)) ∧
        ∀ v, F (lineOf n (opposite v)) = F (lineOf n v)) ∧
    (∀ (c : ℝ) (f : UnitSphere n → ℝ), c ∈ admissible chordDistance f →
      (∀ v, f (opposite v) = f v) →
      ∃ F : Grassmannian n 1 → ℝ, (∀ v, F (lineOf n v) = f v) ∧
        2 * c ∈ admissible lineDistance F) ∧
    (∀ F : Grassmannian n 1 → ℝ, (admissible lineDistance F).Nonempty →
      (admissible chordDistance (fun v => F (lineOf n v))).Nonempty ∧
        sInf (admissible chordDistance (fun v => F (lineOf n v))) ≤
          2 * sInf (admissible lineDistance F)) ∧
    (∀ f : UnitSphere n → ℝ, (admissible chordDistance f).Nonempty →
      (∀ v, f (opposite v) = f v) →
      ∃ F : Grassmannian n 1 → ℝ, (∀ v, F (lineOf n v) = f v) ∧
        (admissible lineDistance F).Nonempty ∧
          sInf (admissible lineDistance F) ≤ 2 * sInf (admissible chordDistance f))

/-- Concentration with constant `C` on `G(n,1)` under the invariant law, at scale
`C ‖F‖_Lip / √n`. -/
def GrassmannProfile (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ F : Grassmannian n 1 → ℝ, (admissible lineDistance F).Nonempty →
    CenteredBound (lineLaw n) F (C * sInf (admissible lineDistance F) / Real.sqrt n)

/-- Concentration with constant `C` for even Lipschitz functions on the unit sphere under
its uniform law, at scale `C ‖f‖_Lip / √n`. -/
def EvenSphereProfile (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ f : UnitSphere n → ℝ, (admissible chordDistance f).Nonempty →
    (∀ v, f (opposite v) = f v) →
    CenteredBound (NumStability.HDP.Metric.Sphere.unitArea n) f
      (C * sInf (admissible chordDistance f) / Real.sqrt n)

/-- The quotient geometry, the one-point case `G(1,1)`, and the transfer of concentration from
`G(n,1)` with constant `C` to even functions on the sphere with constant `2C`. -/
def Statement : Prop :=
  Geometry ∧ (∀ E F : Grassmannian 1 1, E = F) ∧
    ∀ C : ℝ, 0 < C → GrassmannProfile C → EvenSphereProfile (2 * C)

end NumStability.HDP.Contract.GrassmannianLineInvariance
