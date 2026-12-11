import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalQuotientHaar
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic

/-!
# The Grassmannian as a quotient of `SO(n)` by a block-diagonal subgroup

For `n ≥ 1` and `m ≤ n`, let `H` be the subgroup of `SO(n)` of matrices with no entries
between the first `m` coordinates and the remaining ones, whose two diagonal blocks are
orthogonal with product of determinants one. The orbit map sending `A` to the span of the
first `m` columns of `A` induces a homeomorphism `SO(n)/H ≃ G(n,m)` from the coset space
with its quotient topology; the pulled-back projection metric induces that topology. The
orbit map is measurable, 2-Lipschitz from the Frobenius distance to the projection distance,
and pushes the Haar probability of `SO(n)` to the canonical law of `G(n,m)`; the image of
the Haar probability on the coset space corresponds to the canonical law, also for every
random coset. At the endpoint ranks `m = 0` and `m = n`, `H` is all of `SO(n)`, `G(n,m)` is a
point and the quotient law is a point mass, so Lipschitz functions of a random subspace are
almost surely equal to their mean. Finally, square-exponential concentration with constant
`C` on `SO(n)` under its Haar probability implies square-exponential concentration with
constant `2C` on `G(n,m)` for every random subspace with the canonical law.
-/

noncomputable section
universe u
open MeasureTheory
open NumStability.EuclideanProjection
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
open NumStability.HDP.RealSubspace
open NumStability.HDP.Metric.LipschitzConstants
open scoped BigOperators

namespace NumStability.HDP.Contract.GrassmannianBlockStabilizerQuotient

/-- The Frobenius metric on `SO(n)`. -/
local instance soMetric (n : ℕ) : MetricSpace (SpecialOrthogonal n) := frobeniusMetric n
/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance soMeasurable (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
/-- The projection metric on the Grassmannian. -/
local instance grassMetric (n m : ℕ) : MetricSpace (Grassmannian n m) :=
  ProjectionMetric.grassmannMetric n m
/-- The Borel σ-algebra of the projection metric on the Grassmannian. -/
local instance grassMeasurable (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

/-- The Borel σ-algebra of the quotient topology on the cosets of a subgroup of `SO(n)`. -/
local instance cosetMeasurable (n : ℕ) (H : Subgroup (SpecialOrthogonal n)) :
    MeasurableSpace (SpecialOrthogonal n ⧸ H) := borel _

/-- There are two orthogonal diagonal blocks with determinant product one,
and every entry between the two blocks vanishes. -/
def BlockConditions (n m : ℕ) (hmn : m ≤ n) (A : SpecialOrthogonal n) : Prop :=
  let I := firstCoordinates n m hmn
  let P : Fin n → Prop := fun i => i ∈ I
  (∀ i j, ¬ (P i ↔ P j) → A.val i j = 0) ∧
    (Matrix.toBlock A.val P P ∈ Matrix.orthogonalGroup {i : Fin n // P i} ℝ) ∧
    (Matrix.toBlock A.val (fun i => ¬ P i) (fun i => ¬ P i) ∈
      Matrix.orthogonalGroup {i : Fin n // ¬ P i} ℝ) ∧
    (Matrix.toSquareBlockProp A.val P).det *
      (Matrix.toSquareBlockProp A.val (fun i => ¬ P i)).det = 1

/-- The span of the first m columns, interpreted as vectors in Euclidean n-space. -/
def orbitSpan (n m : ℕ) (hmn : m ≤ n) (A : SpecialOrthogonal n) : Subspace n :=
  Submodule.span ℝ (Set.range fun j : Fin m =>
    (WithLp.toLp 2 (fun i : Fin n => A.val i (Fin.castLE hmn j)) :
      EuclideanSpace ℝ (Fin n)))

/-- The metric on the quotient is the projection metric pulled back through
the given orbit homeomorphism. -/
@[instance_reducible]
def cosetMetric {n m : ℕ} {H : Subgroup (SpecialOrthogonal n)}
    (e : (SpecialOrthogonal n ⧸ H) ≃ₜ Grassmannian n m) :
    MetricSpace (SpecialOrthogonal n ⧸ H) :=
  MetricSpace.induced e e.injective (ProjectionMetric.grassmannMetric n m)

/-- For every `n ≥ 1` and `m ≤ n`: a subgroup `H` characterized by `BlockConditions` and a
homeomorphism `SO(n)/H ≃ G(n,m)` whose orbit map is the column span `orbitSpan`; the orbit
map is surjective with the cosets of `H` as fibers; the pulled-back metric induces the
quotient topology and is the projection distance; the orbit map is measurable, pushes the
Haar probability to the canonical law and is 2-Lipschitz; the quotient Haar probability
corresponds to the canonical law, on every set and for every random coset; and at the
endpoint ranks `H` is all of `SO(n)`, `G(n,m)` is a point and the quotient law is a point
mass. -/
def Geometry : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (hmn : m ≤ n),
    ∃ H : Subgroup (SpecialOrthogonal n),
      (∀ A : SpecialOrthogonal n, A ∈ H ↔ BlockConditions n m hmn A) ∧
      ∃ e : (SpecialOrthogonal n ⧸ H) ≃ₜ Grassmannian n m,
        let orbit := fun A : SpecialOrthogonal n => e (QuotientGroup.mk A)
        let μQ := (probabilityHaar n).map (QuotientGroup.mk :
          SpecialOrthogonal n → SpecialOrthogonal n ⧸ H)
        let d := cosetMetric e
        (∀ A, (orbit A).val = orbitSpan n m hmn A) ∧
        Function.Surjective orbit ∧
        (∀ A B, orbit A = orbit B ↔ A⁻¹ * B ∈ H) ∧
        d.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace (SpecialOrthogonal n ⧸ H)) ∧
        (∀ x y, @dist _ d.toDist x y = projectionDistance n (e x).val (e y).val) ∧
        Measurable orbit ∧
        (probabilityHaar n).map orbit = CanonicalLaw.intrinsicLaw n m hmn ∧
        (∀ A B, projectionDistance n (orbit A).val (orbit B).val ≤
          2 * frobeniusDistance n A B) ∧
        IsProbabilityMeasure μQ ∧ μQ.map e = CanonicalLaw.intrinsicLaw n m hmn ∧
        (∀ B : Set (Grassmannian n m), μQ (e ⁻¹' B) = CanonicalLaw.intrinsicLaw n m hmn B) ∧
        (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
          (Y : Ω → SpecialOrthogonal n ⧸ H),
          (AEMeasurable Y P ∧ Measure.map Y P = μQ) ↔
            (AEMeasurable (fun ω => e (Y ω)) P ∧
              Measure.map (fun ω => e (Y ω)) P = CanonicalLaw.intrinsicLaw n m hmn)) ∧
        ((m = 0 ∨ m = n) →
          H = ⊤ ∧ (∀ E F : Grassmannian n m, E = F) ∧
            μQ = Measure.dirac (QuotientGroup.mk (1 : SpecialOrthogonal n)))

/-- A finite square-exponential bound at a given scale. For scale zero
the centered variable vanishes almost surely. -/
def SquareBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ)
    (b : ℝ) : Prop :=
  (b = 0 → Z =ᵐ[P] (fun _ => 0)) ∧
  (0 < b →
    Integrable (fun ω => Real.exp (Z ω ^ 2 / b ^ 2)) P ∧
    (∫ ω, Real.exp (Z ω ^ 2 / b ^ 2) ∂P) ≤ 2)

/-- Square-exponential concentration with constant `C` on `SO(n)` under its Haar probability,
at scale `C ‖g‖_Lip / √n`. -/
def SOProfile (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ g : SpecialOrthogonal n → ℝ,
    (nonnegativeAdmissible g).Nonempty →
      let P := probabilityHaar n
      Integrable g P ∧
        SquareBound P (fun A => g A - ∫ B, g B ∂P)
          (C * sInf (nonnegativeAdmissible g) / Real.sqrt n)

/-- Square-exponential concentration with constant `C` on `G(n,m)` for every random subspace
with the canonical law, at scale `C ‖f‖_Lip / √n`. -/
def GrassmannProfile (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (hmn : m ≤ n),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : Ω → Grassmannian n m), Measurable E →
      Measure.map E P = CanonicalLaw.intrinsicLaw n m hmn →
      ∀ f : Grassmannian n m → ℝ, (nonnegativeAdmissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (E ω)
        Integrable Y P ∧ SquareBound P (fun ω => Y ω - ∫ z, Y z ∂P)
          (C * sInf (nonnegativeAdmissible f) / Real.sqrt n)

/-- At the endpoint ranks `m = 0` and `m = n`, every Lipschitz function of a random subspace
with the canonical law is integrable and almost surely equal to its mean. -/
def EndpointScaleZero : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (hmn : m ≤ n), m = 0 ∨ m = n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : Ω → Grassmannian n m), Measurable E →
      Measure.map E P = CanonicalLaw.intrinsicLaw n m hmn →
      ∀ f : Grassmannian n m → ℝ, (nonnegativeAdmissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (E ω)
        Integrable Y P ∧ (fun ω => Y ω - ∫ z, Y z ∂P) =ᵐ[P] (fun _ => 0)

/-- The quotient geometry and the endpoint cases, which are unconditional, and the transfer of
concentration from `SO(n)` with constant `C` to `G(n,m)` with constant `2C`. -/
def Statement : Prop :=
  Geometry.{u} ∧ EndpointScaleZero.{u} ∧
    ∀ C : ℝ, 0 < C → SOProfile C → GrassmannProfile.{u} (2 * C)

end NumStability.HDP.Contract.GrassmannianBlockStabilizerQuotient
