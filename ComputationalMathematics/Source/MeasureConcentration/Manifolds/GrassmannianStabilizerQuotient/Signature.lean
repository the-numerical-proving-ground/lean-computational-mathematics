import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalQuotientHaar
import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalProfileTransfer

/-!
# The Grassmannian as a quotient of `SO(n)` by a stabilizer

For `n ≥ 1` and `m ≤ n`, the stabilizer in `SO(n)` of the reference coordinate subspace is the
image of the embedding of the block group `S(O(m) × O(n-m))` (pairs of orthogonal blocks with
product of determinants one). The orbit map onto `G(n,m)` is surjective with the cosets as
fibers; the coset space carries a metric that induces the quotient topology and equals the
projection distance, and the quotient of the Haar probability corresponds to the canonical
law of `G(n,m)`; the orbit map is measurable, 2-Lipschitz from the Frobenius distance and
pushes the Haar probability to the canonical law. At the endpoint ranks `m = 0` and `m = n`
the stabilizer is all of `SO(n)`, `G(n,m)` is a point and the quotient Haar measure is a point
mass, so centered Lipschitz functions have `ψ₂` norm zero. Finally, `ψ₂` concentration with
constant `C` on `SO(n)` implies `ψ₂` concentration with constant `2C` on `G(n,m)` for every
random subspace with the canonical law.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Geometry.SpecialOrthogonal
open NumStability.HDP.RealSubspace
open NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit
open NumStability.HDP.RealSubspace.SpecialOrthogonalStabilizer
open NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks
open NumStability.HDP.RealSubspace.SpecialOrthogonalQuotient
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

namespace NumStability.HDP.Contract.GrassmannianStabilizerQuotient

/-- The Frobenius metric on `SO(n)`. -/
local instance soMetric (n : ℕ) : MetricSpace (Frobenius.SpecialOrthogonal n) :=
  Frobenius.frobeniusMetric n
/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance soMeasurable (n : ℕ) : MeasurableSpace (Frobenius.SpecialOrthogonal n) :=
  Frobenius.frobeniusBorel n
/-- The projection metric on the Grassmannian. -/
local instance grassMetric (n m : ℕ) : MetricSpace (Grassmannian n m) :=
  ProjectionMetric.grassmannMetric n m
/-- The Borel σ-algebra of the projection metric on the Grassmannian. -/
local instance grassMeasurable (n m : ℕ) : MeasurableSpace (Grassmannian n m) :=
  grassmannBorel n m
/-- The Borel σ-algebra of the quotient topology on the cosets of a subgroup of `SO(n)`. -/
local instance blockMeasurable (n : ℕ) (H : Subgroup (Frobenius.SpecialOrthogonal n)) :
    MeasurableSpace (Frobenius.SpecialOrthogonal n ⧸ H) := borel _

/-- `ψ₂` concentration with constant `C` on `SO(n)` under its normalized Haar probability and
the unnormalized Frobenius distance: every Lipschitz `g` is integrable and
`‖g - E g‖_{ψ₂} ≤ C ‖g‖_Lip / √n`, with one `C` for all dimensions. -/
def SOPsiTwoProfile (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ g : Frobenius.SpecialOrthogonal n → ℝ,
    (nonnegativeAdmissible g).Nonempty →
      Integrable g (Frobenius.probabilityHaar n) ∧
      PsiTwoNorm (Frobenius.probabilityHaar n)
        (fun A => g A - ∫ B, g B ∂Frobenius.probabilityHaar n) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible g) / Real.sqrt n)

/-- `ψ₂` concentration with constant `C` on `G(n,m)` for every measurable random subspace with
the canonical law; integrability is part of the conclusion. -/
def GrassmannProfile (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (hmn : m ≤ n),
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : Ω → Grassmannian n m), Measurable E →
      HasLaw E (CanonicalLaw.intrinsicLaw n m hmn) P →
      ∀ f : Grassmannian n m → ℝ, (nonnegativeAdmissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (E ω)
        Integrable Y P ∧
        PsiTwoNorm P (fun ω => Y ω - ∫ z, Y z ∂P) ≤
          ENNReal.ofReal (C * sInf (nonnegativeAdmissible f) / Real.sqrt n)

/-- The quotient geometry for every `n ≥ 1` and `m ≤ n`: the block embedding is injective and
its image is the stabilizer of the reference subspace; the orbit map is surjective with the
cosets of the image as fibers; `FullQuotientJoin` provides the coset homeomorphism given by
the orbit map, a metric on cosets inducing the quotient topology and equal to the projection
distance, the quotient Haar probability, its correspondence with the canonical law on every
set, and the correspondence of laws for every random coset; and the orbit map is
measurable, pushes the Haar probability to the canonical law and is 2-Lipschitz. -/
def Geometry : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (hmn : m ≤ n),
    Function.Injective (CanonicalObjects.embeddingFunction n m hmn) ∧
    CanonicalObjects.image n m hmn = coordinateStabilizer n m hmn ∧
    (∀ A : Frobenius.SpecialOrthogonal n,
      A ∈ coordinateStabilizer n m hmn ↔
        act n m A (reference n m hmn) = reference n m hmn) ∧
    Function.Surjective (fun A => act n m A (reference n m hmn)) ∧
    (∀ A B : Frobenius.SpecialOrthogonal n,
      act n m A (reference n m hmn) = act n m B (reference n m hmn) ↔
        A⁻¹ * B ∈ CanonicalObjects.image n m hmn) ∧
    (∀ A B : Frobenius.SpecialOrthogonal n,
      act n m A (reference n m hmn) = act n m B (reference n m hmn) ↔
        (QuotientGroup.mk A : CanonicalObjects.Cosets n m hmn) = QuotientGroup.mk B) ∧
    FullQuotientJoin.{u} n m hmn (CanonicalObjects.image n m hmn) ∧
    Measurable (fun A : Frobenius.SpecialOrthogonal n =>
      act n m A (reference n m hmn)) ∧
    (Frobenius.probabilityHaar n).map
        (fun A => act n m A (reference n m hmn)) =
      CanonicalLaw.intrinsicLaw n m hmn ∧
    (∀ A B : Frobenius.SpecialOrthogonal n,
      projectionDistance n (act n m A (reference n m hmn)).val
        (act n m B (reference n m hmn)).val ≤
          2 * Frobenius.frobeniusDistance n A B)

/-- At the endpoint ranks `m = 0` and `m = n` the stabilizer is all of `SO(n)`, `G(n,m)` is a
point, and the quotient Haar measure is the point mass at the identity coset. -/
def Endpoints : Prop :=
  ∀ (n : ℕ), 0 < n →
    coordinateStabilizer n 0 (Nat.zero_le n) = ⊤ ∧
    coordinateStabilizer n n le_rfl = ⊤ ∧
    (∀ E F : Grassmannian n 0, E = F) ∧
    (∀ E F : Grassmannian n n, E = F) ∧
    CanonicalObjects.HaarIsDiracAtIdentity n 0 (Nat.zero_le n) ∧
    CanonicalObjects.HaarIsDiracAtIdentity n n le_rfl

/-- At the endpoint ranks, every Lipschitz function of a random subspace with the canonical
law is integrable and its centered version has `ψ₂` norm zero; no positivity of the
Lipschitz constant is needed. -/
def EndpointCenteredScaleZero : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (hmn : m ≤ n), m = 0 ∨ m = n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : Ω → Grassmannian n m), Measurable E →
      HasLaw E (CanonicalLaw.intrinsicLaw n m hmn) P →
      ∀ f : Grassmannian n m → ℝ, (nonnegativeAdmissible f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (E ω)
        Integrable Y P ∧ PsiTwoNorm P (fun ω => Y ω - ∫ z, Y z ∂P) = 0

/-- The quotient geometry and the endpoint facts, which are unconditional, and the transfer of
`ψ₂` concentration from `SO(n)` with constant `C` to `G(n,m)` with constant `2C`, uniformly in
`n`, `m`, the probability space, the random subspace and the Lipschitz function. -/
def Statement : Prop :=
  Geometry.{u} ∧ Endpoints ∧ EndpointCenteredScaleZero.{u} ∧
    ∀ C : ℝ, 0 < C → SOPsiTwoProfile C → GrassmannProfile.{u} (2 * C)

end NumStability.HDP.Contract.GrassmannianStabilizerQuotient
