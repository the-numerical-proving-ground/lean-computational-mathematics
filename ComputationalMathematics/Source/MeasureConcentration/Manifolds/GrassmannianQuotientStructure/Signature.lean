import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.Defs
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.HaarProbability

/-!
# The Grassmannian as a quotient of `SO(n)`, in matrix coordinates

A rank-`m` subspace of `ℝⁿ` is represented by its orthogonal projection matrix: a symmetric
idempotent real matrix of trace `m`. The projection distance is the Euclidean operator norm
of the difference of projections, written out as a supremum over unit vectors. `SO(n)` is
the group of orthogonal matrices with determinant one, with its unnormalized Frobenius
distance and normalized Haar probability. For `n ≥ 1` and `m ≤ n`, the stabilizer of the
coordinate subspace `E₀` is the block-diagonal subgroup `S(O(m) × O(n-m))`, the orbit map
`U ↦ U E₀ Uᵀ` identifies `SO(n)/H` with `G(n,m)` and pushes the Haar probability to the
unique invariant law; and centered square-exponential concentration with constant `C` on
`SO(n)` implies concentration with constant `2C` on `G(n,m)`.
-/

noncomputable section

universe u

open MeasureTheory

namespace NumStability.HDP.Contract.GrassmannianQuotientStructure

open NumStability.HDP.Geometry.Grassmannian.Coordinates
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius

/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n

/-- Projector onto the span of the first `m` coordinate vectors: the fixed plane `E₀`. -/
def referencePlane (n m : ℕ) : Mat n :=
  fun i j => if i = j ∧ (i : ℕ) < m then 1 else 0

/-- Nonnegative Lipschitz constants of an observable on `SO(n)` for the Frobenius distance. -/
def SOAdmissible (n : ℕ) (g : SpecialOrthogonal n → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ A B, |g A - g B| ≤ L * frobeniusDistance n A B}

/-- `Z` has a finite square-exponential moment at scale `b`, that is `‖Z‖_{ψ₂} ≤ b`.
At scale zero this means `Z = 0` almost surely. -/
def SquareBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) (b : ℝ) : Prop :=
  (b = 0 → Z =ᵐ[P] fun _ => 0) ∧
  (0 < b →
    Integrable (fun ω => Real.exp (Z ω ^ 2 / b ^ 2)) P ∧
    ∫ ω, Real.exp (Z ω ^ 2 / b ^ 2) ∂P ≤ 2)

/-- The complete centered sub-gaussian profile on `SO(n)` with constant `C`: every
realization of the normalized Haar law and every Lipschitz observable. -/
def SOProfile (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → SpecialOrthogonal n), Measurable X → Measure.map X P = probabilityHaar n →
    ∀ g : SpecialOrthogonal n → ℝ, (SOAdmissible n g).Nonempty →
      let Y : Ω → ℝ := fun ω => g (X ω)
      Integrable Y P ∧
        SquareBound P (fun ω => Y ω - ∫ z, Y z ∂P) (C * sInf (SOAdmissible n g) / Real.sqrt n)

/-- The complete centered sub-gaussian profile on `G(n,m)` with constant `C`: every
rank, every realization of the orthogonally invariant law and every Lipschitz observable. -/
def GrassmannProfile (C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m : ℕ, m ≤ n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Grassmannian n m), Measurable X → Invariant n m P X →
    ∀ f : Grassmannian n m → ℝ, (Admissible f).Nonempty →
      let Y : Ω → ℝ := fun ω => f (X ω)
      Integrable Y P ∧
        SquareBound P (fun ω => Y ω - ∫ z, Y z ∂P) (C * sInf (Admissible f) / Real.sqrt n)

/-- For every `n ≥ 1` and `m ≤ n`: the projection distance is a metric whose Borel
σ-algebra is the coordinate one; the stabilizer `H` of `E₀` in `SO(n)` is the
block-diagonal subgroup `S(O(m) × O(n-m))`; the orbit map `U ↦ U E₀ Uᵀ` is onto, its
fibres are the left cosets of `H`, and it induces a bijection `SO(n)/H ≃ G(n,m)`; it is
measurable and pushes the Haar probability to the unique orthogonally invariant
probability on `G(n,m)`; and it is 2-Lipschitz from the Frobenius distance to the
projection distance. At the endpoint ranks `H` is all of `SO(n)` and `G(n,m)` is a point. -/
def Geometry : Prop :=
  ∀ n : ℕ, 0 < n → ∀ m : ℕ, m ≤ n →
    (∃ metric : MetricSpace (Grassmannian n m),
      (∀ E F, @dist _ metric.toDist E F = Distance n E.val F.val) ∧
      @borel _ metric.toUniformSpace.toTopologicalSpace = rawMeasurableSpace n m) ∧
    ∃ H : Subgroup (SpecialOrthogonal n),
      (∀ A : SpecialOrthogonal n,
        A ∈ H ↔ Conjugate n A.val (referencePlane n m) = referencePlane n m) ∧
      (∀ A : SpecialOrthogonal n,
        A ∈ H ↔ ∀ i j : Fin n, ((i : ℕ) < m ↔ ¬ (j : ℕ) < m) → A.val i j = 0) ∧
      ∃ orbit : SpecialOrthogonal n → Grassmannian n m,
        (∀ A, (orbit A).val = Conjugate n A.val (referencePlane n m)) ∧
        Function.Surjective orbit ∧
        (∀ A B, orbit A = orbit B ↔ A⁻¹ * B ∈ H) ∧
        (∃ e : SpecialOrthogonal n ⧸ H ≃ Grassmannian n m,
          ∀ A, e (QuotientGroup.mk A) = orbit A) ∧
        Measurable orbit ∧
        IsProbabilityMeasure ((probabilityHaar n).map orbit) ∧
        Invariant n m ((probabilityHaar n).map orbit) id ∧
        (∀ η : Measure (Grassmannian n m), IsProbabilityMeasure η →
          Invariant n m η id → η = (probabilityHaar n).map orbit) ∧
        (∀ A B, Distance n (orbit A).val (orbit B).val ≤ 2 * frobeniusDistance n A B) ∧
        ((m = 0 ∨ m = n) → H = ⊤ ∧ ∀ E F : Grassmannian n m, E = F)

/-- The quotient geometry, and transfer of the `SO(n)` profile with constant `C`
to the Grassmannian profile with constant `2C`, uniformly in `n`, `m` and the realization. -/
def Statement : Prop :=
  Geometry ∧ ∀ C : ℝ, 0 < C → SOProfile.{u} C → GrassmannProfile.{u} (2 * C)

end NumStability.HDP.Contract.GrassmannianQuotientStructure
