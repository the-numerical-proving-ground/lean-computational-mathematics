import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalStabilizer
import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalOrbitMetric
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The ordinary quotient topology and projection metric on Grassmannian cosets

The actual special-orthogonal orbit identifies coordinate-stabilizer cosets
homeomorphically with unoriented subspaces. The pulled-back projection metric
has this ordinary quotient topology. Both directions are Borel measurable.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Geometry.SpecialOrthogonal
open NumStability.HDP.RealSubspace
open NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit
open NumStability.HDP.RealSubspace.SpecialOrthogonalStabilizer

namespace NumStability.HDP.RealSubspace.SpecialOrthogonalQuotient

/-- The projection metric on the Grassmannian of `m`-dimensional subspaces. -/
local instance grassMetric (n m : ℕ) : MetricSpace (Grassmannian n m) :=
  ProjectionMetric.grassmannMetric n m
/-- The Borel σ-algebra on the Grassmannian of `m`-dimensional subspaces. -/
local instance grassMeasurable (n m : ℕ) : MeasurableSpace (Grassmannian n m) :=
  grassmannBorel n m
local instance grassBorel (n m : ℕ) : BorelSpace (Grassmannian n m) :=
  ⟨(ProjectionMetric.grassmannMetric_borel n m).symm⟩
/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance soMeasurable (n : ℕ) : MeasurableSpace (Frobenius.SpecialOrthogonal n) :=
  Frobenius.frobeniusBorel n
local instance soBorel (n : ℕ) : BorelSpace (Frobenius.SpecialOrthogonal n) :=
  ⟨Frobenius.frobeniusBorel_eq n⟩
local instance soProbability (n : ℕ) : IsProbabilityMeasure (Frobenius.probabilityHaar n) :=
  Frobenius.probabilityHaar_isProbability n

/-- Actual non-normal subgroup cosets, with the ordinary quotient topology. -/
abbrev CosetSpace (n m : ℕ) (hmn : m ≤ n) :=
  Frobenius.SpecialOrthogonal n ⧸ coordinateStabilizer n m hmn

/-- The Borel σ-algebra of the quotient topology on `CosetSpace n m hmn`. -/
local instance quotientMeasurable (n m : ℕ) (hmn : m ≤ n) :
    MeasurableSpace (CosetSpace n m hmn) := borel _
local instance quotientBorel (n m : ℕ) (hmn : m ≤ n) :
    BorelSpace (CosetSpace n m hmn) := ⟨rfl⟩

/-- Existing 2-Lipschitz geometry is continuous for the ACTUAL SO topology. -/
theorem reference_orbit_continuous (n m : ℕ) (hmn : m ≤ n) :
    Continuous (fun A : Frobenius.SpecialOrthogonal n => act n m A (reference n m hmn)) := by
  have h : @Continuous (Frobenius.SpecialOrthogonal n) (Grassmannian n m)
      (Frobenius.frobeniusTopology n)
      (ProjectionMetric.grassmannMetric n m).toUniformSpace.toTopologicalSpace
      (fun A => act n m A (reference n m hmn)) := by
    let : MetricSpace (Frobenius.SpecialOrthogonal n) := Frobenius.frobeniusMetric n
    exact (orbit_lipschitzWith_two n m hmn).continuous
  rw [Frobenius.frobeniusTopology_eq n] at h
  exact h

/-- The true block stabilizer is closed, derived from its literal orbit fiber. -/
theorem coordinateStabilizer_isClosed (n m : ℕ) (hmn : m ≤ n) :
    IsClosed (coordinateStabilizer n m hmn : Set (Frobenius.SpecialOrthogonal n)) := by
  change IsClosed {A : Frobenius.SpecialOrthogonal n |
    act n m A (reference n m hmn) = reference n m hmn}
  exact isClosed_eq (reference_orbit_continuous n m hmn) continuous_const

/-- Quotient-map continuity follows from the actual quotient universal property. -/
theorem quotientEquiv_continuous (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    Continuous (quotientEquivGrassmannian n m hn hmn) := by
  apply (QuotientGroup.isQuotientMap_mk (coordinateStabilizer n m hmn)).continuous_iff.mpr
  have hcomp : (quotientEquivGrassmannian n m hn hmn) ∘
      (QuotientGroup.mk : Frobenius.SpecialOrthogonal n → CosetSpace n m hmn) =
      fun A => act n m A (reference n m hmn) := by
    funext A
    exact quotientEquivGrassmannian_mk n m hn hmn A
  rw [hcomp]
  exact reference_orbit_continuous n m hmn

/-- Compact SO quotient to genuine Hausdorff projection space gives the actual
homeomorphism; no continuous-injective-to-measurable shortcut is used. -/
def quotientHomeomorph (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    CosetSpace n m hmn ≃ₜ Grassmannian n m :=
  (quotientEquiv_continuous n m hn hmn).homeoOfEquivCompactToT2

@[simp] theorem quotientHomeomorph_mk (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n)
    (A : Frobenius.SpecialOrthogonal n) :
    quotientHomeomorph n m hn hmn (QuotientGroup.mk A) =
      act n m A (reference n m hmn) :=
  quotientEquivGrassmannian_mk n m hn hmn A

/-- The projection operator-norm metric pulled back through the actual orbit
bijection. This is not a claim about a quotient of the Frobenius distance. -/
@[instance_reducible]
def quotientProjectionMetric (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    MetricSpace (CosetSpace n m hmn) :=
  MetricSpace.induced (quotientHomeomorph n m hn hmn)
    (quotientHomeomorph n m hn hmn).injective (ProjectionMetric.grassmannMetric n m)

theorem quotientProjectionMetric_topology (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    (quotientProjectionMetric n m hn hmn).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (CosetSpace n m hmn)) := by
  exact (quotientHomeomorph n m hn hmn).isEmbedding.eq_induced.symm

theorem quotientProjectionMetric_dist (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n)
    (x y : CosetSpace n m hmn) :
    @dist _ (quotientProjectionMetric n m hn hmn).toDist x y =
      projectionDistance n (quotientHomeomorph n m hn hmn x).val
        (quotientHomeomorph n m hn hmn y).val := by
  exact ProjectionMetric.grassmannMetric_dist n m _ _

/-- Both directions are Borel measurable for the genuine quotient topology. -/
def quotientMeasurableEquiv (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    CosetSpace n m hmn ≃ᵐ Grassmannian n m :=
  (quotientHomeomorph n m hn hmn).toMeasurableEquiv

theorem quotient_mk_measurable (n m : ℕ) (hmn : m ≤ n) :
    Measurable (QuotientGroup.mk : Frobenius.SpecialOrthogonal n → CosetSpace n m hmn) :=
  QuotientGroup.continuous_mk.measurable


end NumStability.HDP.RealSubspace.SpecialOrthogonalQuotient
end
