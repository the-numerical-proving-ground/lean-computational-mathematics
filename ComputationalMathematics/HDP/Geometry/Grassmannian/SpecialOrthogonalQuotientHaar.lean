import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalBlocks
import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalQuotient
import Mathlib.Probability.HasLaw

/-!
# Quotient Haar probability and the full canonical Grassmannian law

The actual SO Haar pushforward on ordinary cosets is the canonical law under
the orbit homeomorphism. The literal block-pair image gives the same quotient,
projection metric and full law. Arbitrary-set evaluation, arbitrary full-law
realizations, and both singleton rank endpoints are included.
-/
/-! Canonical objects shared by the literal block quotient geometry and laws. -/
noncomputable section
namespace NumStability.HDP.RealSubspace.SpecialOrthogonalQuotient.CanonicalObjects

/-- The carrier of the actual determinant-product-one orthogonal block pairs. -/
def BlockPair (n m : ℕ) (hmn : m ≤ n) : Type := NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks.coordinateBlockPairs n m hmn

/-- The literal checked embedding, exposed as a function with its named domain. -/
def embeddingFunction (n m : ℕ) (hmn : m ≤ n) :
    BlockPair n m hmn → NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius.SpecialOrthogonal n := NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks.coordinateEmbedding n m hmn

/-- The actual image subgroup of the literal block embedding. -/
def image (n m : ℕ) (hmn : m ≤ n) : Subgroup (NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius.SpecialOrthogonal n) :=
  (NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks.coordinateEmbedding n m hmn).range

/-- Ordinary cosets by this actual image; no normality hypothesis. -/
abbrev Cosets (n m : ℕ) (hmn : m ≤ n) :=
  NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius.SpecialOrthogonal n ⧸ image n m hmn

/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance soMeasurable (n : ℕ) : MeasurableSpace (NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius.SpecialOrthogonal n) :=
  NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius.frobeniusBorel n
/-- The Borel σ-algebra of the quotient topology on `Cosets n m hmn`. -/
local instance cosetMeasurable (n m : ℕ) (hmn : m ≤ n) :
    MeasurableSpace (Cosets n m hmn) := borel _

/-- The actual full pushforward of normalized SO Haar to these ordinary cosets. -/
def haar (n m : ℕ) (hmn : m ≤ n) : MeasureTheory.Measure (Cosets n m hmn) :=
  (NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius.probabilityHaar n).map QuotientGroup.mk

/-- The actual coset of the identity. -/
def identityCoset (n m : ℕ) (hmn : m ≤ n) : Cosets n m hmn :=
  QuotientGroup.mk (1 : NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius.SpecialOrthogonal n)

/-- Exact endpoint point-mass assertion, not a new law premise. -/
def HaarIsDiracAtIdentity (n m : ℕ) (hmn : m ≤ n) : Prop :=
  haar n m hmn = MeasureTheory.Measure.dirac (identityCoset n m hmn)

end NumStability.HDP.RealSubspace.SpecialOrthogonalQuotient.CanonicalObjects
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open MeasureTheory ProbabilityTheory
open NumStability NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Geometry.SpecialOrthogonal
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
open NumStability.HDP.RealSubspace
open NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit
open NumStability.HDP.RealSubspace.SpecialOrthogonalStabilizer
open NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks

namespace NumStability.HDP.RealSubspace.SpecialOrthogonalQuotient

attribute [local instance] grassMetric grassMeasurable grassBorel soMeasurable soBorel
  soProbability quotientMeasurable quotientBorel

/-- Actual pushforward of the already existing SO Haar probability. -/
def quotientHaar (n m : ℕ) (hmn : m ≤ n) : Measure (CosetSpace n m hmn) :=
  (Frobenius.probabilityHaar n).map QuotientGroup.mk

theorem quotientHaar_probability (n m : ℕ) (hmn : m ≤ n) :
    IsProbabilityMeasure (quotientHaar n m hmn) := by
  refine ⟨?_⟩
  rw [quotientHaar, Measure.map_apply (quotient_mk_measurable n m hmn) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Full intrinsic canonical law, not just marginal/rank/invariance data. -/
theorem map_quotientHaar_homeomorph (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    (quotientHaar n m hmn).map (quotientHomeomorph n m hn hmn) =
      CanonicalLaw.intrinsicLaw n m hmn := by
  rw [quotientHaar, Measure.map_map (quotientHomeomorph n m hn hmn).measurable
    (quotient_mk_measurable n m hmn)]
  have hcomp : (quotientHomeomorph n m hn hmn) ∘
      (QuotientGroup.mk : Frobenius.SpecialOrthogonal n → CosetSpace n m hmn) =
      fun A => act n m A (reference n m hmn) := by
    funext A
    exact quotientHomeomorph_mk n m hn hmn A
  rw [hcomp]
  exact map_soHaar_orbit_intrinsic n m hn hmn

/-- The inverse also transports the whole canonical law. -/
theorem map_intrinsicLaw_inverse (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    (CanonicalLaw.intrinsicLaw n m hmn).map (quotientHomeomorph n m hn hmn).symm =
      quotientHaar n m hmn := by
  rw [← map_quotientHaar_homeomorph n m hn hmn,
    Measure.map_map (quotientHomeomorph n m hn hmn).symm.measurable
      (quotientHomeomorph n m hn hmn).measurable]
  have hid : (quotientHomeomorph n m hn hmn).symm ∘
      (quotientHomeomorph n m hn hmn) = id := by
    funext x
    exact (quotientHomeomorph n m hn hmn).symm_apply_apply x
  rw [hid, Measure.map_id]

/-- Since the identification is a Borel measurable embedding, this literal
outer-measure/preimage equation holds for EVERY set, not only Borel sets. -/
theorem quotientHaar_preimage_all_sets (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n)
    (A : Set (Grassmannian n m)) :
    quotientHaar n m hmn ((quotientHomeomorph n m hn hmn) ⁻¹' A) =
      CanonicalLaw.intrinsicLaw n m hmn A := by
  calc
    _ = ((quotientHaar n m hmn).map (quotientHomeomorph n m hn hmn)) A :=
      ((quotientHomeomorph n m hn hmn).measurableEmbedding.map_apply _ A).symm
    _ = _ := congrArg (fun μ : Measure (Grassmannian n m) => μ A)
      (map_quotientHaar_homeomorph n m hn hmn)

/-- Arbitrary full-law realizations transfer in both directions. No preferred
sample space, Gaussian model or desired-law callback is assumed. -/
theorem hasLaw_quotient_iff {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) (Y : Ω → CosetSpace n m hmn) :
    HasLaw Y (quotientHaar n m hmn) P ↔
      HasLaw (fun ω => quotientHomeomorph n m hn hmn (Y ω))
        (CanonicalLaw.intrinsicLaw n m hmn) P := by
  have hf : HasLaw (quotientHomeomorph n m hn hmn)
      (CanonicalLaw.intrinsicLaw n m hmn) (quotientHaar n m hmn) :=
    ⟨(quotientHomeomorph n m hn hmn).measurable.aemeasurable,
      map_quotientHaar_homeomorph n m hn hmn⟩
  have hi : HasLaw (quotientHomeomorph n m hn hmn).symm
      (quotientHaar n m hmn) (CanonicalLaw.intrinsicLaw n m hmn) :=
    ⟨(quotientHomeomorph n m hn hmn).symm.measurable.aemeasurable,
      map_intrinsicLaw_inverse n m hn hmn⟩
  constructor
  · intro hY
    exact hf.fun_comp hY
  · intro hY
    have h := hi.fun_comp hY
    simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using h

/-- The zero-rank quotient is a singleton, with its actual Dirac law. This
mathematical endpoint uses only the checked stabilizer=top lemma. -/
theorem quotientHaar_zero (n : ℕ) :
    quotientHaar n 0 (Nat.zero_le n) =
      Measure.dirac (QuotientGroup.mk (1 : Frobenius.SpecialOrthogonal n)) := by
  have hconstant : (QuotientGroup.mk : Frobenius.SpecialOrthogonal n →
      CosetSpace n 0 (Nat.zero_le n)) = fun _ => QuotientGroup.mk 1 := by
    funext A
    apply QuotientGroup.eq.mpr
    rw [zero_rank_stabilizer_eq_top]
    trivial
  rw [quotientHaar, hconstant, Measure.map_const, measure_univ, one_smul]

/-- The full-rank quotient has the same genuine singleton endpoint law. -/
theorem quotientHaar_full (n : ℕ) :
    quotientHaar n n le_rfl =
      Measure.dirac (QuotientGroup.mk (1 : Frobenius.SpecialOrthogonal n)) := by
  have hconstant : (QuotientGroup.mk : Frobenius.SpecialOrthogonal n →
      CosetSpace n n le_rfl) = fun _ => QuotientGroup.mk 1 := by
    funext A
    apply QuotientGroup.eq.mpr
    rw [full_rank_stabilizer_eq_top]
    trivial
  rw [quotientHaar, hconstant, Measure.map_const, measure_univ, one_smul]


/-- Cosets of the image of the block-pair embedding: an alias of
`CanonicalObjects.Cosets` with the same reducible meaning. -/
abbrev BlockCosets (n m : ℕ) (hmn : m ≤ n) := CanonicalObjects.Cosets n m hmn

/-- The Borel σ-algebra of the quotient topology on the cosets of a subgroup `H` of the
special orthogonal group. -/
local instance blockMeasurable (n : ℕ) (H : Subgroup (Frobenius.SpecialOrthogonal n)) :
    MeasurableSpace (Frobenius.SpecialOrthogonal n ⧸ H) := borel _
local instance blockBorel (n : ℕ) (H : Subgroup (Frobenius.SpecialOrthogonal n)) :
    BorelSpace (Frobenius.SpecialOrthogonal n ⧸ H) := ⟨rfl⟩

/-- The quotient projection of normalized SO Haar measure to `BlockCosets`: an alias of
`CanonicalObjects.haar` with the same reducible meaning. -/
abbrev blockHaar (n m : ℕ) (hmn : m ≤ n) : Measure (BlockCosets n m hmn) :=
  CanonicalObjects.haar n m hmn

/-- The actual orbit identification, quotient topology, projection metric
    and canonical full law associated with a subgroup. -/
def FullQuotientJoin (n m : ℕ) (hmn : m ≤ n)
    (H : Subgroup (Frobenius.SpecialOrthogonal n)) : Prop :=
    ∃ e : (Frobenius.SpecialOrthogonal n ⧸ H) ≃ₜ Grassmannian n m,
      (∀ A : Frobenius.SpecialOrthogonal n,
        e (QuotientGroup.mk A) = act n m A (reference n m hmn)) ∧
      (∃ d : MetricSpace ((Frobenius.SpecialOrthogonal n ⧸ H)),
        d.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace ((Frobenius.SpecialOrthogonal n ⧸ H))) ∧
        ∀ x y, @dist _ d.toDist x y = projectionDistance n (e x).val (e y).val) ∧
      IsProbabilityMeasure (((Frobenius.probabilityHaar n).map
          (QuotientGroup.mk : Frobenius.SpecialOrthogonal n → Frobenius.SpecialOrthogonal n ⧸ H))) ∧
      (((Frobenius.probabilityHaar n).map
          (QuotientGroup.mk : Frobenius.SpecialOrthogonal n → Frobenius.SpecialOrthogonal n ⧸ H))).map e = CanonicalLaw.intrinsicLaw n m hmn ∧
      (∀ A : Set (Grassmannian n m),
        ((Frobenius.probabilityHaar n).map
          (QuotientGroup.mk : Frobenius.SpecialOrthogonal n → Frobenius.SpecialOrthogonal n ⧸ H)) (e ⁻¹' A) = CanonicalLaw.intrinsicLaw n m hmn A) ∧
      (∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → (Frobenius.SpecialOrthogonal n ⧸ H)),
        HasLaw Y (((Frobenius.probabilityHaar n).map
          (QuotientGroup.mk : Frobenius.SpecialOrthogonal n → Frobenius.SpecialOrthogonal n ⧸ H))) P ↔
          HasLaw (fun ω => e (Y ω)) (CanonicalLaw.intrinsicLaw n m hmn) P)

/-- Every identification is the actual orbit map, with the standard quotient
    topology, projection operator-norm metric, and exact full canonical law. -/
theorem literal_block_quotient_full_join (n m : ℕ) (hn : 0 < n) (hmn : m ≤ n) :
    ∃ e : BlockCosets n m hmn ≃ₜ Grassmannian n m,
      (∀ A : Frobenius.SpecialOrthogonal n,
        e (QuotientGroup.mk A) = act n m A (reference n m hmn)) ∧
      (∃ d : MetricSpace (BlockCosets n m hmn),
        d.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace (BlockCosets n m hmn)) ∧
        ∀ x y, @dist _ d.toDist x y = projectionDistance n (e x).val (e y).val) ∧
      IsProbabilityMeasure (blockHaar n m hmn) ∧
      (blockHaar n m hmn).map e = CanonicalLaw.intrinsicLaw n m hmn ∧
      (∀ A : Set (Grassmannian n m),
        blockHaar n m hmn (e ⁻¹' A) = CanonicalLaw.intrinsicLaw n m hmn A) ∧
      (∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → BlockCosets n m hmn),
        HasLaw Y (blockHaar n m hmn) P ↔
          HasLaw (fun ω => e (Y ω)) (CanonicalLaw.intrinsicLaw n m hmn) P) := by
  change FullQuotientJoin n m hmn (coordinateEmbedding n m hmn).range
  rw [range_coordinateEmbedding]
  unfold FullQuotientJoin
  refine ⟨SpecialOrthogonalQuotient.quotientHomeomorph n m hn hmn,
    SpecialOrthogonalQuotient.quotientHomeomorph_mk n m hn hmn,
    ⟨SpecialOrthogonalQuotient.quotientProjectionMetric n m hn hmn,
      SpecialOrthogonalQuotient.quotientProjectionMetric_topology n m hn hmn,
      SpecialOrthogonalQuotient.quotientProjectionMetric_dist n m hn hmn⟩,
    SpecialOrthogonalQuotient.quotientHaar_probability n m hmn,
    SpecialOrthogonalQuotient.map_quotientHaar_homeomorph n m hn hmn,
    SpecialOrthogonalQuotient.quotientHaar_preimage_all_sets n m hn hmn, ?_⟩
  intro Ω _ P Y
  exact SpecialOrthogonalQuotient.hasLaw_quotient_iff P n m hn hmn Y

theorem blockHaar_zero (n : ℕ) :
    blockHaar n 0 (Nat.zero_le n) =
      Measure.dirac (QuotientGroup.mk (1 : Frobenius.SpecialOrthogonal n)) := by
  change (Frobenius.probabilityHaar n).map (QuotientGroup.mk : Frobenius.SpecialOrthogonal n →
      Frobenius.SpecialOrthogonal n ⧸ (coordinateEmbedding n 0 (Nat.zero_le n)).range) =
    Measure.dirac (QuotientGroup.mk 1)
  rw [range_coordinateEmbedding]
  exact SpecialOrthogonalQuotient.quotientHaar_zero n

theorem blockHaar_full (n : ℕ) :
    blockHaar n n (le_refl n) =
      Measure.dirac (QuotientGroup.mk (1 : Frobenius.SpecialOrthogonal n)) := by
  change (Frobenius.probabilityHaar n).map (QuotientGroup.mk : Frobenius.SpecialOrthogonal n →
      Frobenius.SpecialOrthogonal n ⧸ (coordinateEmbedding n n (le_refl n)).range) =
    Measure.dirac (QuotientGroup.mk 1)
  rw [range_coordinateEmbedding]
  exact SpecialOrthogonalQuotient.quotientHaar_full n


end NumStability.HDP.RealSubspace.SpecialOrthogonalQuotient
end
