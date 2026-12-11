import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianBlockStabilizerQuotient.Signature
import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianStabilizerQuotient.Contract
import ComputationalMathematics.HDP.Scalar.SubGaussian.SquareExponential

/-!
# The Grassmannian as a quotient of `SO(n)` by a block-diagonal subgroup: proof

The subgroup given by the block conditions is the stabilizer of the reference coordinate
subspace, so the statement is equivalent to `GrassmannianStabilizerQuotient.Statement`, in
which the subgroup is the image of the block embedding and concentration is expressed by
`ψ₂` norms. The orbit of the reference subspace under `A` is the span of the first `m`
columns of `A`, and square-exponential bounds are equivalent to `ψ₂` bounds.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Geometry.SpecialOrthogonal NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
open NumStability.HDP.RealSubspace
open NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit
open NumStability.HDP.RealSubspace.SpecialOrthogonalStabilizer
open NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks
open NumStability.HDP.RealSubspace.SpecialOrthogonalQuotient
open NumStability.HDP.Metric.LipschitzConstants NumStability.HDP.Scalar.SubGaussian
open scoped BigOperators

namespace NumStability.HDP.Contract.GrassmannianBlockStabilizerQuotient

attribute [local instance] soMetric soMeasurable grassMetric grassMeasurable cosetMeasurable

/-- The Frobenius metric generates the σ-algebra of `SO(n)`. -/
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) :=
  ⟨frobeniusBorel_eq n⟩

/-- The Haar measure of `SO(n)` is a probability measure. -/
local instance (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

/-- The projection metric generates the σ-algebra of the Grassmannian. -/
local instance (n m : ℕ) : BorelSpace (Grassmannian n m) :=
  ⟨(ProjectionMetric.grassmannMetric_borel n m).symm⟩

/-- The coset space of `SO(n)` carries the Borel σ-algebra of its quotient topology. -/
local instance (n : ℕ) (H : Subgroup (SpecialOrthogonal n)) :
    BorelSpace (SpecialOrthogonal n ⧸ H) := ⟨rfl⟩

private theorem basis_column (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    Matrix.toEuclideanLin A (EuclideanSpace.single j (1 : ℝ)) =
      WithLp.toLp 2 (fun i : Fin n => A i j) := by
  change Matrix.toLpLin 2 2 A _ = _
  rw [Matrix.toLpLin_apply]
  have hsingle : WithLp.ofLp (EuclideanSpace.single j (1 : ℝ)) = Pi.single j 1 := by
    funext i
    rfl
  rw [hsingle, Matrix.mulVec_single_one]
  rfl

private theorem coordinateMask_single {n : ℕ} (I : Finset (Fin n)) (j : Fin n) :
    coordinateMask I (EuclideanSpace.single j (1 : ℝ)) =
      if j ∈ I then EuclideanSpace.single j (1 : ℝ) else 0 := by
  ext i
  by_cases hj : j ∈ I <;> by_cases hi : i ∈ I <;>
    by_cases heq : i = j <;> simp_all [coordinateMask, PiLp.single_apply]

private theorem reference_span (n m : ℕ) (hmn : m ≤ n) :
    (reference n m hmn).val =
      Submodule.span ℝ (Set.range fun j : Fin m =>
        EuclideanSpace.single (Fin.castLE hmn j) (1 : ℝ)) := by
  let I := firstCoordinates n m hmn
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hbasis (j : Fin n) : b j = EuclideanSpace.single j (1 : ℝ) :=
    EuclideanSpace.basisFun_apply (Fin n) ℝ j
  change (Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I 1)).range = _
  unfold conjugatedCoordinateProjectionMatrix
  change (Matrix.toEuclideanLin
    ((1 : Matrix (Fin n) (Fin n) ℝ).transpose * coordinateProjectionMatrix I * 1)).range = _
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    simp only [Function.comp_apply, hbasis]
    rw [coordinateProjectionMatrix_action, coordinateMask_single]
    by_cases hj : j ∈ I
    · rw [ite_eq_left hj]
      obtain ⟨k, _, hkj⟩ := Finset.mem_image.mp hj
      exact Submodule.subset_span ⟨k, congrArg (fun q => EuclideanSpace.single q (1 : ℝ)) hkj⟩
    · rw [ite_eq_right hj]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Submodule.subset_span
    refine ⟨Fin.castLE hmn j, ?_⟩
    simp only [Function.comp_apply, hbasis]
    rw [coordinateProjectionMatrix_action, coordinateMask_single, ite_eq_left]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem orbit_span (n m : ℕ) (hmn : m ≤ n) (A : SpecialOrthogonal n) :
    (act n m A (reference n m hmn)).val = orbitSpan n m hmn A := by
  change (reference n m hmn).val.map (Matrix.toEuclideanLin A.val) = _
  rw [reference_span, Submodule.map_span, ← Set.range_comp]
  unfold orbitSpan
  congr 2
  funext j
  exact basis_column n A.val (Fin.castLE hmn j)

/-- The stabilizer formulation of the quotient geometry, with its endpoint facts, gives the
block formulation: the image of the block embedding consists exactly of the matrices
satisfying `BlockConditions`, and the coset homeomorphism and laws are the same. -/
theorem geometry_of_stabilizerGeometry
    (h : GrassmannianStabilizerQuotient.Geometry.{u})
    (hEndpoints : GrassmannianStabilizerQuotient.Endpoints) :
    Geometry.{u} := by
  intro n hn m hmn
  obtain ⟨_, hImage, _, hSurj, hFiber, _, hJoin, hMeas, hMap, hLip⟩ := h n hn m hmn
  obtain ⟨e, he, _, hProb, hLaw, hSets, hTransport⟩ := hJoin
  have hBlock (A : SpecialOrthogonal n) : A ∈ CanonicalObjects.image n m hmn ↔
      BlockConditions n m hmn A := by
    rw [hImage]
    exact mem_stabilizer_iff_special_orthogonal_blocks n m hmn A
  have hOrbit : (fun A : SpecialOrthogonal n => e (QuotientGroup.mk A)) =
      fun A => act n m A (reference n m hmn) := funext he
  refine ⟨CanonicalObjects.image n m hmn, hBlock, e, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hProb, hLaw, hSets, ?_, ?_⟩
  · change ∀ A, ((fun B : SpecialOrthogonal n => e (QuotientGroup.mk B)) A).val = _
    rw [hOrbit]
    exact orbit_span n m hmn
  · rwa [hOrbit]
  · intro A B
    rw [hOrbit]
    exact hFiber A B
  · exact e.isEmbedding.eq_induced.symm
  · exact fun x y => ProjectionMetric.grassmannMetric_dist n m (e x) (e y)
  · rwa [hOrbit]
  · rwa [hOrbit]
  · intro A B
    rw [hOrbit]
    exact hLip A B
  · intro Ω _ P Y
    constructor
    · rintro ⟨hMeasurable, hMeasure⟩
      have hY := (hTransport Ω P Y).mp ⟨hMeasurable, hMeasure⟩
      exact ⟨hY.aemeasurable, hY.map_eq⟩
    · rintro ⟨hMeasurable, hMeasure⟩
      have hY := (hTransport Ω P Y).mpr ⟨hMeasurable, hMeasure⟩
      exact ⟨hY.aemeasurable, hY.map_eq⟩
  · intro hEnd
    obtain ⟨hzero, hfull, hUniqueZero, hUniqueFull, hDiracZero, hDiracFull⟩ :=
      hEndpoints n hn
    rcases hEnd with hZero | hFull
    · subst m
      exact ⟨hImage.trans hzero, hUniqueZero, hDiracZero⟩
    · subst m
      exact ⟨hImage.trans hfull, hUniqueFull, hDiracFull⟩

private theorem subgroup_eq_stabilizer {n m : ℕ} (hmn : m ≤ n)
    (H : Subgroup (SpecialOrthogonal n))
    (hH : ∀ A : SpecialOrthogonal n, A ∈ H ↔ BlockConditions n m hmn A) :
    H = coordinateStabilizer n m hmn := by
  ext A
  exact (hH A).trans (mem_stabilizer_iff_special_orthogonal_blocks n m hmn A).symm

/-- The block formulation of the quotient geometry gives the stabilizer formulation, with the
same coset homeomorphism, metric and laws. -/
theorem stabilizerGeometry_of_geometry (h : Geometry.{u}) :
    GrassmannianStabilizerQuotient.Geometry.{u} := by
  intro n hn m hmn
  obtain ⟨H, hH, e, hSpan, hSurj, hFiber, hTopology, hDist, hMeas, hMap, hLip,
    hProb, hLaw, hSets, hTransport, _⟩ := h n hn m hmn
  have hStab := subgroup_eq_stabilizer hmn H hH
  have hImage : CanonicalObjects.image n m hmn = coordinateStabilizer n m hmn :=
    range_coordinateEmbedding n m hmn
  have hOrbit : (fun A : SpecialOrthogonal n => e (QuotientGroup.mk A)) =
      fun A => act n m A (reference n m hmn) := by
    funext A
    exact Subtype.ext ((hSpan A).trans (orbit_span n m hmn A).symm)
  have hJoin : FullQuotientJoin.{u} n m hmn H := by
    refine ⟨e, congrFun hOrbit, ⟨cosetMetric e, hTopology, hDist⟩, hProb, hLaw, hSets, ?_⟩
    intro Ω _ P Y
    constructor
    · intro hY
      obtain ⟨hm, hμ⟩ := (hTransport Ω P Y).mp ⟨hY.aemeasurable, hY.map_eq⟩
      exact ⟨hm, hμ⟩
    · intro hY
      obtain ⟨hm, hμ⟩ := (hTransport Ω P Y).mpr ⟨hY.aemeasurable, hY.map_eq⟩
      exact ⟨hm, hμ⟩
  rw [hOrbit] at hFiber
  refine ⟨coordinateEmbedding_injective n m hmn, hImage, mem_coordinateStabilizer n m hmn,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hOrbit] at hSurj
  · intro A B
    rw [hImage, ← hStab]
    exact hFiber A B
  · intro A B
    rw [QuotientGroup.eq, hImage, ← hStab]
    exact hFiber A B
  · rwa [hImage, ← hStab]
  · rwa [hOrbit] at hMeas
  · rwa [hOrbit] at hMap
  · rwa [hOrbit] at hLip

/-- At the endpoint ranks, the block formulation gives the endpoint facts of the stabilizer
formulation, including the point-mass quotient laws at the identity coset. -/
theorem stabilizerEndpoints_of_geometry (h : Geometry.{u}) :
    GrassmannianStabilizerQuotient.Endpoints := by
  intro n hn
  have hend (m : ℕ) (hmn : m ≤ n) (hm : m = 0 ∨ m = n) :
      coordinateStabilizer n m hmn = ⊤ ∧ (∀ E F : Grassmannian n m, E = F) ∧
        CanonicalObjects.HaarIsDiracAtIdentity n m hmn := by
    obtain ⟨H, hH, e, _, _, _, _, _, _, _, _, _, _, _, hEndpoint⟩ := h n hn m hmn
    have hStab := subgroup_eq_stabilizer hmn H hH
    have hImage : H = CanonicalObjects.image n m hmn :=
      hStab.trans (range_coordinateEmbedding n m hmn).symm
    obtain ⟨htop, hUnique, hDirac⟩ := hEndpoint.2 hm
    refine ⟨hStab.symm.trans htop, hUnique, ?_⟩
    clear hStab
    subst H
    unfold CanonicalObjects.HaarIsDiracAtIdentity CanonicalObjects.haar CanonicalObjects.identityCoset
    exact hDirac
  obtain ⟨hzero, hUniqueZero, hDiracZero⟩ := hend 0 (Nat.zero_le n) (Or.inl rfl)
  obtain ⟨hfull, hUniqueFull, hDiracFull⟩ := hend n le_rfl (Or.inr rfl)
  exact ⟨hzero, hfull, hUniqueZero, hUniqueFull, hDiracZero, hDiracFull⟩

theorem soProfile_iff {C : ℝ} (hC : 0 ≤ C) :
    SOProfile C ↔ GrassmannianStabilizerQuotient.SOPsiTwoProfile C := by
  constructor <;> intro h n hn g hg <;> obtain ⟨hi, hb⟩ := h n hn g hg
  all_goals
    have hcont : @Continuous _ _ (frobeniusTopology n) _ g :=
      (lipschitzWith_sInf_nonnegativeAdmissible g hg).continuous
    rw [frobeniusTopology_eq] at hcont
    have hM := hcont.measurable.sub
      (measurable_const : Measurable (fun _ : SpecialOrthogonal n => ∫ B, g B ∂probabilityHaar n))
    have hpos := div_nonneg (mul_nonneg hC (sInf_nonnegativeAdmissible_nonneg g hg))
      (Real.sqrt_nonneg (n : ℝ))
    have he := psiTwoNorm_le_ofReal_iff_squareExponential (probabilityHaar n) _ hM _ hpos
  · exact ⟨hi, he.mpr hb⟩
  · exact ⟨hi, he.mp hb⟩

theorem grassmannProfile_iff {C : ℝ} (hC : 0 ≤ C) :
    GrassmannProfile.{u} C ↔ GrassmannianStabilizerQuotient.GrassmannProfile.{u} C := by
  constructor <;> intro h n hn m hmn Ω _ P _ E hE hLaw f hf
  · obtain ⟨hi, hb⟩ := h n hn m hmn Ω P E hE hLaw.map_eq f hf
    have hM := ((lipschitzWith_sInf_nonnegativeAdmissible f hf).continuous.measurable.comp hE).sub
      (measurable_const : Measurable (fun _ : Ω => ∫ z, f (E z) ∂P))
    have hpos := div_nonneg (mul_nonneg hC (sInf_nonnegativeAdmissible_nonneg f hf))
      (Real.sqrt_nonneg (n : ℝ))
    exact ⟨hi, (psiTwoNorm_le_ofReal_iff_squareExponential _ _ hM _ hpos).mpr hb⟩
  · obtain ⟨hi, hb⟩ := h n hn m hmn Ω P E hE ⟨hE.aemeasurable, hLaw⟩ f hf
    have hM := ((lipschitzWith_sInf_nonnegativeAdmissible f hf).continuous.measurable.comp hE).sub
      (measurable_const : Measurable (fun _ : Ω => ∫ z, f (E z) ∂P))
    have hpos := div_nonneg (mul_nonneg hC (sInf_nonnegativeAdmissible_nonneg f hf))
      (Real.sqrt_nonneg (n : ℝ))
    exact ⟨hi, (psiTwoNorm_le_ofReal_iff_squareExponential _ _ hM _ hpos).mp hb⟩

theorem endpointScaleZero_iff :
    EndpointScaleZero.{u} ↔ GrassmannianStabilizerQuotient.EndpointCenteredScaleZero.{u} := by
  constructor <;> intro h n hn m hmn hend Ω _ P _ E hE hLaw f hf
  · obtain ⟨hi, hz⟩ := h n hn m hmn hend Ω P E hE hLaw.map_eq f hf
    have hM := ((lipschitzWith_sInf_nonnegativeAdmissible f hf).continuous.measurable.comp hE).sub
      (measurable_const : Measurable (fun _ : Ω => ∫ z, f (E z) ∂P))
    exact ⟨hi, (psiTwoGauge_eq_zero_iff_ae_eq_zero hM).mpr hz⟩
  · obtain ⟨hi, hz⟩ := h n hn m hmn hend Ω P E hE ⟨hE.aemeasurable, hLaw⟩ f hf
    have hM := ((lipschitzWith_sInf_nonnegativeAdmissible f hf).continuous.measurable.comp hE).sub
      (measurable_const : Measurable (fun _ : Ω => ∫ z, f (E z) ∂P))
    exact ⟨hi, (psiTwoGauge_eq_zero_iff_ae_eq_zero hM).mp hz⟩

/-- The block formulation and the stabilizer formulation are equivalent: the geometries
correspond, and square-exponential and `ψ₂` concentration bounds agree at every scale. -/
theorem statement_equivalence :
    Statement.{u} ↔ GrassmannianStabilizerQuotient.Statement.{u} := by
  constructor
  · rintro ⟨hG, hEnd, hTransfer⟩
    refine ⟨stabilizerGeometry_of_geometry hG, stabilizerEndpoints_of_geometry hG,
      endpointScaleZero_iff.mp hEnd, ?_⟩
    intro C hC hSO
    exact (grassmannProfile_iff (by positivity)).mp
      (hTransfer C hC ((soProfile_iff hC.le).mpr hSO))
  · rintro ⟨hG, hEndpoints, hEnd, hTransfer⟩
    refine ⟨geometry_of_stabilizerGeometry hG hEndpoints, endpointScaleZero_iff.mpr hEnd, ?_⟩
    intro C hC hSO
    exact (grassmannProfile_iff (by positivity)).mpr
      (hTransfer C hC ((soProfile_iff hC.le).mp hSO))

theorem contract : Statement.{u} :=
  statement_equivalence.mpr GrassmannianStabilizerQuotient.contract

end NumStability.HDP.Contract.GrassmannianBlockStabilizerQuotient
