import ComputationalMathematics.Geometry.Manifold.FiniteModelRicciLowerInfimum
import ComputationalMathematics.Geometry.Manifold.FiniteChartSmoothPartition
import ComputationalMathematics.Analysis.Geometry.CompactMetricEllipsoids
import Mathlib.Topology.Order.Compact

/-!
# Actual compact metric-unit tangent bundle and attained Ricci infimum

Compact supports of the actual finite chart partition cover the
compact manifold. On each support the actual metric Gram family gives a compact
unit ellipsoid, lifted by the actual tangent trivialization inverse. The finite
union is the true metric-unit tangent bundle. Positive model dimension and a
nonempty manifold give an actual unit vector by true metric normalization.
Actual joint Ricci continuity then yields an attained real infimum for every
Ricci sign. A separately named dimension-zero completion is explicitly a
completion, not a claim that the empty set has a greatest real lower bound.
Original model norms, charted space and tangent topology remain unchanged.
No unit-compactness, minimum or curvature profile is assumed.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelUnitTangentCompactness

open ChartGramTransition BasisChartCoordinates ChartTangentFieldTransport FiniteModelRicciLowerInfimum
open FiniteModelRicciContraction FiniteModelRicciJointContinuity
open FiniteChartSmoothPartition RiemannianVolumeGluing
open NumStability.Analysis.Geometry.CompactMetricEllipsoids

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

omit [FiniteDimensional ℝ E] [T2Space M] in
set_option backward.isDefEq.respectTransparency false in
/-- Above a genuine compact set contained in an actual chart, the actual
metric-unit tangent set is compact by actual Gram ellipsoids and inverse frame. -/
@[nolint unusedArguments]
theorem metricUnitTangents_over_compact_isCompact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ E) (a : M) (K : Set M) (hK : IsCompact K)
    (hsub : K ⊆ (chartAt E a).source) :
    IsCompact (metricUnitTangents g ∩ (π E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) ⁻¹' K) := by
  let H : M → Matrix ι ι ℝ := fun p => basisCoordinateMetric g e a (e.equivFunL ((chartAt E a) p))
  have hm (p : M) (hp : p ∈ K) : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source (hsub hp)
  have hH : ContinuousOn H K :=
    (basisCoordinateMetric_contDiffOn g e a).continuousOn.comp
      (e.equivFunL.continuous.comp_continuousOn ((chartAt E a).continuousOn.mono hsub)) hm
  have hpos : ∀ p ∈ K, (H p).PosDef :=
    fun p hp => basisCoordinateMetric_posDef g e a _ (hm p hp)
  let lift : M × (ι → ℝ) → TotalSpace E (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    fun z => TotalSpace.mk' E z.1 (basisChartLift e a (fun _ => z.2) z.1)
  let τ := trivializationAt E (TangentSpace (𝓘(ℝ, E))) a
  have hpre : Continuous (fun z : M × (ι → ℝ) => (z.1, e.equivFunL.symm z.2)) :=
    continuous_fst.prodMk (e.equivFunL.symm.continuous.comp continuous_snd)
  have hlift : ContinuousOn lift (K ×ˢ (univ : Set (ι → ℝ))) := by
    have hτ : ContinuousOn
        (fun z : M × (ι → ℝ) => TotalSpace.mk' E z.1 (τ.symm z.1 (e.equivFunL.symm z.2)))
        (K ×ˢ (univ : Set (ι → ℝ))) :=
      τ.continuousOn_symm.comp hpre.continuousOn (fun z hz => ⟨hsub hz.1, mem_univ _⟩)
    apply hτ.congr
    intro z hz
    apply congrArg (TotalSpace.mk' E z.1)
    change inverseChartDerivative (E := E) a z.1 (e.equivFunL.symm z.2) =
      τ.symm z.1 (e.equivFunL.symm z.2)
    rw [inverseChartDerivative_eq_symmL a z.1 (hsub hz.1)]
    exact Trivialization.symmL_apply (R := ℝ) τ (hsub hz.1) _
  have hmetric (p : M) (hp : p ∈ K) (w : ι → ℝ) :
      g.inner p (basisChartLift e a (fun _ => w) p) (basisChartLift e a (fun _ => w) p) =
        quadratic H p w := by
    rw [metric_pairing_basisCoordinates g e a p (hsub hp),
      basisReadout_basisChartLift e a p (hsub hp)]
    rfl
  have heq : metricUnitTangents g ∩
      (π E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) ⁻¹' K = lift '' unitEllipsoids H K := by
    ext z
    constructor
    · intro hz
      refine ⟨(z.proj, basisReadout e a z.proj z.2), ⟨hz.2, ?_⟩, ?_⟩
      · change basisReadout e a z.proj z.2 ⬝ᵥ
          (basisCoordinateMetric g e a (e.equivFunL ((chartAt E a) z.proj)) *ᵥ
            basisReadout e a z.proj z.2) = 1
        rw [← metric_pairing_basisCoordinates g e a z.proj (hsub hz.2) z.2 z.2]
        exact hz.1
      · have hv : basisChartLift e a (fun _ => basisReadout e a z.proj z.2) z.proj = z.2 := by
          change inverseChartDerivative (E := E) a z.proj
            (e.equivFunL.symm (e.equivFunL (chartReadout (E := E) a z.proj z.2))) = z.2
          rw [e.equivFunL.symm_apply_apply, inverseChartDerivative_chartReadout a z.proj (hsub hz.2)]
        change TotalSpace.mk' E z.proj _ = z
        rw [hv]
    · rintro ⟨⟨p, w⟩, hz, rfl⟩
      exact ⟨(hmetric p hz.1 w).trans hz.2, hz.1⟩
  rw [heq]
  exact (isCompact_unitEllipsoids H K hK hH hpos).image_of_continuousOn
    (hlift.mono (fun z hz => ⟨hz.1, mem_univ _⟩))

variable [CompactSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- The actual metric-unit tangent bundle over the compact manifold is compact;
actual finite subordinate chart supports give a genuine compact cover. -/
theorem metricUnitTangents_isCompact : IsCompact (metricUnitTangents g) := by
  let C := selectedChartCover (E := E) (M := M)
  let K : Fin C.count → Set M := fun i => tsupport (finiteChartPartition C i)
  have hK (i : Fin C.count) : IsCompact (K i) := (isClosed_tsupport _).isCompact
  have hsub (i : Fin C.count) : K i ⊆ (chartAt E (C.center i)).source :=
    finiteChartPartition_subordinate C i
  have hcover : metricUnitTangents g = ⋃ i : Fin C.count,
      metricUnitTangents g ∩ (π E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) ⁻¹' K i := by
    ext z
    constructor
    · intro hz
      have hsum : (∑ i : Fin C.count, finiteChartPartition C i z.proj) ≠ 0 := by
        rw [finiteChartPartition_sum_eq_one C z.proj]
        exact one_ne_zero
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      exact mem_iUnion.mpr ⟨i, hz, subset_tsupport _ hi⟩
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact hi.1
  rw [hcover]
  exact isCompact_iUnion (fun i => metricUnitTangents_over_compact_isCompact g
    (Module.finBasis ℝ E) (C.center i) (K i) (hK i) (hsub i))

omit [T2Space M] [CompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- Positive model dimension and an actual basepoint give a genuine metric-unit
tangent, by nonzero original-model vectors and true metric normalization. -/
theorem metricUnitTangents_nonempty [Nonempty M] (hdim : 0 < Module.finrank ℝ E) :
    (metricUnitTangents g).Nonempty := by
  obtain ⟨u, hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := E)).mp hdim
  let p : M := Classical.choice inferInstance
  have hu' : (u : TangentSpace (𝓘(ℝ, E)) p) ≠ 0 := hu
  refine ⟨TotalSpace.mk' E p ((Real.sqrt (g.inner p u u))⁻¹ • u), ?_⟩
  exact metric_unit_normalize g p u hu'

omit [T2Space M] [CompactSpace M] in
/-- A dimension-zero model has no actual metric-unit tangent. This empty-set
fact is distinct from the separately labelled completed constant below. -/
theorem metricUnitTangents_eq_empty_of_finrank_zero (hdim : Module.finrank ℝ E = 0) :
    metricUnitTangents g = ∅ := by
  let : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hdim
  exact metricUnitTangents_eq_empty_of_subsingleton g

omit [CompactSpace M] in
/-- In positive dimension the actual unit Ricci value set is nonempty. -/
theorem unitRicciValues_nonempty [Nonempty M] (hdim : 0 < Module.finrank ℝ E) :
    (unitRicciValues g).Nonempty :=
  (metricUnitTangents_nonempty g hdim).image (tangentRicciQuadratic g)

/-- Actual joint Ricci continuity sends the actual compact unit tangent set
to a compact real value set, with no sign restriction on Ricci. -/
theorem unitRicciValues_isCompact : IsCompact (unitRicciValues g) :=
  (metricUnitTangents_isCompact g).image (tangentRicciQuadratic_continuous g)

/-- The actual unit Ricci values are bounded below for every metric and every
sign of Ricci; positivity is not a premise of this compactness conclusion. -/
theorem unitRicciValues_bddBelow : BddBelow (unitRicciValues g) :=
  (unitRicciValues_isCompact g).bddBelow

/-- The literal actual real Ricci infimum is attained in positive dimension. -/
theorem ricciLowerInfimum_mem [Nonempty M] (hdim : 0 < Module.finrank ℝ E) :
    ricciLowerInfimum g ∈ unitRicciValues g :=
  (unitRicciValues_isCompact g).sInf_mem (unitRicciValues_nonempty g hdim)

set_option backward.isDefEq.respectTransparency false in
/-- An actual metric-unit tangent realizes the actual unaveraged Ricci
infimum, for positive dimension and every Ricci sign. -/
theorem exists_unit_minimizer [Nonempty M] (hdim : 0 < Module.finrank ℝ E) :
    ∃ p : M, ∃ v : TangentSpace (𝓘(ℝ, E)) p,
      g.inner p v v = 1 ∧ ricci g p v v = ricciLowerInfimum g := by
  obtain ⟨z, hz, heq⟩ := ricciLowerInfimum_mem g hdim
  exact ⟨z.proj, z.2, hz, heq⟩

/-- Explicitly labelled completion: dimension zero is assigned zero;
positive dimension uses the actual attained unit-tangent real infimum.
This does not assert a greatest real lower bound for the empty unit set. -/
def completedRicciLowerConstant : ℝ :=
  if Module.finrank ℝ E = 0 then 0 else ricciLowerInfimum g

omit [CompactSpace M] in
/-- The zero-dimensional value is an explicit completion branch. -/
theorem completedRicciLowerConstant_of_finrank_zero (hdim : Module.finrank ℝ E = 0) :
    completedRicciLowerConstant g = 0 := by
  simp only [completedRicciLowerConstant, hdim, ite_true]

omit [CompactSpace M] in
/-- In positive dimension the completion is the literal actual infimum. -/
theorem completedRicciLowerConstant_of_finrank_pos (hdim : 0 < Module.finrank ℝ E) :
    completedRicciLowerConstant g = ricciLowerInfimum g := by
  simp only [completedRicciLowerConstant, ite_eq_right (Nat.ne_of_gt hdim)]

set_option backward.isDefEq.respectTransparency false in
/-- The explicitly completed constant has the genuine attained-unit meaning
in positive dimension, without a positivity-of-Ricci hypothesis. -/
theorem exists_unit_completed_minimizer [Nonempty M] (hdim : 0 < Module.finrank ℝ E) :
    ∃ p : M, ∃ v : TangentSpace (𝓘(ℝ, E)) p,
      g.inner p v v = 1 ∧ ricci g p v v = completedRicciLowerConstant g := by
  rw [completedRicciLowerConstant_of_finrank_pos g hdim]
  exact exists_unit_minimizer g hdim

end NumStability.Geometry.Manifold.FiniteModelUnitTangentCompactness
