import ComputationalMathematics.Geometry.Manifold.RiemannianSegmentWeakEulerLagrange
import ComputationalMathematics.Analysis.Calculus.WeakDerivativeRepresentative

/-!
# Actual coordinate momentum of the constructed Riemannian metric segment

Momentum and force are literal finite sums formed from the actual metric
coefficients and the ordinary a.e. coordinate derivative. Scalar tests times
the standard basis give their exact weak derivative equation. Integrability
is derived from actual coefficient smoothness, actual compact time and the
global Lipschitz derivative bound; no continuity of Q' is assumed. The actual
segment weak equation then supplies every scalar test identity. The genuine
one-dimensional representative theorem constructs an absolutely continuous
momentum representative for each coordinate, with force as its a.e.
derivative. Empty coordinates and degenerate time intervals remain included.
No original Pi/model/tangent norm is changed. Recovering a continuous curve
velocity through the actual inverse metric and proving strong EL/smooth
minimizing-geodesic regularity remain subsequent obligations.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory Function
open scoped Topology Manifold ContDiff ENNReal NNReal Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianSegmentCoordinateMomentum

open BasisChartCoordinates BasisChartDifferentialTransport
open RiemannianMetricSegmentAEDerivative RiemannianCoordinateVariations
open RiemannianSegmentWeakEulerLagrange
open NumStability.Analysis.Calculus.WeakDerivativeRepresentative
open NumStability.Analysis.Calculus.WeakDerivativePrimitives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- The literal velocity differential of the actual kinetic energy. Keeping
both row and column terms avoids assuming symmetry in the test algebra. -/
def coordinateMomentum (e : Module.Basis ι ℝ E) (a : M)
    (Q : ℝ → (ι → ℝ)) (t : ℝ) (i : ι) : ℝ :=
  (∑ j, basisCoordinateMetric g e a (Q t) i j * deriv Q t j) +
    ∑ j, deriv Q t j * basisCoordinateMetric g e a (Q t) j i

/-- The literal position differential of the actual kinetic energy in the
standard direction, using true scalar-entry Frechet derivatives. -/
def coordinateForce (e : Module.Basis ι ℝ E) (a : M)
    (Q : ℝ → (ι → ℝ)) (t : ℝ) (i : ι) : ℝ :=
  ∑ j, ∑ k, deriv Q t j *
    (fderiv ℝ (fun z => basisCoordinateMetric g e a z j k) (Q t)
      ((Pi.single i (1 : ℝ) : ι → ℝ))) * deriv Q t k

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
private theorem metricEntry_contDiffOn (e : Module.Basis ι ℝ E) (a : M) (i j : ι) :
    ContDiffOn ℝ ∞ (fun z => basisCoordinateMetric g e a z i j) (basisChartTarget e a) := by
  have hm := MetricChartDensity.metricChartGram_entry_contMDiffOn g e a i j
  have hi : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (chartAt E a).symm (chartAt E a).target := contMDiffOn_chart_symm (I := 𝓘(ℝ, E))
  have heSmooth : ContDiff ℝ ∞ (e.equivFunL.symm : (ι → ℝ) → E) :=
    e.equivFunL.symm.contDiff
  have he : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := heSmooth.contMDiff.contMDiffOn
  exact (hm.comp (hi.comp he (fun z hz => hz))
    (fun z hz => (chartAt E a).map_target hz)).contDiffOn

/-- True scalar-basis tests identify the actual momentum and force in the
actual first-variation density at every time. -/
theorem firstVariationDensity_scalar_test (e : Module.Basis ι ℝ E) (a : M)
    (Q : ℝ → (ι → ℝ)) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (i : ι) (t : ℝ) :
    firstVariationDensity g e a Q (fun s : ℝ => η s • (Pi.single i (1 : ℝ) : ι → ℝ)) t =
      deriv η t * coordinateMomentum g e a Q t i + η t * coordinateForce g e a Q t i := by
  let b : ι → ℝ := (Pi.single i (1 : ℝ) : ι → ℝ)
  let G := basisCoordinateMetric g e a (Q t)
  let v := deriv Q t
  let D (j k : ι) := fderiv ℝ (fun z => basisCoordinateMetric g e a z j k) (Q t)
  have hd : deriv (fun s => η s • b) t = deriv η t • b :=
    ((hη.differentiable (by simp) t).hasDerivAt.smul_const b).deriv
  have hleft : (∑ j, ∑ k, (deriv η t • b) j * G j k * v k) =
      deriv η t * ∑ k, G i k * v k := by
    calc
      _ = ∑ k, (deriv η t • b) i * G i k * v k :=
        Finset.sum_eq_single i
          (fun j _ hji => by simp [b, hji]) (by simp)
      _ = _ := by
        simp only [Pi.smul_apply, b, Pi.single_eq_same, smul_eq_mul, mul_one]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
  have hright : (∑ j, ∑ k, v j * G j k * (deriv η t • b) k) =
      deriv η t * ∑ j, v j * G j i := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, v j * G j i * (deriv η t • b) i :=
        Finset.sum_eq_single i
          (fun k _ hki => by simp [b, hki]) (by simp)
      _ = _ := by
        simp only [Pi.smul_apply, b, Pi.single_eq_same, smul_eq_mul, mul_one]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hmiddle : (∑ j, ∑ k, v j * D j k (η t • b) * v k) =
      η t * ∑ j, ∑ k, v j * D j k b * v k := by
    simp only [map_smul, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  calc
    _ = (∑ j, ∑ k, (deriv η t • b) j * G j k * v k) +
        (∑ j, ∑ k, v j * D j k (η t • b) * v k) +
        (∑ j, ∑ k, v j * G j k * (deriv η t • b) k) := by
      change (∑ j, ∑ k,
        (deriv (fun s : ℝ => η s • b) t j * G j k * v k +
          v j * D j k (η t • b) * v k +
          v j * G j k * deriv (fun s : ℝ => η s • b) t k)) = _
      simp only [hd, Finset.sum_add_distrib]
    _ = _ := by
      rw [hleft, hmiddle, hright]
      dsimp [coordinateMomentum, coordinateForce, G, v, D, b]
      ring

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary actual Lipschitz coordinates and actual smooth metric entries
derive both momentum and force integrability, without any Q' continuity. -/
theorem coordinateMomentum_force_integrable (e : Module.Basis ι ℝ E) (a : M)
    (Q : ℝ → (ι → ℝ)) (K : ℝ≥0) (hQ : LipschitzWith K Q) (l r : ℝ)
    (hmap : MapsTo Q (Icc l r) (basisChartTarget e a)) (i : ι) :
    IntegrableOn (fun t => coordinateMomentum g e a Q t i) (Icc l r) ∧
      IntegrableOn (fun t => coordinateForce g e a Q t i) (Icc l r) := by
  let μ := volume.restrict (Icc l r)
  have hm (j : ι) : AEStronglyMeasurable (fun t => deriv Q t j) μ :=
    ((measurable_pi_apply j).comp (measurable_deriv Q)).aestronglyMeasurable
  have hb (j : ι) : ∀ᵐ t ∂μ, ‖deriv Q t j‖ ≤ (K : ℝ) :=
    Filter.Eventually.of_forall (fun t =>
      (norm_le_pi_norm (deriv Q t) j).trans (norm_deriv_le_of_lipschitz hQ))
  have hg (j k : ι) : IntegrableOn
      (fun t => basisCoordinateMetric g e a (Q t) j k) (Icc l r) :=
    ((metricEntry_contDiffOn g e a j k).continuousOn.comp
      hQ.continuous.continuousOn hmap).integrableOn_Icc
  have hd (j k : ι) : IntegrableOn (fun t =>
      fderiv ℝ (fun z => basisCoordinateMetric g e a z j k) (Q t)
        ((Pi.single i (1 : ℝ) : ι → ℝ))) (Icc l r) := by
    have hc := (metricEntry_contDiffOn g e a j k).continuousOn_fderiv_of_isOpen
      (basisChartTarget_isOpen e a) (by simp)
    exact ((hc.clm_apply continuousOn_const).comp
      hQ.continuous.continuousOn hmap).integrableOn_Icc
  constructor
  · have hrow := integrable_finsetSum Finset.univ (fun j _ =>
      (hg i j).mul_bdd (hm j) (hb j))
    have hcol := integrable_finsetSum Finset.univ (fun j _ =>
      (hg j i).bdd_mul (hm j) (hb j))
    exact hrow.add hcol
  · exact integrable_finsetSum Finset.univ (fun j _ =>
      integrable_finsetSum Finset.univ (fun k _ =>
        ((hd j k).bdd_mul (hm j) (hb j)).mul_bdd (hm k) (hb k)))

variable [FiniteDimensional ℝ E] [T3Space M] [PreconnectedSpace M] [CompactSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- The actual segment's derived local weak equation produces actual AC
coordinate momentum representatives. Every test identity and all needed
integrability are conclusions of the actual geometric construction. -/
theorem exists_local_absolutelyContinuous_momentum (e : Module.Basis ι ℝ E)
    (x y : M) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ (U : Set ℝ) (Q : ℝ → (ι → ℝ)) (K : ℝ≥0) (δ : ℝ),
      IsOpen U ∧ t₀ ∈ U ∧ U ⊆ Ioo (0 : ℝ) 1 ∧ LipschitzWith K Q ∧ 0 < δ ∧
      Metric.ball (Q t₀) δ ⊆ basisChartTarget e (segmentCurve g x y t₀) ∧
      (∀ s ∈ U, Q s ∈ Metric.ball (Q t₀) δ ∧
        basisInverseChart e (segmentCurve g x y t₀) (Q s) = segmentCurve g x y s) ∧
      ∀ l r : ℝ, l ≤ r → Icc l r ⊆ U → ∀ i : ι,
        IntegrableOn (fun t => coordinateMomentum g e (segmentCurve g x y t₀) Q t i) (Icc l r) ∧
        IntervalIntegrable (fun t => coordinateForce g e (segmentCurve g x y t₀) Q t i)
          volume l r ∧
        (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo l r →
          (∫ t, deriv η t * coordinateMomentum g e (segmentCurve g x y t₀) Q t i) =
            -(∫ t, η t * coordinateForce g e (segmentCurve g x y t₀) Q t i)) ∧
        ∃ c : ℝ,
          (∀ᵐ t, t ∈ Ioo l r → coordinateMomentum g e (segmentCurve g x y t₀) Q t i =
            c + ∫ s in l..t, coordinateForce g e (segmentCurve g x y t₀) Q s i) ∧
          AbsolutelyContinuousOnInterval
            (fun t => c + ∫ s in l..t, coordinateForce g e (segmentCurve g x y t₀) Q s i) l r ∧
          (∀ᵐ t, t ∈ uIcc l r → HasDerivAt
            (fun t => c + ∫ s in l..t, coordinateForce g e (segmentCurve g x y t₀) Q s i)
              (coordinateForce g e (segmentCurve g x y t₀) Q t i) t) := by
  obtain ⟨U, Q, K, δ, hU, htU, hU01, hQ, hδ, hBT, hrecover, hEL⟩ :=
    exists_local_weakEulerLagrange_coordinates g e x y t₀ ht₀
  refine ⟨U, Q, K, δ, hU, htU, hU01, hQ, hδ, hBT, hrecover, ?_⟩
  intro l r hlr hsub i
  let a := segmentCurve g x y t₀
  let P : ℝ → ℝ := fun t => coordinateMomentum g e a Q t i
  let F : ℝ → ℝ := fun t => coordinateForce g e a Q t i
  have hmap : MapsTo Q (Icc l r) (basisChartTarget e a) :=
    fun t ht => hBT (hrecover t (hsub ht)).1
  obtain ⟨hP, hFi⟩ := coordinateMomentum_force_integrable g e a Q K hQ l r hmap i
  have hF : IntervalIntegrable F volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr hFi
  have hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo l r → (∫ t, deriv η t * P t) = -(∫ t, η t * F t) := by
    intro η hη hηc hηsupp
    let φ : ℝ → (ι → ℝ) := fun t => η t • (Pi.single i (1 : ℝ) : ι → ℝ)
    have hφ : ContDiff ℝ ∞ φ := hη.smul contDiff_const
    have hφsupp : tsupport φ ⊆ Ioo l r :=
      (tsupport_smul_subset_left η (fun _ => (Pi.single i (1 : ℝ) : ι → ℝ))).trans hηsupp
    have hz := (hEL l r hlr hsub φ hφ hφsupp).2.2.2
    have hηdC : Continuous (deriv η) := (contDiff_infty_iff_deriv.mp hη).2.continuous
    have hηdP : IntegrableOn (fun t => deriv η t * P t) (Icc l r) := by
      have hi := hP.mul_of_top_right
        (hηdC.memLp_top_of_hasCompactSupport hηc.deriv (volume.restrict (Icc l r)))
      simpa only [Pi.mul_apply] using! hi
    have hηF : IntegrableOn (fun t => η t * F t) (Icc l r) := by
      have hi := hFi.mul_of_top_right
        (hη.continuous.memLp_top_of_hasCompactSupport hηc (volume.restrict (Icc l r)))
      simpa only [Pi.mul_apply] using! hi
    have he : (∫ t in Icc l r, firstVariationDensity g e a Q φ t) =
        ∫ t in Icc l r, deriv η t * P t + η t * F t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t =>
        firstVariationDensity_scalar_test g e a Q η hη i t
    rw [he, integral_add hηdP hηF] at hz
    have hleft : (∫ t in Icc l r, deriv η t * P t) = ∫ t, deriv η t * P t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
        have hnt : t ∉ tsupport (deriv η) := fun h =>
          ht ⟨(hηsupp (tsupport_deriv_subset h)).1.le,
            (hηsupp (tsupport_deriv_subset h)).2.le⟩
        simp only [image_eq_zero_of_notMem_tsupport hnt, zero_mul])
    have hright : (∫ t in Icc l r, η t * F t) = ∫ t, η t * F t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
        have hnt : t ∉ tsupport η := fun h => ht ⟨(hηsupp h).1.le, (hηsupp h).2.le⟩
        simp only [image_eq_zero_of_notMem_tsupport hnt, zero_mul])
    rw [hleft, hright] at hz
    linarith
  refine ⟨hP, hF, hw, ?_⟩
  rcases hlr.eq_or_lt with hsame | hlt
  · subst r
    obtain ⟨hAC, hAE⟩ := intervalPrimitive_absolutelyContinuous_ae_hasDerivAt F l l hF
    refine ⟨0, ?_, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun t ht => (not_lt_of_ge ht.1.le ht.2).elim
    · simpa only [zero_add] using hAC
    · simpa only [zero_add] using hAE
  · exact exists_absolutelyContinuous_representative_of_weakDerivative P F l r hlt hP hF hw

end NumStability.Geometry.Manifold.RiemannianSegmentCoordinateMomentum
