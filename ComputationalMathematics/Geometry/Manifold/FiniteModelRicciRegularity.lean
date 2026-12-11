import ComputationalMathematics.Geometry.Manifold.FiniteModelRicciContraction

/-!
# Actual Ricci coefficient and smooth-section regularity

The actual coordinate curvature is smooth. Its finite trace
sum is therefore smooth, and the proved actual trace/point-value formulas
identify it with actual Ricci. The metric-derived coefficient matrix is tied
to the actual inverse-chart tangent frame; every coefficient is smooth on the
actual target. Actual smooth tangent sections give a smooth scalar Ricci
pairing, using actual chart composition and the proved readout identities.
Original model/charted-space/tangent structures remain unchanged in all finite
dimensions, including zero. No Ricci profile, lower bound, joint tangent-bundle
continuity theorem, Bochner or heat assertion is assumed or claimed here.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelRicciRegularity

open NumStability.Analysis.Geometry
open CoordinateKoszul CoordinateCurvature CoordinateCurvaturePointValues CoordinateRicciContraction
open BasisChartCoordinates BasisConnectionLaws FiniteModelRicciContraction

section FiniteTrace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual finite trace evaluated on coordinate fields, without dependent
point-membership parameters. The trace identity is proved below. -/
private def curvatureTrace (G : CoordinateVector ι → Matrix ι ι ℝ)
    (V W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι) : ℝ :=
  ∑ i, coordinateCurvature G (fun _ => Pi.single i 1) V W p i

set_option backward.isDefEq.respectTransparency false in
private theorem curvatureTrace_contDiffOn (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ p ∈ S, (G p).PosDef) (V W : CoordinateVector ι → CoordinateVector ι)
    (hV : ContDiffOn ℝ ∞ V S) (hW : ContDiffOn ℝ ∞ W S) :
    ContDiffOn ℝ ∞ (curvatureTrace G V W) S := by
  exact ContDiffOn.sum (s := Finset.univ) (fun i _ => contDiffOn_pi.mp
    (coordinateCurvature_contDiffOn G S hS hG hpos (fun _ => Pi.single i 1)
      V W contDiffOn_const hV hW) i)

set_option backward.isDefEq.respectTransparency false in
private theorem curvatureTrace_eq_coordinateRicci
    (G : CoordinateVector ι → Matrix ι ι ℝ) (S : Set (CoordinateVector ι))
    (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ p ∈ S, (G p).PosDef)
    (V W : CoordinateVector ι → CoordinateVector ι)
    (hV : ContDiffOn ℝ ∞ V S) (hW : ContDiffOn ℝ ∞ W S)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    curvatureTrace G V W p = coordinateRicci G S hS hG hpos p hp (V p) (W p) := by
  rw [curvatureTrace, coordinateRicci_eq_sum G S hS hG hpos p hp (V p) (W p)]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x : CoordinateVector ι => x i)
    (coordinateCurvature_eq_const G S hS hG hpos (fun _ => Pi.single i 1)
      V W contDiffOn_const hV hW p hp)

end FiniteTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

section Coefficients
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual metric-derived Ricci coefficients in the genuine fixed-basis
chart frame. The actual tangent trace binding is a theorem below. -/
def basisRicciMatrix (e : Module.Basis ι ℝ E) (a : M) (z : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => curvatureTrace (basisCoordinateMetric g e a)
    (fun _ => Pi.single i 1) (fun _ => Pi.single j 1) z)

set_option backward.isDefEq.respectTransparency false in
/-- Every actual Ricci coefficient is smooth on the actual basis chart target. -/
theorem basisRicciMatrix_contDiffOn (e : Module.Basis ι ℝ E) (a : M) :
    ContDiffOn ℝ ∞ (basisRicciMatrix g e a) (basisChartTarget e a) := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  exact curvatureTrace_contDiffOn (basisCoordinateMetric g e a) (basisChartTarget e a)
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (fun z hz => basisCoordinateMetric_posDef g e a z hz)
    (fun _ => Pi.single i 1) (fun _ => Pi.single j 1) contDiffOn_const contDiffOn_const

set_option backward.isDefEq.respectTransparency false in
/-- Continuity of the actual Ricci coefficients follows from their proved
smoothness, including the empty coefficient matrix. -/
theorem basisRicciMatrix_continuousOn (e : Module.Basis ι ℝ E) (a : M) :
    ContinuousOn (basisRicciMatrix g e a) (basisChartTarget e a) :=
  (basisRicciMatrix_contDiffOn g e a).continuousOn

variable [FiniteDimensional ℝ E] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- The actual smooth coefficient matrix evaluates actual unaveraged Ricci
on the actual inverse-chart frame, rather than a supplied coefficient profile. -/
theorem basisRicciMatrix_eq_ricci (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (i j : ι) :
    basisRicciMatrix g e a (e.equivFunL ((chartAt E a) p)) i j =
      ricci g p (basisChartLift e a (fun _ => Pi.single i 1) p)
        (basisChartLift e a (fun _ => Pi.single j 1) p) := by
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  rw [ricci_eq_coordinateRicci g e a p hp,
    basisReadout_basisChartLift e a p hp, basisReadout_basisChartLift e a p hp]
  exact curvatureTrace_eq_coordinateRicci (basisCoordinateMetric g e a)
    (basisChartTarget e a) (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (fun z hz => basisCoordinateMetric_posDef g e a z hz)
    (fun _ => Pi.single i 1) (fun _ => Pi.single j 1) contDiffOn_const contDiffOn_const
    (e.equivFunL ((chartAt E a) p)) hz

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth sections on a chart source have an actually smooth scalar
Ricci pairing there; all coordinate fields and chart maps are the actual ones. -/
theorem ricci_pairing_contMDiffOn (e : Module.Basis ι ℝ E) (a : M)
    (V W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hV : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (V p)) (chartAt E a).source)
    (hW : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (W p)) (chartAt E a).source) :
    ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ (fun p => ricci g p (V p) (W p))
      (chartAt E a).source := by
  have hcv := basisCoordinateField_contDiffOn e a V hV
  have hcw := basisCoordinateField_contDiffOn e a W hW
  have ht := curvatureTrace_contDiffOn (basisCoordinateMetric g e a) (basisChartTarget e a)
    (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (fun z hz => basisCoordinateMetric_posDef g e a z hz)
    (basisCoordinateField e a V) (basisCoordinateField e a W) hcv hcw
  have hc : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, ι → ℝ)) ∞
      (fun p : M => e.equivFunL ((chartAt E a) p)) (chartAt E a).source := by
    have he : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, ι → ℝ)) ∞
        e.equivFunL (chartAt E a).target := e.equivFunL.contDiff.contMDiff.contMDiffOn
    exact he.comp (contMDiffOn_chart (I := 𝓘(ℝ, E)))
      (fun p hp => (chartAt E a).map_source hp)
  have hm : MapsTo (fun p : M => e.equivFunL ((chartAt E a) p))
      (chartAt E a).source (basisChartTarget e a) := by
    intro p hp
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  apply (ht.contMDiffOn.comp hc hm).congr
  intro p hp
  rw [ricci_eq_coordinateRicci g e a p hp,
    ← basisCoordinateField_at_chart e a p hp V,
    ← basisCoordinateField_at_chart e a p hp W]
  exact (curvatureTrace_eq_coordinateRicci (basisCoordinateMetric g e a)
    (basisChartTarget e a) (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
    (fun z hz => basisCoordinateMetric_posDef g e a z hz)
    (basisCoordinateField e a V) (basisCoordinateField e a W) hcv hcw
    (e.equivFunL ((chartAt E a) p)) (hm hp)).symm

end Coefficients

variable [FiniteDimensional ℝ E] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine globally smooth tangent fields have a globally smooth actual
Ricci pairing, by the proved local formulas on actual chart sources. -/
theorem ricci_pairing_contMDiff (V W : SmoothTangentField (𝓘(ℝ, E)) M) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ (fun p => ricci g p (V p) (W p)) := by
  intro p
  have hp := mem_chart_source E p
  have hlocal := ricci_pairing_contMDiffOn g (Module.finBasis ℝ E) p V W
    V.contMDiff.contMDiffOn W.contMDiff.contMDiffOn
  exact (hlocal p hp).contMDiffAt ((chartAt E p).open_source.mem_nhds hp)

/-- The actual Ricci pairing of globally smooth sections is continuous. -/
theorem ricci_pairing_continuous (V W : SmoothTangentField (𝓘(ℝ, E)) M) :
    Continuous (fun p => ricci g p (V p) (W p)) :=
  (ricci_pairing_contMDiff g V W).continuous

set_option backward.isDefEq.respectTransparency false in
/-- The actual unaveraged Ricci quadratic function along a genuine smooth
tangent section is smooth, with no curvature-bound hypothesis. -/
theorem ricciQuadratic_contMDiff (V : SmoothTangentField (𝓘(ℝ, E)) M) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ (fun p => ricciQuadratic g p (V p)) :=
  ricci_pairing_contMDiff g V V

end NumStability.Geometry.Manifold.FiniteModelRicciRegularity
