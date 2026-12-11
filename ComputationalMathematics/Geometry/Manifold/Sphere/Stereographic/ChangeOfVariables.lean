import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.RadialCoordinates
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Radial stereographic change of variables

The positive radial chart has the derived absolute Jacobian. Actual product Haar transport and change of variables retain every coordinate and the genuine excluded-ray domain; no sphere law is assumed.
-/

noncomputable section

namespace NumStability.Geometry.Sphere.Stereographic.Radial

open MeasureTheory Module Set
open scoped InnerProductSpace ENNReal
open NumStability.Geometry.Sphere.Stereographic
open NumStability.Geometry.Sphere.Stereographic.Radial
open NumStability.Geometry.Sphere.Stereographic.Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (p : E)

/-- The Borel σ-algebra on the orthogonal complement `(ℝ ∙ p)ᗮ`. -/
local instance orthogonalComplementMeasurableSpace : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
local instance : BorelSpace (ℝ ∙ p)ᗮ := ⟨rfl⟩
/-- The Borel σ-algebra on the radial coordinate space `RadialCoordinates p`. -/
local instance : MeasurableSpace (RadialCoordinates p) := borel (RadialCoordinates p)
local instance : BorelSpace (RadialCoordinates p) := ⟨rfl⟩

/-- The actual L2 product-coordinate measure, derived from real and genuine
canonical perpendicular Haar measure. -/
def radialL2Measure : Measure (RadialCoordinates p) :=
  Measure.map (WithLp.toLp 2)
    ((volume : Measure ℝ).prod (perpendicularVolume p))

/-- Actual orthonormal coordinate isometry from the L2 product to E. -/
def ambientCoordinateEquiv {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) : RadialCoordinates p ≃ₗᵢ[ℝ] E :=
  (radialFrame p b).repr.trans c.repr.symm

set_option backward.isDefEq.respectTransparency false in
/-- The product measure normalization is DERIVED from actual product bases. -/
theorem radialL2Measure_eq_basisHaar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [_measurableE : MeasurableSpace E] [_borelE : BorelSpace E] (p : E) {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) :
    radialL2Measure p = (radialFrame p b).toBasis.addHaar := by
  let v := (OrthonormalBasis.singleton Unit ℝ).toBasis.prod b.toBasis
  have hb : b.toBasis.addHaar = perpendicularVolume p := b.addHaar_eq_volume
  have hr : (OrthonormalBasis.singleton Unit ℝ).toBasis.addHaar =
      (volume : Measure ℝ) := (OrthonormalBasis.singleton Unit ℝ).addHaar_eq_volume
  have hv : v.addHaar = (volume : Measure ℝ).prod (perpendicularVolume p) := by
    rw [Basis.prod_addHaar, hr, hb]
  have hm := Basis.map_addHaar v
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (ℝ ∙ p)ᗮ).symm
  have hB : v.map
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (ℝ ∙ p)ᗮ).symm.toLinearEquiv =
      (radialFrame p b).toBasis := by
    simp only [radialFrame, OrthonormalBasis.prod, Basis.toBasis_toOrthonormalBasis]
    rfl
  rw [hB, hv] at hm
  exact hm

set_option backward.isDefEq.respectTransparency false in
theorem ambientCoordinateEquiv_frame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [_finiteDimensionalE : FiniteDimensional ℝ E] [_measurableE : MeasurableSpace E] [_borelE : BorelSpace E] (p : E) {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (i : Unit ⊕ Fin k) :
    ambientCoordinateEquiv p b c (radialFrame p b i) = c i := by
  simp [ambientCoordinateEquiv]

set_option backward.isDefEq.respectTransparency false in
/-- Full product-Haar transport, not an assumed volume normalization. -/
theorem map_ambientCoordinateEquiv {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) :
    Measure.map (ambientCoordinateEquiv p b c) (radialL2Measure p) =
      (volume : Measure E) := by
  rw [radialL2Measure_eq_basisHaar p b]
  have hb : (radialFrame p b).toBasis.map
      (ambientCoordinateEquiv p b c).toLinearEquiv = c.toBasis := by
    ext i
    exact ambientCoordinateEquiv_frame p b c i
  have hm := Basis.map_addHaar (radialFrame p b).toBasis
    (ambientCoordinateEquiv p b c).toContinuousLinearEquiv
  change Measure.map (ambientCoordinateEquiv p b c) (radialFrame p b).toBasis.addHaar =
    ((radialFrame p b).toBasis.map (ambientCoordinateEquiv p b c).toLinearEquiv).addHaar at hm
  rw [hb] at hm
  exact hm.trans c.addHaar_eq_volume

/-- Ordinary endomorphism on E, so the pinned E-to-E COV theorem applies. -/
def coordinateRadialMap {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (x : E) : E :=
  radialStereo p ((ambientCoordinateEquiv p b c).symm x)

/-- The derivative of `coordinateRadialMap p b c` at `x`: the radial differential at the
radial coordinates of `x`, composed with the inverse coordinate isometry. -/
def coordinateDifferential {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (x : E) : E →L[ℝ] E :=
  (radialDifferential p ((ambientCoordinateEquiv p b c).symm x)).comp
    (ambientCoordinateEquiv p b c).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The points of `E` whose radial coordinate (the first component under the inverse
coordinate isometry) is positive. -/
def coordinatePositive {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) : Set E :=
  {x | 0 < ((ambientCoordinateEquiv p b c).symm x).fst}

theorem hasFDerivAt_coordinateRadialMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [_finiteDimensionalE : FiniteDimensional ℝ E] [_measurableE : MeasurableSpace E] [_borelE : BorelSpace E] (p : E) {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (x : E) :
    HasFDerivAt (coordinateRadialMap p b c) (coordinateDifferential p b c x) x := by
  exact (hasFDerivAt_radialStereo p ((ambientCoordinateEquiv p b c).symm x)).comp x
    (ambientCoordinateEquiv p b c).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt

set_option backward.isDefEq.respectTransparency false in
theorem toMatrix_coordinateDifferential {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (x : E) :
    LinearMap.toMatrix c.toBasis c.toBasis (coordinateDifferential p b c x).toLinearMap =
      radialCoordinateMatrix p b c ((ambientCoordinateEquiv p b c).symm x) := by
  let z := (ambientCoordinateEquiv p b c).symm x
  have hfd : fderiv ℝ (radialStereo p) z = radialDifferential p z :=
    (hasFDerivAt_radialStereo p z).fderiv
  ext i j
  have hj : (ambientCoordinateEquiv p b c).symm (c j) = radialFrame p b j := by
    rw [← ambientCoordinateEquiv_frame p b c j, LinearIsometryEquiv.symm_apply_apply]
  simp only [radialCoordinateMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
  change c.toBasis.repr
      (radialDifferential p z ((ambientCoordinateEquiv p b c).symm (c j))) i =
    c.toBasis.repr (fderiv ℝ (radialStereo p) z (radialFrame p b j)) i
  rw [hj, hfd]

/-- The determinant is the actual derivative endomorphism determinant. -/
theorem abs_det_coordinateDifferential {k : ℕ} (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (x : E) :
    |(coordinateDifferential p b c x).det| =
      |((ambientCoordinateEquiv p b c).symm x).fst| ^ k *
        chartDensity k ((ambientCoordinateEquiv p b c).symm x).snd := by
  change |LinearMap.det (coordinateDifferential p b c x).toLinearMap| = _
  rw [← LinearMap.det_toMatrix c.toBasis, toMatrix_coordinateDifferential p b c x]
  exact abs_det_radialCoordinateMatrix p hp b c _

theorem coordinatePositive_measurable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [_finiteDimensionalE : FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : E) {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) : MeasurableSet (coordinatePositive p b c) := by
  exact measurableSet_lt measurable_const
    (((WithLp.fstL 2 ℝ ℝ (ℝ ∙ p)ᗮ).continuous.comp
      (ambientCoordinateEquiv p b c).symm.continuous).measurable)

theorem coordinateRadialMap_injOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [_finiteDimensionalE : FiniteDimensional ℝ E] [_measurableE : MeasurableSpace E] [_borelE : BorelSpace E] (p : E) {k : ℕ} (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) :
    Set.InjOn (coordinateRadialMap p b c) (coordinatePositive p b c) := by
  intro x hx y hy hxy
  apply (ambientCoordinateEquiv p b c).symm.injective
  exact radialStereo_injOn_positive p hp hx hy hxy

theorem coordinateRadialMap_image {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [_finiteDimensionalE : FiniteDimensional ℝ E] [_measurableE : MeasurableSpace E] [_borelE : BorelSpace E] (p : E) {k : ℕ} (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) :
    coordinateRadialMap p b c '' coordinatePositive p b c = (nonnegativePoleRay p)ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact radialStereo_not_mem_ray p hp ((ambientCoordinateEquiv p b c).symm x) hx
  · intro hy
    refine ⟨ambientCoordinateEquiv p b c (radialInverse p y), ?_, ?_⟩
    · change 0 < ((ambientCoordinateEquiv p b c).symm
        (ambientCoordinateEquiv p b c (radialInverse p y))).fst
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact norm_pos_iff.mpr (nonzero_of_not_mem_ray p y hy)
    · change radialStereo p ((ambientCoordinateEquiv p b c).symm
        (ambientCoordinateEquiv p b c (radialInverse p y))) = y
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact radialInverse_right p hp y hy

/-- A complete ordinary COV measure identity on the actual positive-radius
image. This is ambient Lebesgue COV, not yet the angular cone-law identity. -/
theorem map_coordinateRadialMap_weighted {k : ℕ} (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) :
    Measure.map (coordinateRadialMap p b c)
      (((volume : Measure E).restrict (coordinatePositive p b c)).withDensity
        (fun x => ENNReal.ofReal
          (|((ambientCoordinateEquiv p b c).symm x).fst| ^ k *
            chartDensity k ((ambientCoordinateEquiv p b c).symm x).snd))) =
      (volume : Measure E).restrict (nonnegativePoleRay p)ᶜ := by
  have hcov := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
    (volume : Measure E) (f := coordinateRadialMap p b c)
    (f' := coordinateDifferential p b c) (coordinatePositive_measurable p b c).nullMeasurableSet
    (fun x hx => (hasFDerivAt_coordinateRadialMap p b c x).hasFDerivWithinAt)
    (coordinateRadialMap_injOn p hp b c)
  simp_rw [abs_det_coordinateDifferential p hp b c] at hcov
  rw [coordinateRadialMap_image p hp b c] at hcov
  exact hcov

end NumStability.Geometry.Sphere.Stereographic.Radial
