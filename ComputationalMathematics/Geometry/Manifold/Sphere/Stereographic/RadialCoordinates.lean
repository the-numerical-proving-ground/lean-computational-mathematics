import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.RadialDifferential

/-!
# Positive radial stereographic coordinates and literal angular cones

The actual radial map is injective for positive radius and has image equal to
the complement of the full nonnegative pole ray. Its inverse has the actual
ambient norm as radial coordinate and the explicit perpendicular projection
formula as angular coordinate. The omitted ray is null for ordinary ambient
Haar measure only when the ambient dimension is at least two.

Angular cone identities hold for every sphere subset using actual set images;
no measurable-set restriction or outer-measure preimage assertion is inserted.
The algebraic inverse results retain the one-dimensional endpoint. This module
asserts no change-of-variables, probability law or isoperimetric comparison.
-/

noncomputable section

namespace NumStability.Geometry.Sphere.Stereographic.Radial

open Metric Set MeasureTheory Module
open scoped InnerProductSpace
open NumStability.Geometry.Sphere.Stereographic.Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Includes the origin; the rho>0 chart omits this NONNEGATIVE pole ray. -/
def nonnegativePoleRay (p : E) : Set E := {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • p}

/-- Total algebraic inverse-coordinate expression. The geometric inverse
identities are proved only on the actual positive-radius chart image. -/
def inversePerp (p x : E) : (ℝ ∙ p)ᗮ :=
  (2 / (‖x‖ - inner ℝ p x)) • (ℝ ∙ p)ᗮ.orthogonalProjectionOnto x

/-- The radial coordinates of `x`: its norm paired with the inverse stereographic coordinate
`inversePerp p x`. -/
def radialInverse (p x : E) : RadialCoordinates p :=
  WithLp.toLp 2 (‖x‖, inversePerp p x)

/-- Normalized actual ambient point as an actual sphere value, with no default
choice at zero. -/
def normalizedPoint (x : E) (hx : x ≠ 0) : sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

theorem norm_radialStereo (p : E) (hp : ‖p‖ = 1)
    (z : RadialCoordinates p) (hz : 0 < z.fst) : ‖radialStereo p z‖ = z.fst := by
  have hf := stereoInvFunAux_mem hp z.snd.property
  rw [mem_sphere, dist_zero_right] at hf
  simp only [radialStereo, norm_smul, Real.norm_eq_abs, abs_of_pos hz, hf, mul_one]

theorem normalized_radialStereo (p : E) (hp : ‖p‖ = 1)
    (z : RadialCoordinates p) (hz : 0 < z.fst) :
    ‖radialStereo p z‖⁻¹ • radialStereo p z = stereoInvFunAux p (z.snd : E) := by
  rw [norm_radialStereo p hp z hz, radialStereo, smul_smul, inv_mul_cancel₀ hz.ne', one_smul]

theorem radialStereo_not_mem_ray (p : E) (hp : ‖p‖ = 1)
    (z : RadialCoordinates p) (hz : 0 < z.fst) :
    radialStereo p z ∉ nonnegativePoleRay p := by
  rintro ⟨t, ht, he⟩
  have hnorm := congrArg norm he
  rw [norm_radialStereo p hp z hz, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht, hp, mul_one] at hnorm
  have htpos : 0 < t := hnorm ▸ hz
  have hnormalized : stereoInvFunAux p (z.snd : E) = p := by
    rw [← normalized_radialStereo p hp z hz, he]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, hp, mul_one,
      smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
  apply stereoInvFun_ne_north_pole hp z.snd
  exact Subtype.ext hnormalized

theorem nonzero_of_not_mem_ray (p x : E) (hx : x ∉ nonnegativePoleRay p) : x ≠ 0 := by
  intro h
  apply hx
  exact ⟨0, le_rfl, by simp [h]⟩

/-- Positive inverse denominator follows from the actual strict Cauchy-Schwarz
criterion, not a supplied inverse-domain oracle. -/
theorem inverse_denominator_pos (p : E) (hp : ‖p‖ = 1) (x : E)
    (hx : x ∉ nonnegativePoleRay p) : 0 < ‖x‖ - inner ℝ p x := by
  apply sub_pos.mpr
  have hn : ‖x‖ • p ≠ ‖p‖ • x := by
    rw [hp, one_smul]
    intro h
    exact hx ⟨‖x‖, norm_nonneg x, h.symm⟩
  simpa only [hp, one_mul] using (inner_lt_norm_mul_iff_real.mpr hn)

/-- The stated rational inverse coordinates agree with the existing actual
stereographic coordinates of the normalized point. -/
theorem inversePerp_eq_stereo_normalized (p : E) (hp : ‖p‖ = 1) (x : E)
    (hx : x ∉ nonnegativePoleRay p) :
    inversePerp p x = stereoToFun p (normalizedPoint x (nonzero_of_not_mem_ray p x hx) : E) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (nonzero_of_not_mem_ray p x hx)
  have hd : ‖x‖ - inner ℝ p x ≠ 0 := (inverse_denominator_pos p hp x hx).ne'
  have hd' : (1 : ℝ) - ‖x‖⁻¹ * inner ℝ p x ≠ 0 := by
    intro h
    apply hd
    have he : ‖x‖ * (1 - ‖x‖⁻¹ * inner ℝ p x) = 0 := by rw [h, mul_zero]
    simpa only [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hr, one_mul] using he
  simp only [inversePerp, stereoToFun, normalizedPoint, innerSL_apply_apply,
    map_smul, smul_smul, smul_eq_mul]
  apply congrArg (fun a : ℝ => a • (ℝ ∙ p)ᗮ.orthogonalProjectionOnto x)
  field_simp [hr, hd, hd']

/-- The projection in the actual inverse is exactly the requested ambient
residual x-inner(p,x)*p, by the existing actual orthogonal decomposition. -/
theorem inversePerp_coe_formula (p : E) (hp : ‖p‖ = 1) (x : E) :
    (inversePerp p x : E) =
      (2 / (‖x‖ - inner ℝ p x)) • (x - inner ℝ p x • p) := by
  have hsplit := (ℝ ∙ p).starProjection_add_starProjection_orthogonal x
  rw [Submodule.starProjection_unit_singleton ℝ hp x] at hsplit
  have hproj : ((ℝ ∙ p)ᗮ.orthogonalProjectionOnto x : E) = x - inner ℝ p x • p := by
    apply (eq_sub_iff_add_eq).2
    change (ℝ ∙ p)ᗮ.starProjection x + inner ℝ p x • p = x
    simpa only [add_comm] using hsplit
  simp only [inversePerp, Submodule.coe_smul_of_tower, hproj]

/-- Actual left inverse on the positive-radius domain, via pinned sphere
stereographic right-inverse rather than redoing its rational algebra. -/
theorem radialInverse_left (p : E) (hp : ‖p‖ = 1)
    (z : RadialCoordinates p) (hz : 0 < z.fst) :
    radialInverse p (radialStereo p z) = z := by
  have hne := radialStereo_not_mem_ray p hp z hz
  have hw : inversePerp p (radialStereo p z) = z.snd := by
    rw [inversePerp_eq_stereo_normalized p hp (radialStereo p z) hne]
    change stereoToFun p
      (‖radialStereo p z‖⁻¹ • radialStereo p z) = z.snd
    rw [normalized_radialStereo p hp z hz]
    exact stereo_right_inv hp z.snd
  apply (WithLp.equiv 2 (ℝ × (ℝ ∙ p)ᗮ)).injective
  apply Prod.ext
  · exact norm_radialStereo p hp z hz
  · exact hw

theorem radialStereo_injOn_positive (p : E) (hp : ‖p‖ = 1) :
    Set.InjOn (radialStereo p) {z : RadialCoordinates p | 0 < z.fst} := by
  intro z hz y hy he
  have hi := congrArg (radialInverse p) he
  simpa only [radialInverse_left p hp z hz, radialInverse_left p hp y hy] using hi

/-- Actual right inverse off the full nonnegative pole ray, using the pinned
sphere left-inverse on the actual normalized sphere point. -/
theorem radialInverse_right (p : E) (hp : ‖p‖ = 1) (x : E)
    (hx : x ∉ nonnegativePoleRay p) : radialStereo p (radialInverse p x) = x := by
  have hr := norm_ne_zero_iff.mpr (nonzero_of_not_mem_ray p x hx)
  let u := normalizedPoint x (nonzero_of_not_mem_ray p x hx)
  have hu : (u : E) ≠ p := by
    intro h
    apply hx
    refine ⟨‖x‖, norm_nonneg x, ?_⟩
    calc
      x = ‖x‖ • (u : E) := by simp only [u, normalizedPoint, smul_smul, mul_inv_cancel₀ hr, one_smul]
      _ = ‖x‖ • p := by rw [h]
  have hinv := congrArg (fun v : sphere (0 : E) 1 => (v : E)) (stereo_left_inv hp hu)
  change stereoInvFunAux p (stereoToFun p (u : E) : E) = (u : E) at hinv
  change ‖x‖ • stereoInvFunAux p (inversePerp p x : E) = x
  rw [inversePerp_eq_stereo_normalized p hp x hx]
  change ‖x‖ • stereoInvFunAux p (stereoToFun p (u : E) : E) = x
  rw [hinv]
  simp only [u, normalizedPoint, smul_smul, mul_inv_cancel₀ hr, one_smul]

theorem radialStereo_image_positive (p : E) (hp : ‖p‖ = 1) :
    radialStereo p '' {z : RadialCoordinates p | 0 < z.fst} = (nonnegativePoleRay p)ᶜ := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact radialStereo_not_mem_ray p hp z hz
  · intro hx
    refine ⟨radialInverse p x, ?_, radialInverse_right p hp x hx⟩
    change 0 < ‖x‖
    exact norm_pos_iff.mpr (nonzero_of_not_mem_ray p x hx)

/-- The omitted ray is null under genuine ambient Haar measure when the
ambient dimension is at least two. No atom/nullity input is assumed. -/
theorem nonnegativePoleRay_null [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (p : E) (hp : ‖p‖ = 1)
    (hdim : 2 ≤ finrank ℝ E) : μ (nonnegativePoleRay p) = 0 := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hs : (ℝ ∙ p) ≠ (⊤ : Submodule ℝ E) := by
    intro h
    have hd := congrArg (fun S : Submodule ℝ E => finrank ℝ S) h
    change finrank ℝ (ℝ ∙ p) = finrank ℝ (⊤ : Submodule ℝ E) at hd
    rw [finrank_span_singleton (K := ℝ) hp0, finrank_top] at hd
    omega
  apply measure_mono_null ?_ (MeasureTheory.Measure.addHaar_submodule μ (ℝ ∙ p) hs)
  rintro x ⟨t, ht, rfl⟩
  exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self p)

end NumStability.Geometry.Sphere.Stereographic.Radial

namespace NumStability.Geometry.Sphere.Stereographic.Radial

open Metric Set
open scoped InnerProductSpace Pointwise
open NumStability.Geometry.Sphere.Stereographic.Radial
open NumStability.Geometry.Sphere.Stereographic.Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit vector `p` as a point of the unit sphere. -/
def northPole (p : E) (hp : ‖p‖ = 1) : sphere (0 : E) 1 := ⟨p, by simp [hp]⟩

/-- The radial coordinates with radius in `(0, 1)` whose perpendicular part is sent into `A` by
the inverse stereographic projection. -/
def coneDomain (p : E) (hp : ‖p‖ = 1) (A : Set (sphere (0 : E) 1)) :
    Set (RadialCoordinates p) :=
  {z | z.fst ∈ Ioo (0 : ℝ) 1 ∧ stereoInvFun hp z.snd ∈ A}

theorem radialStereo_image_coneDomain (p : E) (hp : ‖p‖ = 1)
    (A : Set (sphere (0 : E) 1)) :
    radialStereo p '' coneDomain p hp A =
      Ioo (0 : ℝ) 1 • (Subtype.val '' (A \ {northPole p hp})) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.fst, hz.1, (stereoInvFun hp z.snd : E), ?_, rfl⟩
    refine ⟨stereoInvFun hp z.snd, ⟨hz.2, ?_⟩, rfl⟩
    simpa only [Set.mem_singleton_iff, northPole] using stereoInvFun_ne_north_pole hp z.snd
  · rintro ⟨rho, hrho, y, ⟨u, hu, rfl⟩, rfl⟩
    have hu_ne : (u : E) ≠ p := by
      intro h
      exact hu.2 (Set.mem_singleton_iff.mpr (Subtype.ext h))
    let z : RadialCoordinates p := WithLp.toLp 2 (rho, stereoToFun p (u : E))
    have hleft := stereo_left_inv hp hu_ne
    refine ⟨z, ⟨hrho, ?_⟩, ?_⟩
    · change stereoInvFun hp (stereoToFun p (u : E)) ∈ A
      simpa only [hleft] using hu.1
    · change rho • stereoInvFunAux p (stereoToFun p (u : E) : E) = rho • (u : E)
      exact congrArg (fun v : sphere (0 : E) 1 => rho • (v : E)) hleft

/-- Omitting the pole changes an arbitrary angular event cone only inside the
actual nonnegative pole ray. Nullity is supplied later by the checked theorem. -/
theorem fullCone_subset_puncturedCone_union_ray (p : E) (hp : ‖p‖ = 1)
    (A : Set (sphere (0 : E) 1)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' A) ⊆
      (Ioo (0 : ℝ) 1 • (Subtype.val '' (A \ {northPole p hp}))) ∪ nonnegativePoleRay p := by
  rintro x ⟨rho, hrho, y, ⟨u, hu, rfl⟩, rfl⟩
  by_cases h : u = northPole p hp
  · right
    refine ⟨rho, hrho.1.le, ?_⟩
    rw [h]
    rfl
  · left
    exact ⟨rho, hrho, (u : E), ⟨u, ⟨hu, h⟩, rfl⟩, rfl⟩

end NumStability.Geometry.Sphere.Stereographic.Radial

end
