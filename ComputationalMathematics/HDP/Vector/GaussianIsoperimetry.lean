import ComputationalMathematics.HDP.Metric.Sphere.CapComparison
import ComputationalMathematics.HDP.Probability.CDF
import ComputationalMathematics.HDP.Vector.JointProjectiveLimit
import ComputationalMathematics.HDP.Vector.GaussianNeighborhoods
import ComputationalMathematics.HDP.Vector.GaussianLipschitz
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic

/-!
# Sharp Gaussian halfspace neighborhood comparison

Compact spherical cap minimization, explicit large-radius witnesses and the
joint projected-sphere Gaussian limit give the exact Gaussian profile. Open
lower and closed upper weak-limit bounds retain arbitrary initial sets; strict
radius gaps provide actual neighborhood witnesses before scalar limits remove
the slacks. All affine normals and finite dimensions, including zero, are kept.
-/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal Topology
open NumStability.HDP.Metric.Sphere.CapComparison
open NumStability.HDP.Probability

namespace NumStability.HDP.Vector.GaussianIsoperimetry
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- The sphere of radius `R` in `ℝⁿ`. -/
abbrev S (n : ℕ) (R : ℝ) := RadiusSphere (E n) R

/-- The standard Gaussian measure on `ℝⁿ`. -/
abbrev Gamma (n : ℕ) := NumStability.standardGaussianEuclideanMeasure n
instance gammaProbability (n : ℕ) : IsProbabilityMeasure (Gamma n) :=
  NumStability.HDP.Vector.GaussianDensity.euclideanGaussian_isProbabilityMeasure n

/-- The half-space `{x | ⟪p, x⟫ ≤ b}`. -/
def halfspace {n : ℕ} (p : E n) (b : ℝ) : Set (E n) := {x | inner ℝ p x≤b}

theorem unit_pole_gaussian_hasLaw {n : ℕ} (p : E n) (hp : ‖p‖=1) :
    HasLaw (fun x : E n => inner ℝ p x) (gaussianReal 0 1) (Gamma n) := by
  have hu : NumStability.vecNorm2 (WithLp.ofLp p)=1 := by
    rw [← NumStability.HDP.Vector.Spherical.norm_toLp_eq_vecNorm2]
    simpa only [WithLp.toLp_ofLp] using hp
  have hw := NumStability.HDP.Vector.Gaussian.unitWeightedGaussianLaw ⟨WithLp.ofLp p,hu⟩
  refine ⟨(show Measurable (fun x : E n => inner ℝ p x) by fun_prop).aemeasurable,?_⟩
  unfold Gamma NumStability.standardGaussianEuclideanMeasure
  rw [Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
  convert hw.map_eq using 1
  congr 1
  funext x
  change inner ℝ p (WithLp.toLp 2 x)=∑ i : Fin n,p i*x i
  change (∑ i : Fin n,x i*p i)=(∑ i : Fin n,p i*x i)
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem unit_pole_level_null {n : ℕ} (p : E n) (hp : ‖p‖=1) (b : ℝ) :
    Gamma n {x | inner ℝ p x=b}=0 := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  calc
    _ = ((Gamma n).map (fun x : E n => inner ℝ p x)) {b} := by
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
      rfl
    _ = (gaussianReal 0 1) {b} := by rw [(unit_pole_gaussian_hasLaw p hp).map_eq]
    _ = 0 := measure_singleton _

theorem unit_pole_halfspace_frontier_null {n : ℕ} (p : E n) (hp : ‖p‖=1) (b : ℝ) :
    Gamma n (frontier (halfspace p b))=0 := by
  apply measure_mono_null (frontier_le_subset_eq (by fun_prop) continuous_const)
  exact unit_pole_level_null p hp b

theorem unit_pole_halfspace_measure {n : ℕ} (p : E n) (hp : ‖p‖=1) (b : ℝ) :
    Gamma n (halfspace p b)=(gaussianReal 0 1) (Iic b) := by
  have h := (unit_pole_gaussian_hasLaw p hp).map_eq
  have happly := Measure.map_apply (μ := Gamma n) (f := fun x : E n => inner ℝ p x) (s := Iic b)
    (by fun_prop) measurableSet_Iic
  rw [h] at happly
  exact happly.symm

theorem gaussianReal_volume_absolutelyContinuous :
    (volume : Measure ℝ) ≪ gaussianReal 0 1 := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num)]
  exact withDensity_absolutelyContinuous' (measurable_gaussianPDF 0 1).aemeasurable
    (ae_of_all _ (fun x => (gaussianPDF_pos 0 (by norm_num) x).ne'))

theorem standardGaussian_Iic_strict {b t : ℝ} (hbt : b<t) :
    (gaussianReal 0 1) (Iic b)<(gaussianReal 0 1) (Iic t) := by
  let μ := gaussianReal 0 1
  have hvol : (volume : Measure ℝ) (Ioo b t)≠0 :=
    isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr hbt)
  have hpos : μ (Ioo b t)≠0 := fun hz => hvol (gaussianReal_volume_absolutelyContinuous hz)
  have hsub : Ioo b t ⊆ Iic t \ Iic b := fun x hx => ⟨hx.2.le,not_le.mpr hx.1⟩
  have hdiff : μ (Iic t \ Iic b)≠0 := ne_of_gt
    (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono hsub))
  have hi : Iic t ∩ Iic b=Iic b := inter_eq_right.mpr (Iic_subset_Iic.mpr hbt.le)
  have heq := measure_inter_add_sdiff (μ := μ) (t := Iic b) (Iic t) measurableSet_Iic
  rw [hi] at heq
  exact (ENNReal.lt_add_right (measure_ne_top μ _) hdiff).trans_eq heq

theorem unit_pole_halfspace_strict {n : ℕ} (p : E n) (hp : ‖p‖=1) {b t : ℝ} (hbt : b<t) :
    Gamma n (halfspace p b)<Gamma n (halfspace p t) := by
  rw [unit_pole_halfspace_measure p hp,unit_pole_halfspace_measure p hp]
  exact standardGaussian_Iic_strict hbt

theorem sphericalPrefix_halfspace_tendsto {n : ℕ} (p : E n) (hp : ‖p‖=1) (b : ℝ) :
    Tendsto (fun d => NumStability.HDP.Vector.Spherical.JointProjectiveLimit.sphericalPrefixMeasure n d
      (halfspace p b)) atTop (𝓝 (Gamma n (halfspace p b))) := by
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (NumStability.HDP.Vector.Spherical.JointProjectiveLimit.tendsto_sphericalPrefixProbabilityMeasure n)
    (unit_pole_halfspace_frontier_null p hp b)

end NumStability.HDP.Vector.GaussianIsoperimetry

namespace NumStability.HDP.Vector.GaussianIsoperimetry
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology


/-- The standard normal measure of the half-line `(-∞, b]`. -/
def standardGaussianCapValue (b : ℝ) : ℝ≥0∞ := (gaussianReal 0 1) (Iic b)

theorem continuous_standardGaussianCapValue : Continuous standardGaussianCapValue := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hcont := ENNReal.continuous_ofReal.comp (continuous_cdf_of_noAtoms (gaussianReal 0 1))
  simpa only [standardGaussianCapValue,Function.comp_def,ofReal_cdf] using! hcont

end NumStability.HDP.Vector.GaussianIsoperimetry

namespace NumStability.HDP.Vector.GaussianIsoperimetry
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Vector.GaussianLipschitz
open NumStability.HDP.Vector.Spherical.JointProjectiveLimit

/-- The first standard basis vector of `ℝⁿ`. -/
def firstPole (n : ℕ) (hn : 0<n) : E n := EuclideanSpace.single ⟨0,hn⟩ 1

theorem firstPole_norm (n : ℕ) (hn : 0<n) : ‖firstPole n hn‖=1 := by
  simp [firstPole,PiLp.norm_single]

theorem firstPole_inner (n : ℕ) (hn : 0<n) (x : E n) :
    inner ℝ (firstPole n hn) x=x ⟨0,hn⟩ := by
  exact EuclideanSpace.inner_single_left (⟨0,hn⟩ : Fin n) 1 x |>.trans (by simp)

theorem sphere_prefix_preimage_measure (n d : ℕ) (A : Set (E n)) (hA : MeasurableSet A) :
    sphereArea n d (spherePrefix n d ⁻¹' A)=sphericalPrefixMeasure n d A := by
  rw [← (spherePrefix_hasLaw n d).map_eq,
    Measure.map_apply (spherePrefix_lipschitz n d).continuous.measurable hA]

theorem sphere_first_cap_value (n : ℕ) (hn : 0<n) (d : ℕ) (b : ℝ) :
    sphereArea n d (lowerCap (d+n+1) (Real.sqrt ((d+n+1:ℕ):ℝ))
      (firstPole (d+n+1) (by omega)) b)=
      sphericalPrefixMeasure n d (halfspace (firstPole n hn) b) := by
  have heq : lowerCap (d+n+1) (Real.sqrt ((d+n+1:ℕ):ℝ))
      (firstPole (d+n+1) (by omega)) b =
      spherePrefix n d ⁻¹' halfspace (firstPole n hn) b := by
    ext x
    simp only [lowerCap,halfspace,mem_ofPred_eq,mem_preimage,firstPole_inner]
    simp only [spherePrefix,prefixE,prefixProjection]
  rw [heq]
  exact sphere_prefix_preimage_measure n d _
    (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem eventually_cap_mass_lt_thickening (n : ℕ) (hn : 0<n)
    (A : Set (E n)) (β δ : ℝ) (hδ : 0<δ)
    (hβ : Gamma n (halfspace (firstPole n hn) β)<Gamma n A) :
    ∀ᶠ d in atTop, sphericalPrefixMeasure n d (halfspace (firstPole n hn) β)<
      sphericalPrefixMeasure n d (cthickening δ A) := by
  have hsub : A ⊆ thickening δ A := by
    intro x hx
    exact mem_thickening_iff.mpr ⟨x,hx,by simpa using hδ⟩
  have hstrict : Gamma n (halfspace (firstPole n hn) β)<Gamma n (thickening δ A) :=
    hβ.trans_le (measure_mono hsub)
  obtain ⟨q,hq1,hq2⟩ := exists_between hstrict
  have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (tendsto_sphericalPrefixProbabilityMeasure n) (isOpen_thickening : IsOpen (thickening δ A))
  have heventOpen : ∀ᶠ d in atTop, q<sphericalPrefixMeasure n d (thickening δ A) :=
    eventually_lt_of_lt_liminf (hq2.trans_le hopen)
  have heventCap := (sphericalPrefix_halfspace_tendsto (firstPole n hn) (firstPole_norm n hn) β).eventually
    (Iio_mem_nhds hq1)
  filter_upwards [heventOpen,heventCap] with d hd hdcap
  exact hdcap.trans (hd.trans_le (measure_mono (thickening_subset_cthickening δ A)))

theorem sphere_cylinder_isCompact (n d : ℕ) (C : Set (E n)) (hC : IsClosed C) :
    IsCompact (spherePrefix n d ⁻¹' C) :=
  (hC.preimage (spherePrefix_lipschitz n d).continuous).isCompact

theorem cylinder_neighborhood_subset_closed_thickening (n d : ℕ) (A : Set (E n))
    (s δ : ℝ) (hs : 0≤s) (hδ : 0≤δ) :
    closedRadiusNeighborhood (spherePrefix n d ⁻¹' cthickening δ A) s ⊆
      spherePrefix n d ⁻¹' cthickening (s+δ) A := by
  rintro x ⟨y,hy,hxy⟩
  have hdist : dist (spherePrefix n d x) (spherePrefix n d y)≤s := by
    have h := (spherePrefix_lipschitz n d).dist_le_mul x y
    simp only [NNReal.coe_one,one_mul] at h
    exact h.trans hxy
  have hmem : spherePrefix n d x∈closedRadiusNeighborhood (cthickening δ A) s :=
    ⟨spherePrefix n d y,hy,hdist⟩
  exact cthickening_cthickening_subset hs hδ A
    (closedRadiusNeighborhood_subset_cthickening _ _ hmem)

theorem radius_sqrt_ambient_tendsto (n : ℕ) :
    Tendsto (fun d : ℕ => Real.sqrt ((d+n+1:ℕ):ℝ)) atTop atTop := by
  have hnat : Tendsto (fun d : ℕ => d+n+1) atTop atTop := by
    simpa only [Nat.add_assoc] using tendsto_add_atTop_nat (n+1)
  exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hnat)

/-- Actual finite-sphere comparison and correct weak-limit directions give a
Gaussian profile with explicit positive slacks. InitialA may be arbitrary;
no convergence of its non-Borel neighborhood values is claimed. -/
theorem gaussian_profile_with_slacks (n : ℕ) (hn : 0<n) (A : Set (E n))
    (β s η δ : ℝ) (hs : 0<s) (hη : 0<η) (hδ : 0<δ)
    (hmass : Gamma n (halfspace (firstPole n hn) β)<Gamma n A) :
    Gamma n (halfspace (firstPole n hn) (β+s-η))≤Gamma n (cthickening (s+δ) A) := by
  obtain ⟨R₀,hR₀,hcompare⟩ := uniform_large_sphere_compact_comparison β s η hs hη
  have hlarge : ∀ᶠ d in atTop, R₀≤Real.sqrt ((d+n+1:ℕ):ℝ) :=
    (radius_sqrt_ambient_tendsto n).eventually (eventually_ge_atTop R₀)
  have hcap := eventually_cap_mass_lt_thickening n hn A β δ hδ hmass
  have hseq : ∀ᶠ d in atTop,
      sphericalPrefixMeasure n d (halfspace (firstPole n hn) (β+s-η))≤
      sphericalPrefixMeasure n d (cthickening (s+δ) A) := by
    filter_upwards [hlarge,hcap] with d hd hdcap
    have hR : 0<Real.sqrt ((d+n+1:ℕ):ℝ) := RadialScaling.sqrt_dimension_pos (by omega)
    let B : Set (S (d+n+1) (Real.sqrt ((d+n+1:ℕ):ℝ))) :=
      spherePrefix n d ⁻¹' cthickening δ A
    have hB : IsCompact B := sphere_cylinder_isCompact n d _ isClosed_cthickening
    have hBmass : sphereArea n d B=sphericalPrefixMeasure n d (cthickening δ A) :=
      sphere_prefix_preimage_measure n d _ isClosed_cthickening.measurableSet
    have hcmp := hcompare (d+n+1) (by omega) (firstPole (d+n+1) (by omega))
      (firstPole_norm _ _) (Real.sqrt ((d+n+1:ℕ):ℝ)) hR hd B hB
    have hcmp' : sphereArea n d
        (lowerCap (d+n+1) (Real.sqrt ((d+n+1:ℕ):ℝ)) (firstPole (d+n+1) (by omega)) (β+s-η)) ≤
        sphereArea n d (closedRadiusNeighborhood B s) := by
      apply hcmp
      change sphereArea n d (lowerCap (d+n+1) (Real.sqrt ((d+n+1:ℕ):ℝ))
        (firstPole (d+n+1) (by omega)) β)<sphereArea n d B
      rw [sphere_first_cap_value n hn,hBmass]
      exact hdcap
    rw [sphere_first_cap_value n hn] at hcmp'
    calc
      _ ≤ sphereArea n d (closedRadiusNeighborhood B s) := hcmp'
      _ ≤ sphereArea n d (spherePrefix n d ⁻¹' cthickening (s+δ) A) :=
        measure_mono (cylinder_neighborhood_subset_closed_thickening n d A s δ hs.le hδ.le)
      _ = _ := sphere_prefix_preimage_measure n d _ isClosed_cthickening.measurableSet
  have hlimCap := sphericalPrefix_halfspace_tendsto (firstPole n hn) (firstPole_norm n hn) (β+s-η)
  calc
    _ = limsup (fun d => sphericalPrefixMeasure n d (halfspace (firstPole n hn) (β+s-η))) atTop :=
      hlimCap.limsup_eq.symm
    _ ≤ limsup (fun d => sphericalPrefixMeasure n d (cthickening (s+δ) A)) atTop := limsup_le_limsup hseq
    _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (tendsto_sphericalPrefixProbabilityMeasure n) isClosed_cthickening

end NumStability.HDP.Vector.GaussianIsoperimetry

namespace NumStability.HDP.Vector.GaussianIsoperimetry
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere

/-- A strict distance slack supplies an actual witness even when A is not closed. -/
theorem cthickening_subset_witnessed {n : ℕ} (A : Set (E n)) {r ε : ℝ}
    (hε : 0<ε) (hr : r<ε) :
    cthickening r A ⊆ closedRadiusNeighborhood A ε := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp (cthickening_subset_thickening' hε hr A hx)
  exact ⟨y,hy,hxy.le⟩

theorem gaussian_profile_strict_slack (n : ℕ) (hn : 0<n) (A : Set (E n))
    (β ε τ : ℝ) (hε : 0<ε) (hτ : 0<τ) (hτε : τ<ε)
    (hmass : Gamma n (halfspace (firstPole n hn) β)<Gamma n A) :
    standardGaussianCapValue (β+ε-2*τ)≤Gamma n (closedRadiusNeighborhood A ε) := by
  have h := gaussian_profile_with_slacks n hn A β (ε-τ) τ (τ/2)
    (by linarith) hτ (by linarith) hmass
  have harg : β+(ε-τ)-τ=β+ε-2*τ := by ring
  rw [harg,unit_pole_halfspace_measure _ (firstPole_norm n hn)] at h
  exact h.trans (measure_mono (cthickening_subset_witnessed A hε (by linarith)))

/-- All positive-radius slacks have been removed. No measurability of A is assumed. -/
theorem gaussian_profile_strict_mass (n : ℕ) (hn : 0<n) (A : Set (E n))
    (β ε : ℝ) (hε : 0<ε)
    (hmass : Gamma n (halfspace (firstPole n hn) β)<Gamma n A) :
    standardGaussianCapValue (β+ε)≤Gamma n (closedRadiusNeighborhood A ε) := by
  have harg : Tendsto (fun τ : ℝ => β+ε-2*τ) (𝓝[>] (0:ℝ)) (𝓝 (β+ε)) := by
    have h : Tendsto (fun τ : ℝ => β+ε-2*τ) (𝓝 (0:ℝ)) (𝓝 (β+ε)) := by
      have hc : Tendsto (fun τ : ℝ => β+ε-2*τ) (𝓝 (0:ℝ)) (𝓝 (β+ε-2*0)) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0
      simpa using hc
    exact h.mono_left nhdsWithin_le_nhds
  have hlim := continuous_standardGaussianCapValue.continuousAt.tendsto.comp harg
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hε] with τ hτ
  exact gaussian_profile_strict_slack n hn A β ε τ hε hτ.1 hτ.2 hmass

/-- Sharp scalar Gaussian profile, proved by spherical comparison and weak limits.
The measure of arbitrary A is its actual outer evaluation. -/
theorem gaussian_profile (n : ℕ) (hn : 0<n) (A : Set (E n))
    (t ε : ℝ) (hε : 0<ε) (hmass : standardGaussianCapValue t≤Gamma n A) :
    standardGaussianCapValue (t+ε)≤Gamma n (closedRadiusNeighborhood A ε) := by
  have harg : Tendsto (fun β : ℝ => β+ε) (𝓝[<] t) (𝓝 (t+ε)) :=
    ((continuous_id.add continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
  have hlim := continuous_standardGaussianCapValue.continuousAt.tendsto.comp harg
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with β hβ
  apply gaussian_profile_strict_mass n hn A β ε hε
  rw [unit_pole_halfspace_measure _ (firstPole_norm n hn)]
  exact (standardGaussian_Iic_strict hβ).trans_le hmass

/-- Exact witnessed neighborhoods of a unit-normal affine halfspace. -/
theorem unit_halfspace_witnessed_neighborhood {n : ℕ} (p : E n) (hp : ‖p‖=1)
    (b ε : ℝ) (hε : 0≤ε) :
    closedRadiusNeighborhood (halfspace p b) ε=halfspace p (b+ε) := by
  ext x
  constructor
  · rintro ⟨y,hy,hxy⟩
    have hinner := real_inner_le_norm p (x-y)
    rw [inner_sub_right,hp,one_mul,← dist_eq_norm] at hinner
    change inner ℝ p y≤b at hy
    change inner ℝ p x≤b+ε
    linarith
  · intro hx
    change inner ℝ p x≤b+ε at hx
    by_cases hxb : inner ℝ p x≤b
    · exact ⟨x,hxb,by simpa using hε⟩
    · let u := inner ℝ p x-b
      have hu : 0<u := by dsimp [u]; linarith
      have hue : u≤ε := by dsimp [u]; linarith
      refine ⟨x-u • p,?_,?_⟩
      · change inner ℝ p (x-u • p)≤b
        rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hp]
        dsimp [u]
        nlinarith
      · calc
          dist x (x-u • p)=‖u • p‖ := by rw [dist_eq_norm]; congr 1; abel
          _ = u := by rw [norm_smul,hp,mul_one,Real.norm_eq_abs,abs_of_pos hu]
          _ ≤ ε := hue

/-- Actual sharp proper-halfspace Gaussian comparison for arbitrary sets and
weak mass domination. This is generic mathematics, not a Source convention. -/
theorem gaussian_isoperimetric_proper_halfspace (n : ℕ) (A : Set (E n))
    (a : E n) (ha : a≠0) (b ε : ℝ) (hε : 0<ε)
    (hmass : Gamma n (halfspace a b)≤Gamma n A) :
    Gamma n (closedRadiusNeighborhood (halfspace a b) ε)≤
      Gamma n (closedRadiusNeighborhood A ε) := by
  have hn : 0<n := by
    by_contra h
    have hn0 : n=0 := by omega
    subst n
    exact ha (Subsingleton.elim _ _)
  have hnorm : 0<‖a‖ := norm_pos_iff.mpr ha
  let p : E n := ‖a‖⁻¹ • a
  let t : ℝ := b/‖a‖
  have hp : ‖p‖=1 := by
    dsimp [p]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hnorm,inv_mul_cancel₀ hnorm.ne']
  have hhalf : halfspace a b=halfspace p t := by
    ext x
    change inner ℝ a x≤b ↔ inner ℝ p x≤t
    dsimp [p,t]
    rw [real_inner_smul_left,← div_eq_inv_mul]
    exact (div_le_div_iff_of_pos_right hnorm).symm
  rw [hhalf,unit_pole_halfspace_measure p hp] at hmass
  rw [hhalf,unit_halfspace_witnessed_neighborhood p hp t ε hε.le,
    unit_pole_halfspace_measure p hp]
  exact gaussian_profile n hn A t ε hε hmass

/-- The zero-normal branch is elementary; this generic corollary includes n=0,
all affine parameters, arbitrary competitors, and weak outer-mass domination. -/
theorem gaussian_isoperimetric_halfspace (n : ℕ) (A : Set (E n))
    (a : E n) (b ε : ℝ) (hε : 0<ε)
    (hmass : Gamma n (halfspace a b)≤Gamma n A) :
    Gamma n (closedRadiusNeighborhood (halfspace a b) ε)≤
      Gamma n (closedRadiusNeighborhood A ε) := by
  by_cases ha : a=0
  · subst a
    by_cases hb : 0≤b
    · have heq : halfspace (0 : E n) b=univ := by ext x; simp [halfspace,hb]
      rw [heq] at hmass ⊢
      exact (measure_mono (subset_univ _)).trans
        (hmass.trans (measure_mono (subset_closedRadiusNeighborhood A hε.le)))
    · have heq : halfspace (0 : E n) b=∅ := by ext x; simp [halfspace,hb]
      simp only [heq,closedRadiusNeighborhood_empty,measure_empty,zero_le]
  · exact gaussian_isoperimetric_proper_halfspace n A a ha b ε hε hmass

end NumStability.HDP.Vector.GaussianIsoperimetry
