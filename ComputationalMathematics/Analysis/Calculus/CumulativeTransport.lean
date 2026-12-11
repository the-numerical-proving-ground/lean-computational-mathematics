import ComputationalMathematics.Analysis.Calculus.CumulativeIntegral
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith

/-!
# Monotone transport through cumulative integrals

Continuous strictly positive integrable real densities have cumulative maps
onto their open intervals of masses. Equal total mass lets the inverse of one
cumulative map transport the other, with an explicit density-ratio derivative.
The inverse derivative is stated only inside its actual target interval.

The midpoint-map API is independent of densities: a continuous monotone real
map has a strictly increasing, surjective midpoint map.
-/
noncomputable section
open MeasureTheory Set Topology

namespace NumStability.CumulativeTransport

/-- The cumulative integral of a continuous strictly positive integrable density
is an open embedding of the real line into its interval of masses. -/
lemma isOpenEmbedding_cumulativeIntegral (f : ℝ → ℝ) (hc : Continuous f)
    (hf : Integrable f) (hp : ∀ x, 0 < f x) :
    IsOpenEmbedding (cumulativeIntegral f) := by
  have hr := range_cumulativeIntegral f hc hf hp
  exact ⟨(strictMono_cumulativeIntegral f hc hf hp).isEmbedding_of_ordConnected
    (hr.symm ▸ ordConnected_Ioo), hr.symm ▸ isOpen_Ioo⟩

/-- The cumulative integral as an open partial homeomorphism, with source all
real numbers. Its inverse is justified on the open target interval below. -/
def cumulativeHomeomorph (f : ℝ → ℝ) (hc : Continuous f)
    (hf : Integrable f) (hp : ∀ x, 0 < f x) : OpenPartialHomeomorph ℝ ℝ :=
  (isOpenEmbedding_cumulativeIntegral f hc hf hp).toOpenPartialHomeomorph
    (cumulativeIntegral f)

/-- The target of the cumulative partial homeomorphism is exactly the open
interval between zero and the total mass. -/
lemma cumulativeHomeomorph_target (f : ℝ → ℝ) (hc : Continuous f)
    (hf : Integrable f) (hp : ∀ x, 0 < f x) :
    (cumulativeHomeomorph f hc hf hp).target = Ioo 0 (∫ t, f t) := by
  simp only [cumulativeHomeomorph, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact range_cumulativeIntegral f hc hf hp

/-- Inside the open interval of masses, the cumulative inverse has derivative
the reciprocal of the density at the inverse point. -/
lemma hasDerivAt_cumulativeInverse (f : ℝ → ℝ) (hc : Continuous f)
    (hf : Integrable f) (hp : ∀ x, 0 < f x) (t : ℝ) (ht : t ∈ Ioo 0 (∫ x, f x)) :
    HasDerivAt (cumulativeHomeomorph f hc hf hp).symm
      (f ((cumulativeHomeomorph f hc hf hp).symm t))⁻¹ t := by
  apply OpenPartialHomeomorph.hasDerivAt_symm
  · rwa [cumulativeHomeomorph_target]
  · exact ne_of_gt (hp _)
  · exact hasDerivAt_cumulativeIntegral f hc hf _

/-- The monotone cumulative transport candidate from `f` to `g`. Its properties
below require continuous positive integrable densities with equal total mass. -/
def transport (f g : ℝ → ℝ) (hg : Continuous g)
    (hgi : Integrable g) (hgp : ∀ x, 0 < g x) (x : ℝ) : ℝ :=
  (cumulativeHomeomorph g hg hgi hgp).symm (cumulativeIntegral f x)

/-- Equal-mass cumulative transport preserves the cumulative level at every point. -/
lemma transport_level (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable f) (hgi : Integrable g) (hfp : ∀ x, 0 < f x)
    (hgp : ∀ x, 0 < g x) (hm : (∫ x, f x) = ∫ x, g x) (x : ℝ) :
    cumulativeIntegral g (transport f g hg hgi hgp x) = cumulativeIntegral f x := by
  apply IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
  rw [range_cumulativeIntegral g hg hgi hgp, ← hm,
    ← range_cumulativeIntegral f hf hfi hfp]
  exact mem_range_self x

/-- The derivative of equal-mass cumulative transport is the positive density
ratio `f x / g (transport ... x)`. -/
lemma hasDerivAt_transport (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable f) (hgi : Integrable g) (hfp : ∀ x, 0 < f x)
    (hgp : ∀ x, 0 < g x) (hm : (∫ x, f x) = ∫ x, g x) (x : ℝ) :
    HasDerivAt (transport f g hg hgi hgp)
      (f x / g (transport f g hg hgi hgp x)) x := by
  have ht : cumulativeIntegral f x ∈ Ioo 0 (∫ x, g x) := by
    rw [← hm, ← range_cumulativeIntegral f hf hfi hfp]
    exact mem_range_self x
  have h := (hasDerivAt_cumulativeInverse g hg hgi hgp (cumulativeIntegral f x) ht).comp x
    (hasDerivAt_cumulativeIntegral f hf hfi x)
  simpa only [transport, div_eq_mul_inv, mul_comm] using! h

/-- Equal-mass cumulative transport between continuous strictly positive
integrable real densities is strictly increasing. -/
lemma strictMono_transport (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable f) (hgi : Integrable g) (hfp : ∀ x, 0 < f x)
    (hgp : ∀ x, 0 < g x) (hm : (∫ x, f x) = ∫ x, g x) :
    StrictMono (transport f g hg hgi hgp) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_transport f g hf hg hfi hgi hfp hgp hm x).deriv]
  exact div_pos (hfp x) (hgp _)

/-- Equal-mass cumulative transport between continuous strictly positive
integrable real densities is onto the entire real line. -/
lemma surjective_transport (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable f) (hgi : Integrable g) (hfp : ∀ x, 0 < f x)
    (hgp : ∀ x, 0 < g x) (hm : (∫ x, f x) = ∫ x, g x) :
    Function.Surjective (transport f g hg hgi hgp) := by
  intro y
  have ht : cumulativeIntegral g y ∈ Set.range (cumulativeIntegral f) := by
    rw [range_cumulativeIntegral f hf hfi hfp, hm,
      ← range_cumulativeIntegral g hg hgi hgp]
    exact mem_range_self y
  obtain ⟨x, hx⟩ := ht
  refine ⟨x, (strictMono_cumulativeIntegral g hg hgi hgp).injective ?_⟩
  rw [transport_level f g hf hg hfi hgi hfp hgp hm x, hx]

/-- The midpoint between a real argument and its image under a map. -/
def midpointMap (T : ℝ → ℝ) (x : ℝ) : ℝ := (x + T x) / 2

/-- The midpoint with a monotone real map is strictly increasing, even when
the original map is not strictly increasing. -/
lemma strictMono_midpointMap (T : ℝ → ℝ) (hT : Monotone T) :
    StrictMono (midpointMap T) := by
  intro x y hxy
  have := hT hxy.le
  dsimp [midpointMap]
  linarith

/-- The midpoint with a continuous monotone real map is surjective.
Surjectivity of the original map is not required. -/
lemma surjective_midpointMap (T : ℝ → ℝ) (hc : Continuous T) (hT : Monotone T) :
    Function.Surjective (midpointMap T) := by
  intro t
  let a := min 0 (2 * t - T 0 - 1)
  let b := max 0 (2 * t - T 0 + 1)
  have ha0 : a ≤ 0 := min_le_left _ _
  have ha : a ≤ 2 * t - T 0 - 1 := min_le_right _ _
  have hb0 : 0 ≤ b := le_max_left _ _
  have hb : 2 * t - T 0 + 1 ≤ b := le_max_right _ _
  have hTa := hT ha0
  have hTb := hT hb0
  have hleft : midpointMap T a ≤ t := by dsimp [midpointMap]; linarith
  have hright : t ≤ midpointMap T b := by dsimp [midpointMap]; linarith
  exact intermediate_value_univ a b ((continuous_id.add hc).div_const 2) ⟨hleft, hright⟩

/-- The midpoint map has derivative the arithmetic mean of one and the
derivative of the original map. -/
lemma hasDerivAt_midpointMap {T : ℝ → ℝ} {x d : ℝ} (hT : HasDerivAt T d x) :
    HasDerivAt (midpointMap T) ((1 + d) / 2) x :=
  ((hasDerivAt_id x).add hT).div_const 2


end NumStability.CumulativeTransport
