import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.Differential
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Inverse-stereographic Gram density and perpendicular volume

The conformal density is the square root of the actual derivative Gram
determinant. In positive tangent dimension it is integrable with positive,
finite mass for ordinary Haar measure. The perpendicular measure is the
canonical orthonormal-basis Haar measure, with explicit Borel data; an actual
orthonormal frame transports it to Euclidean volume. Canonical frames include
the circle case. No area pushforward or isoperimetric comparison is assumed.
-/

noncomputable section

namespace NumStability.Geometry.Sphere.Stereographic

open MeasureTheory Module
open scoped InnerProductSpace ENNReal
open NumStability.Geometry.Sphere.Stereographic.Differential

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The actual conformal scale supplied by the checked derivative identity. -/
def chartFactor (w : F) : ℝ := 4 / (‖w‖ ^ 2 + 4)

/-- The candidate coordinate density, to be identified with sqrt(det Gram). -/
def chartDensity (k : ℕ) (w : F) : ℝ := chartFactor w ^ k

theorem chartFactor_pos {F : Type*} [NormedAddCommGroup F] [_innerProduct : InnerProductSpace ℝ F] (w : F) : 0 < chartFactor w := by
  unfold chartFactor
  positivity

theorem chartDensity_continuous {F : Type*} [NormedAddCommGroup F] [_innerProduct : InnerProductSpace ℝ F] (k : ℕ) : Continuous (chartDensity (F := F) k) := by
  unfold chartDensity chartFactor
  exact (continuous_const.div ((continuous_norm.pow 2).add continuous_const)
    (fun w => ne_of_gt (by positivity : 0 < ‖w‖ ^ 2 + 4))).pow k

/-- Exact half-scale Japanese-bracket identity, not just an asymptotic bound. -/
theorem chartDensity_eq_scaled_japaneseBracket (k : ℕ) (w : F) :
    chartDensity k w = ((1 : ℝ) + ‖(1 / 2 : ℝ) • w‖ ^ 2) ^ (-(k : ℝ)) := by
  have hb : chartFactor w = ((1 : ℝ) + ‖(1 / 2 : ℝ) • w‖ ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    unfold chartFactor
    have hn : ‖w‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
    have hh : (1 : ℝ) + (1 / 2 * ‖w‖) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp
    ring
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  change chartFactor w ^ k = (((1 : ℝ) + ‖(1 / 2 : ℝ) • w‖ ^ 2) ^ k)⁻¹
  rw [hb, inv_pow]

section Volume
variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {μ : Measure F} [μ.IsAddHaarMeasure]

/-- Integrability is supplied by the actual Haar Japanese-bracket theorem. -/
theorem chartDensity_integrable (k : ℕ) (hd : finrank ℝ F = k) (hk : 1 ≤ k) :
    Integrable (chartDensity (F := F) k) μ := by
  have hdim : (finrank ℝ F : ℝ) < 2 * (k : ℝ) := by
    rw [hd]
    have hkp : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
    linarith
  have hj := integrable_rpow_neg_one_add_norm_sq
    (μ := μ) hdim
  have hj' : Integrable (fun w : F => ((1 : ℝ) + ‖w‖ ^ 2) ^ (-(k : ℝ))) μ := by
    convert hj using 1
    funext w
    congr 1
    ring
  have hs := hj'.comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)
  exact hs.congr (Filter.Eventually.of_forall
    (fun w => (chartDensity_eq_scaled_japaneseBracket k w).symm))

/-- Positivity is geometric positivity of ordinary Haar μ, not a
normalization postulate. -/
theorem chartDensity_integral_pos (k : ℕ) (hd : finrank ℝ F = k) (hk : 1 ≤ k) :
    0 < ∫ w : F, chartDensity k w ∂μ := by
  apply integral_pos_of_integrable_nonneg_ne_zero
    (chartDensity_continuous k) (chartDensity_integrable k hd hk)
    (fun w => (pow_pos (chartFactor_pos w) k).le) (x := (0 : F))
  exact ne_of_gt (pow_pos (chartFactor_pos (0 : F)) k)

/-- Both the real positive mass and the finite positive lower integral are
explicit; no finite-mass inference is drawn from a real-valued integral alone. -/
theorem chartDensity_lintegral_pos_lt_top (k : ℕ) (hd : finrank ℝ F = k) (hk : 1 ≤ k) :
    0 < ∫⁻ w : F, ENNReal.ofReal (chartDensity k w) ∂μ ∧
      (∫⁻ w : F, ENNReal.ofReal (chartDensity k w) ∂μ) < ∞ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (chartDensity_integrable k hd hk)
    (Filter.Eventually.of_forall (fun w => (pow_pos (chartFactor_pos w) k).le))]
  exact ⟨ENNReal.ofReal_pos.mpr (chartDensity_integral_pos k hd hk), ENNReal.ofReal_lt_top⟩
end Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram matrix of actual inverse-chart derivative columns, in actual
orthonormal perpendicular coordinates. A basis is coordinate data only. -/
def actualGram {k : ℕ} (p : E) (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (w : (ℝ ∙ p)ᗮ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => inner ℝ
    ((fderiv ℝ (fun z : (ℝ ∙ p)ᗮ => stereoInvFunAux p (z : E)) w) (b i))
    ((fderiv ℝ (fun z : (ℝ ∙ p)ᗮ => stereoInvFunAux p (z : E)) w) (b j))

theorem actualGram_eq {k : ℕ} (p : E) (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) (w : (ℝ ∙ p)ᗮ) :
    actualGram p b w = chartFactor w ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j
  unfold actualGram
  rw [fderiv_stereoInvFun_perp_gram p hp w (b i) (b j)]
  simp only [chartFactor, ← Submodule.norm_coe, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, ← Submodule.coe_inner, b.inner_eq_ite]

theorem det_actualGram {k : ℕ} (p : E) (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) (w : (ℝ ∙ p)ᗮ) :
    (actualGram p b w).det = chartDensity k w ^ 2 := by
  rw [actualGram_eq p hp b w, Matrix.det_smul]
  simp only [Fintype.card_fin, Matrix.det_one, mul_one, chartDensity]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]

theorem sqrt_det_actualGram {k : ℕ} (p : E) (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) (w : (ℝ ∙ p)ᗮ) :
    Real.sqrt (actualGram p b w).det = chartDensity k w := by
  rw [det_actualGram p hp b w, Real.sqrt_sq]
  exact (pow_pos (chartFactor_pos w) k).le

section ActualPerpendicularVolume
variable [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- Exactly the pinned canonical finite-dimensional inner-product volume:
the Haar measure of a standard orthonormal basis, with explicit Borel data.
This avoids an implicit MeasureSpace/MeasurableSpace instance diamond. -/
def perpendicularVolume (p : E) :
    letI : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
    Measure (ℝ ∙ p)ᗮ := by
  letI : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
  letI : BorelSpace (ℝ ∙ p)ᗮ := ⟨rfl⟩
  exact (stdOrthonormalBasis ℝ (ℝ ∙ p)ᗮ).toBasis.addHaar

set_option backward.isDefEq.respectTransparency false in
/-- The actual sqrt-Gram density is integrable on the true perpendicular
space, and has strictly positive finite total coordinate mass. -/
theorem actual_sqrtGram_finite_positive {k : ℕ} (p : E) (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) (hk : 1 ≤ k) :
    letI : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
    Integrable (fun w : (ℝ ∙ p)ᗮ => Real.sqrt (actualGram p b w).det)
      (perpendicularVolume p) ∧
    0 < ∫⁻ w : (ℝ ∙ p)ᗮ, ENNReal.ofReal (Real.sqrt (actualGram p b w).det)
      ∂perpendicularVolume p ∧
      (∫⁻ w : (ℝ ∙ p)ᗮ, ENNReal.ofReal (Real.sqrt (actualGram p b w).det)
        ∂perpendicularVolume p) < ∞ := by
  let : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
  let : BorelSpace (ℝ ∙ p)ᗮ := ⟨rfl⟩
  have : (perpendicularVolume p).IsAddHaarMeasure := by
    dsimp only [perpendicularVolume]
    infer_instance
  have hd : finrank ℝ (ℝ ∙ p)ᗮ = k := by
    simpa using Module.finrank_eq_card_basis b.toBasis
  simp_rw [sqrt_det_actualGram p hp b]
  exact ⟨chartDensity_integrable (μ := perpendicularVolume p) k hd hk,
    chartDensity_lintegral_pos_lt_top (μ := perpendicularVolume p) k hd hk⟩

set_option backward.isDefEq.respectTransparency false in
/-- The selected concrete perpendicular measure is exactly transported by
actual orthonormal Euclidean coordinates. -/
theorem actual_frame_measurePreserving {k : ℕ} (p : E)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) :
    letI : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
    MeasurePreserving b.repr (perpendicularVolume p) volume := by
  let : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
  let : BorelSpace (ℝ ∙ p)ᗮ := ⟨rfl⟩
  exact b.measurePreserving_repr
end ActualPerpendicularVolume

/-- No frame-existence premise is needed for an actual unit point in ambient
dimension k+1: use the pinned orthogonal-singleton basis constructor. -/
def canonicalFrame (k : ℕ) [Fact (finrank ℝ E = k + 1)] (p : E) (hp : ‖p‖ = 1) :
    OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ :=
  OrthonormalBasis.fromOrthogonalSpanSingleton k (by
    intro h
    simp [h] at hp)

section CanonicalPositiveDimension
variable (k : ℕ) [Fact (finrank ℝ E = k + 1)]

/-- Actual all-positive-dimensional specialization, with the frame constructed
rather than postulated. Circle dimension k=1 is included. -/
theorem canonical_sqrtGram_finite_positive
    (p : E) (hp : ‖p‖ = 1) (hk : 1 ≤ k) :
    letI : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ k
    letI : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
    let b := canonicalFrame k p hp
    Integrable (fun w : (ℝ ∙ p)ᗮ => Real.sqrt (actualGram p b w).det)
      (perpendicularVolume p) ∧
    0 < ∫⁻ w : (ℝ ∙ p)ᗮ, ENNReal.ofReal (Real.sqrt (actualGram p b w).det)
      ∂perpendicularVolume p ∧
      (∫⁻ w : (ℝ ∙ p)ᗮ, ENNReal.ofReal (Real.sqrt (actualGram p b w).det)
        ∂perpendicularVolume p) < ∞ := by
  let : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ k
  let : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
  exact actual_sqrtGram_finite_positive p hp (canonicalFrame k p hp) hk
end CanonicalPositiveDimension

end NumStability.Geometry.Sphere.Stereographic

end
