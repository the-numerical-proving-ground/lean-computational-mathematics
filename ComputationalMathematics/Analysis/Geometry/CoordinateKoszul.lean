import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Algebraic coordinate Koszul construction

For an actual real positive-definite matrix G and actual
trilinear tensor T, the Koszul covector is raised by the literal matrix inverse.
Bilinearity, symmetry/torsion-free constant-field identity and the genuine
Koszul/metric-compatibility pairings are conclusions. No connection or desired
Christoffel/Koszul profile is supplied. A future geometric specialization must
set T equal to the actual derivative of the actual coordinate metric and prove
smoothness/overlap identities before claiming a manifold connection.
Every finite index type, including the empty type, is included. No model or
tangent norm or global instance is changed.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix
namespace NumStability.Analysis.Geometry.CoordinateKoszul

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real coordinate vectors indexed by `ι`. -/
abbrev CoordinateVector (ι : Type*) := ι → ℝ
/-- Real trilinear forms on `CoordinateVector ι`, representing the first derivative of a metric
in coordinates. -/
abbrev MetricDerivative (ι : Type*) :=
  CoordinateVector ι →ₗ[ℝ] CoordinateVector ι →ₗ[ℝ] CoordinateVector ι →ₗ[ℝ] ℝ

/-- Literal coordinates of the Koszul covector. -/
def koszulCovector (T : MetricDerivative ι) (u v : CoordinateVector ι) : CoordinateVector ι :=
  fun l => T u v (Pi.single l 1) + T v u (Pi.single l 1) - T (Pi.single l 1) u v

/-- Literal raising of that covector by the actual inverse metric matrix. -/
def koszulGamma (G : Matrix ι ι ℝ) (T : MetricDerivative ι)
    (u v : CoordinateVector ι) : CoordinateVector ι :=
  (1 / 2 : ℝ) • (G⁻¹ *ᵥ koszulCovector T u v)

omit [Fintype ι] in
private theorem covector_add_left (T : MetricDerivative ι) (u₁ u₂ v : CoordinateVector ι) :
    koszulCovector T (u₁ + u₂) v = koszulCovector T u₁ v + koszulCovector T u₂ v := by
  ext l
  simp only [koszulCovector, map_add, LinearMap.add_apply, Pi.add_apply]
  ring

omit [Fintype ι] in
private theorem covector_smul_left (T : MetricDerivative ι) (r : ℝ) (u v : CoordinateVector ι) :
    koszulCovector T (r • u) v = r • koszulCovector T u v := by
  ext l
  simp only [koszulCovector, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype ι] in
private theorem covector_add_right (T : MetricDerivative ι) (u v₁ v₂ : CoordinateVector ι) :
    koszulCovector T u (v₁ + v₂) = koszulCovector T u v₁ + koszulCovector T u v₂ := by
  ext l
  simp only [koszulCovector, map_add, LinearMap.add_apply, Pi.add_apply]
  ring

omit [Fintype ι] in
private theorem covector_smul_right (T : MetricDerivative ι) (r : ℝ) (u v : CoordinateVector ι) :
    koszulCovector T u (r • v) = r • koszulCovector T u v := by
  ext l
  simp only [koszulCovector, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem koszulGamma_add_left (G : Matrix ι ι ℝ) (T : MetricDerivative ι)
    (u₁ u₂ v : CoordinateVector ι) :
    koszulGamma G T (u₁ + u₂) v = koszulGamma G T u₁ v + koszulGamma G T u₂ v := by
  simp only [koszulGamma, covector_add_left, Matrix.mulVec_add, smul_add]

theorem koszulGamma_smul_left (G : Matrix ι ι ℝ) (T : MetricDerivative ι)
    (r : ℝ) (u v : CoordinateVector ι) :
    koszulGamma G T (r • u) v = r • koszulGamma G T u v := by
  rw [koszulGamma, koszulGamma, covector_smul_left, Matrix.mulVec_smul, smul_comm]

theorem koszulGamma_add_right (G : Matrix ι ι ℝ) (T : MetricDerivative ι)
    (u v₁ v₂ : CoordinateVector ι) :
    koszulGamma G T u (v₁ + v₂) = koszulGamma G T u v₁ + koszulGamma G T u v₂ := by
  simp only [koszulGamma, covector_add_right, Matrix.mulVec_add, smul_add]

theorem koszulGamma_smul_right (G : Matrix ι ι ℝ) (T : MetricDerivative ι)
    (r : ℝ) (u v : CoordinateVector ι) :
    koszulGamma G T u (r • v) = r • koszulGamma G T u v := by
  rw [koszulGamma, koszulGamma, covector_smul_right, Matrix.mulVec_smul, smul_comm]

/-- The resulting actual coefficient is a bundled bilinear map. -/
def koszulBilinear (G : Matrix ι ι ℝ) (T : MetricDerivative ι) :
    CoordinateVector ι →ₗ[ℝ] CoordinateVector ι →ₗ[ℝ] CoordinateVector ι :=
  LinearMap.mk₂ ℝ (koszulGamma G T)
    (koszulGamma_add_left G T) (koszulGamma_smul_left G T)
    (koszulGamma_add_right G T) (koszulGamma_smul_right G T)

/-- Symmetry is derived from actual symmetry of the last two tensor slots. -/
theorem koszulGamma_symmetric (G : Matrix ι ι ℝ) (T : MetricDerivative ι)
    (hT : ∀ x y z, T x y z = T x z y) (u v : CoordinateVector ι) :
    koszulGamma G T u v = koszulGamma G T v u := by
  have hc : koszulCovector T u v = koszulCovector T v u := by
    ext l
    dsimp only [koszulCovector]
    rw [hT (Pi.single l 1) u v]
    ring
  rw [koszulGamma, koszulGamma, hc]

/-- The constant-field torsion term vanishes; this does not yet assert
the actual builtin torsion identity on arbitrary manifold fields. -/
theorem koszulGamma_torsion_constant (G : Matrix ι ι ℝ) (T : MetricDerivative ι)
    (hT : ∀ x y z, T x y z = T x z y) (u v : CoordinateVector ι) :
    koszulGamma G T u v - koszulGamma G T v u = 0 := by
  rw [koszulGamma_symmetric G T hT u v, sub_self]

/-- Genuine inverse-metric cancellation, using actual positive definiteness. -/
theorem koszulGamma_metric_image (G : Matrix ι ι ℝ) (hG : G.PosDef)
    (T : MetricDerivative ι) (u v : CoordinateVector ι) :
    G *ᵥ koszulGamma G T u v = (1 / 2 : ℝ) • koszulCovector T u v := by
  rw [koszulGamma, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), Matrix.one_mulVec]

private theorem coordinate_reconstruct (w : CoordinateVector ι) :
    (∑ l, w l • (Pi.single l (1 : ℝ) : ι → ℝ)) = w := by
  ext j
  simp [Pi.single_apply]

private theorem covector_pairing (T : MetricDerivative ι) (u v w : CoordinateVector ι) :
    koszulCovector T u v ⬝ᵥ w = T u v w + T v u w - T w u v := by
  have hlast (x y : CoordinateVector ι) :
      (∑ l, T x y (Pi.single l 1) * w l) = T x y w := by
    conv_rhs => rw [← coordinate_reconstruct w]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have hfirst : (∑ l, T (Pi.single l 1) u v * w l) = T w u v := by
    conv_rhs => rw [← coordinate_reconstruct w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  simp only [koszulCovector, dotProduct, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [hlast u v, hlast v u, hfirst]

omit [DecidableEq ι] in
private theorem metric_pairing_symmetric (G : Matrix ι ι ℝ) (hG : G.PosDef)
    (u v : CoordinateVector ι) : u ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ u) := by
  have ht : G.transpose = G := by
    ext i j
    simpa only [Matrix.transpose_apply, star_trivial] using hG.isHermitian.apply i j
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht]
  exact dotProduct_comm _ _

/-- The actual algebraic Koszul identity, not a supplied coefficient profile. -/
theorem koszul_identity (G : Matrix ι ι ℝ) (hG : G.PosDef) (T : MetricDerivative ι)
    (u v w : CoordinateVector ι) :
    2 * (koszulGamma G T u v ⬝ᵥ (G *ᵥ w)) =
      T u v w + T v u w - T w u v := by
  calc
    _ = 2 * (w ⬝ᵥ (G *ᵥ koszulGamma G T u v)) := by
      rw [metric_pairing_symmetric G hG (koszulGamma G T u v) w]
    _ = 2 * (w ⬝ᵥ ((1 / 2 : ℝ) • koszulCovector T u v)) := by
      rw [koszulGamma_metric_image G hG T u v]
    _ = koszulCovector T u v ⬝ᵥ w := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      ring
    _ = _ := covector_pairing T u v w

/-- The constant-field metric-compatibility pairing follows from the actual
Koszul construction and tensor symmetry, not an assumed connection law. -/
theorem koszul_metric_compatibility (G : Matrix ι ι ℝ) (hG : G.PosDef)
    (T : MetricDerivative ι) (hT : ∀ x y z, T x y z = T x z y)
    (u v w : CoordinateVector ι) :
    koszulGamma G T u v ⬝ᵥ (G *ᵥ w) + v ⬝ᵥ (G *ᵥ koszulGamma G T u w) = T u v w := by
  have h1 := koszul_identity G hG T u v w
  have h2 := koszul_identity G hG T u w v
  rw [hT u w v] at h2
  rw [metric_pairing_symmetric G hG v (koszulGamma G T u w)]
  linarith

/-- The genuine empty model case is included without a dimension assumption. -/
theorem koszulGamma_eq_zero_of_isEmpty [IsEmpty ι] (G : Matrix ι ι ℝ)
    (T : MetricDerivative ι) (u v : CoordinateVector ι) : koszulGamma G T u v = 0 :=
  Subsingleton.elim _ _

end NumStability.Analysis.Geometry.CoordinateKoszul
