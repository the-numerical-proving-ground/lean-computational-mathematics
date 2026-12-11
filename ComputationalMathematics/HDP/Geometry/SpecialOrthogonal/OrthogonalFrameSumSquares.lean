import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameScalarCalculus
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Commutation of the actual invariant-frame sum of squares

The frame sum of squares commutes with every actual invariant scalar frame
derivative on genuine bundled smooth functions. Direction linearity is proved
from the actual left readout, and the representation law is the true scalar
commutator. Full normalized Frobenius basis expansion and ad-invariance make
the coefficient matrix skew; a finite index swap cancels symmetric operator
products. No Casimir identity is a premise. The O and SO results include all
natural dimensions and empty basis cases. This remains a frame operator
result; Laplace-Beltrami and heat identifications are separate obligations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameSumSquares
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalFrameScalarCalculus
  OrthogonalTangentFrame OrthogonalCanonicalCurvatureTrace OrthogonalSmoothGroup

section FiniteCancellation
variable {ι S F : Type*} [Fintype ι]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [AddCommGroup F] [Module ℝ F]

/-- Full-basis expansion and skew coefficients cancel the symmetric products.
This is an unconditional finite linear-algebra calculation. -/
theorem sum_symmetric_comp_eq_zero (b : OrthonormalBasis ι ℝ S)
    (D : S →ₗ[ℝ] Module.End ℝ F) (T : S →ₗ[ℝ] S)
    (hT : ∀ x y, inner ℝ x (T y) = -inner ℝ y (T x)) :
    (∑ i, (D (T (b i)) * D (b i) + D (b i) * D (T (b i)))) = 0 := by
  classical
  let c : ι → ι → ℝ := fun i j => inner ℝ (b j) (T (b i))
  have hc (i j : ι) : c i j = -c j i := hT (b j) (b i)
  let s : Module.End ℝ F := ∑ i, ∑ j, c i j • (D (b j) * D (b i) + D (b i) * D (b j))
  have hneg : s = -s := by
    calc
      s = ∑ i, ∑ j, c j i • (D (b i) * D (b j) + D (b j) * D (b i)) := by
        dsimp only [s]
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, (-c i j) • (D (b j) * D (b i) + D (b i) * D (b j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [hc j i]
        congr 1
        exact add_comm _ _
      _ = -s := by
        simp only [neg_smul, Finset.sum_neg_distrib]
        rfl
  have htwo : (2 : ℝ) • s = 0 := by
    rw [two_smul]
    calc
      s + s = -s + s := congrArg (fun z => z + s) hneg
      _ = 0 := neg_add_cancel s
  have hs : s = 0 := (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hExpand (i : ι) : D (T (b i)) = ∑ j, c i j • D (b j) := by
    calc
      D (T (b i)) = D (∑ j, inner ℝ (b j) (T (b i)) • b j) :=
        congrArg D (b.sum_repr' (T (b i))).symm
      _ = ∑ j, c i j • D (b j) := by
        simp only [map_sum, map_smul, c]
  calc
    (∑ i, (D (T (b i)) * D (b i) + D (b i) * D (T (b i)))) = s := by
      dsimp only [s]
      simp only [hExpand, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm, smul_add, Finset.sum_add_distrib]
    _ = 0 := hs

/-- Centrality follows from the proved skew-coefficient cancellation and an
actual representation commutator, rather than a supplied Casimir identity. -/
theorem sum_square_commute (b : OrthonormalBasis ι ℝ S)
    (D : S →ₗ[ℝ] Module.End ℝ F) (K : S) (T : S →ₗ[ℝ] S)
    (hT : ∀ x y, inner ℝ x (T y) = -inner ℝ y (T x))
    (hcomm : ∀ x, D x * D K - D K * D x = D (T x)) :
    (∑ i, D (b i) * D (b i)) * D K = D K * (∑ i, D (b i) * D (b i)) := by
  classical
  have hz := sum_symmetric_comp_eq_zero b D T hT
  apply sub_eq_zero.mp
  calc
    (∑ i, D (b i) * D (b i)) * D K - D K * (∑ i, D (b i) * D (b i)) =
        ∑ i, ((D (b i) * D (b i)) * D K - D K * (D (b i) * D (b i))) := by
      simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = ∑ i, (D (T (b i)) * D (b i) + D (b i) * D (T (b i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [← hcomm (b i), sub_mul, mul_sub, mul_assoc]
      abel
    _ = 0 := hz
end FiniteCancellation

/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
/-- The Frobenius inner product on real skew-symmetric matrices. -/
local instance skewInner (n : ℕ) : InnerProductSpace ℝ (Skew n) :=
  FrobeniusInnerProduct.skewInnerProductSpace n

/-- Frobenius ad-invariance gives the required skew coefficients for the
actual explicit right commutator on the existing skew submodule. -/
theorem skew_ad_right_inner {n : ℕ} (K X Y : Skew n) :
    inner ℝ X (skewCommutatorBilinear n Y K) =
      -inner ℝ Y (skewCommutatorBilinear n X K) := by
  change @inner ℝ (Mat n) _ X.val (SkewCommutatorEnergy.commutator Y.val K.val) =
    -@inner ℝ (Mat n) _ Y.val (SkewCommutatorEnergy.commutator X.val K.val)
  rw [← real_inner_comm X.val (SkewCommutatorEnergy.commutator Y.val K.val),
    SkewFrobeniusConnectionAlgebra.frobenius_ad_invariant Y K X,
    SkewFrobeniusConnectionAlgebra.commutator_swap K.val X.val, inner_neg_right]

/-- The chosen charts of the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) := OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) := OrthogonalSmoothAtlas.isManifold n
/-- The chosen charts of the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) := SpecialOrthogonalSmoothAtlas.isManifold n

/-- Actual first-slot frame direction linearity follows from the existing
actual left-readout inverse and actual scalar derivative linearity. -/
theorem orthogonalFrameDeriv_direction_add {n : ℕ} (K L : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) :
    orthogonalFrameDeriv (K + L) f = orthogonalFrameDeriv K f + orthogonalFrameDeriv L f := by
  apply ContMDiffMap.ext
  intro A
  simp only [ContMDiffMap.coe_add, Pi.add_apply, orthogonalFrameDeriv_apply,
    orthogonalFrame_eq_readout_symm, map_add]

theorem orthogonalFrameDeriv_direction_smul {n : ℕ} (c : ℝ) (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) :
    orthogonalFrameDeriv (c • K) f = c • orthogonalFrameDeriv K f := by
  apply ContMDiffMap.ext
  intro A
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, orthogonalFrameDeriv_apply,
    orthogonalFrame_eq_readout_symm, map_smul]

/-- The actual scalar frame derivative is linear in both the skew direction
and the genuine bundled smooth function. -/
def orthogonalFrameDerivation (n : ℕ) : Skew n →ₗ[ℝ] Module.End ℝ (ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) where
  toFun K :=
    { toFun := orthogonalFrameDeriv K
      map_add' := orthogonalFrameDeriv_add K
      map_smul' := by intro c f; exact orthogonalFrameDeriv_smul K c f }
  map_add' K L := by
    apply LinearMap.ext
    intro f
    exact orthogonalFrameDeriv_direction_add K L f
  map_smul' c K := by
    apply LinearMap.ext
    intro f
    exact orthogonalFrameDeriv_direction_smul c K f

@[simp] theorem orthogonalFrameDerivation_apply {n : ℕ} (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) :
    orthogonalFrameDerivation n K f = orthogonalFrameDeriv K f := rfl

/-- This representation law is the proved true scalar frame commutator. -/
theorem orthogonalFrameDerivation_commutator {n : ℕ} (K L : Skew n) :
    orthogonalFrameDerivation n K * orthogonalFrameDerivation n L -
      orthogonalFrameDerivation n L * orthogonalFrameDerivation n K =
        orthogonalFrameDerivation n (skewCommutatorBilinear n K L) := by
  apply LinearMap.ext
  intro f
  exact orthogonalFrameDeriv_commutator K L f

/-- Actual frame sum of squares commutes with every actual invariant scalar
frame derivative; all representation/skewness hypotheses are proved above. -/
theorem orthogonalFrameSumSquares_commute {n : ℕ} (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) :
    orthogonalFrameSumSquares (orthogonalFrameDeriv K f) =
      orthogonalFrameDeriv K (orthogonalFrameSumSquares f) := by
  have hh := sum_square_commute (SkewOrthonormalBasis.basis n) (orthogonalFrameDerivation n) K
    ((skewCommutatorBilinear n).flip K) (skew_ad_right_inner K)
    (fun L => orthogonalFrameDerivation_commutator L K)
  have heval := congrArg (fun D : Module.End ℝ (ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) => D f) hh
  simpa only [orthogonalFrameSumSquares, mul_apply_eq_comp, LinearMap.sum_apply,
    orthogonalFrameDerivation_apply] using heval

/-- Actual first-slot frame direction linearity follows from the existing
actual left-readout inverse and actual scalar derivative linearity. -/
theorem specialFrameDeriv_direction_add {n : ℕ} (K L : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) :
    specialFrameDeriv (K + L) f = specialFrameDeriv K f + specialFrameDeriv L f := by
  apply ContMDiffMap.ext
  intro A
  simp only [ContMDiffMap.coe_add, Pi.add_apply, specialFrameDeriv_apply,
    specialFrame_eq_readout_symm, map_add]

theorem specialFrameDeriv_direction_smul {n : ℕ} (c : ℝ) (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) :
    specialFrameDeriv (c • K) f = c • specialFrameDeriv K f := by
  apply ContMDiffMap.ext
  intro A
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, specialFrameDeriv_apply,
    specialFrame_eq_readout_symm, map_smul]

/-- The actual scalar frame derivative is linear in both the skew direction
and the genuine bundled smooth function. -/
def specialFrameDerivation (n : ℕ) : Skew n →ₗ[ℝ] Module.End ℝ (ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) where
  toFun K :=
    { toFun := specialFrameDeriv K
      map_add' := specialFrameDeriv_add K
      map_smul' := by intro c f; exact specialFrameDeriv_smul K c f }
  map_add' K L := by
    apply LinearMap.ext
    intro f
    exact specialFrameDeriv_direction_add K L f
  map_smul' c K := by
    apply LinearMap.ext
    intro f
    exact specialFrameDeriv_direction_smul c K f

@[simp] theorem specialFrameDerivation_apply {n : ℕ} (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) :
    specialFrameDerivation n K f = specialFrameDeriv K f := rfl

/-- This representation law is the proved true scalar frame commutator. -/
theorem specialFrameDerivation_commutator {n : ℕ} (K L : Skew n) :
    specialFrameDerivation n K * specialFrameDerivation n L -
      specialFrameDerivation n L * specialFrameDerivation n K =
        specialFrameDerivation n (skewCommutatorBilinear n K L) := by
  apply LinearMap.ext
  intro f
  exact specialFrameDeriv_commutator K L f

/-- Actual frame sum of squares commutes with every actual invariant scalar
frame derivative; all representation/skewness hypotheses are proved above. -/
theorem specialFrameSumSquares_commute {n : ℕ} (K : Skew n) (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) :
    specialFrameSumSquares (specialFrameDeriv K f) =
      specialFrameDeriv K (specialFrameSumSquares f) := by
  have hh := sum_square_commute (SkewOrthonormalBasis.basis n) (specialFrameDerivation n) K
    ((skewCommutatorBilinear n).flip K) (skew_ad_right_inner K)
    (fun L => specialFrameDerivation_commutator L K)
  have heval := congrArg (fun D : Module.End ℝ (ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) => D f) hh
  simpa only [specialFrameSumSquares, mul_apply_eq_comp, LinearMap.sum_apply,
    specialFrameDerivation_apply] using heval

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameSumSquares
