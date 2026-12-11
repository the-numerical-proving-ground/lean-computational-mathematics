import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelGeometry
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialGamma

/-!
# Actual polynomial kernel seeds and their powers

The geometric seed has a genuine bundled smooth representative in the original
polynomial image of degree at most one. Every natural power lies in the actual
degree-bounded polynomial image with bound equal to that exponent. Pointwise
values and bounds agree with the actual Frobenius seed, including dimension
zero. Normalization and approximation are separate results.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelFunctions
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialGamma OrthogonalPolynomialKernelGeometry
/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The smooth atlas of the special orthogonal group, with charts valued in `Skew n`. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- The smooth function `A ↦ 1 - (2 * n - 2 * trace A) / (8 * (n + 1))`. -/
def smoothSeed (n : ℕ) : SmoothFunctions n :=
  1 - (1 / (8 * ((n : ℝ) + 1))) •
    (algebraMap ℝ (SmoothFunctions n) (2 * (n : ℝ)) -
      (2 : ℝ) • ∑ i : Fin n, coordinate (i,i))

theorem smoothSeed_apply {n : ℕ} (A : SpecialOrthogonal n) : smoothSeed n A = kernelSeed A := by
  have hsum : (∑ i : Fin n, coordinate (i,i) : SmoothFunctions n) A =
      ∑ i : Fin n, A.val i i := by
    change (ContMDiffMap.evalRingHom A) (∑ i : Fin n, coordinate (i,i)) = _
    rw [map_sum]
    rfl
  change 1 - (1 / (8 * ((n : ℝ) + 1))) *
    (2 * (n : ℝ) - 2 * ((∑ i : Fin n, coordinate (i,i) : SmoothFunctions n) A)) = kernelSeed A
  rw [hsum]
  rw [kernelSeed, distanceEnergy_eq_trace]
  change 1 - (1 / (8 * ((n : ℝ) + 1))) *
    (2 * (n : ℝ) - 2 * (∑ i : Fin n, A.val i i)) =
    1 - (2 * (n : ℝ) - 2 * (∑ i : Fin n, A.val i i)) / (8 * ((n : ℝ) + 1))
  ring

theorem coordinate_mem_polynomialSpace_one (n : ℕ) (ij : Variables n) :
    coordinate ij ∈ polynomialSpace n 1 := by
  apply Submodule.mem_map.mpr
  refine ⟨MvPolynomial.X ij, ?_, polynomialEval_X ij⟩
  simp [MvPolynomial.mem_restrictTotalDegree]

theorem smoothSeed_mem_polynomialSpace (n : ℕ) : smoothSeed n ∈ polynomialSpace n 1 := by
  unfold smoothSeed
  apply (polynomialSpace n 1).sub_mem (polynomialSpace_contains_one n 1)
  apply (polynomialSpace n 1).smul_mem
  apply (polynomialSpace n 1).sub_mem (polynomialSpace_contains_constants n 1 _)
  apply (polynomialSpace n 1).smul_mem
  exact Submodule.sum_mem _ (fun i _ => coordinate_mem_polynomialSpace_one n (i,i))

theorem smoothSeed_pow_mem_polynomialSpace (n m : ℕ) :
    smoothSeed n ^ m ∈ polynomialSpace n m := by
  induction m with
  | zero => simpa using polynomialSpace_contains_one n 0
  | succ m ih =>
      simpa only [pow_succ] using polynomialSpace_mul_mem
        (smoothSeed n ^ m) (smoothSeed n) ih (smoothSeed_mem_polynomialSpace n)

theorem smoothSeed_pow_apply {n : ℕ} (m : ℕ) (A : SpecialOrthogonal n) :
    (smoothSeed n ^ m) A = kernelSeed A ^ m := by
  simp only [ContMDiffMap.coe_pow, Pi.pow_apply, smoothSeed_apply]

theorem smoothSeed_pow_bounds {n : ℕ} (m : ℕ) (A : SpecialOrthogonal n) :
    ((1 : ℝ) / 2) ^ m ≤ (smoothSeed n ^ m) A ∧ (smoothSeed n ^ m) A ≤ 1 := by
  rw [smoothSeed_pow_apply]
  have hb := kernelSeed_bounds A
  constructor
  · gcongr
    exact hb.1
  · calc
      kernelSeed A ^ m ≤ (1 : ℝ) ^ m := pow_le_pow_left₀ (by linarith [hb.1]) hb.2 m
      _ = 1 := one_pow m

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelFunctions
