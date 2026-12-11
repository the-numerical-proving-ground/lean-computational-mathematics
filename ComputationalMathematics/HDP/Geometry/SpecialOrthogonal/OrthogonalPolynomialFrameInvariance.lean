import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialFunctions
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameSumSquares
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Data.Finsupp.Weight

/-!
# Invariant frame derivatives preserve polynomial degree on SO

The polynomial derivation sends X(i,j) to sum_k K(k,j) X(i,k). A monomial and
support calculation preserves each total-degree bound. Actual inclusion
derivatives compute the identical action on smooth matrix coordinates.

Derivation extensionality proves that polynomial evaluation intertwines this
polynomial operator with the actual canonical scalar frame derivative. The
existing polynomialSpace image, retaining its polynomial relations on SO, is
therefore stable under every canonical frame derivative and the existing frame
sum of squares, in all natural dimensions and degree bounds.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialFrameInvariance
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalTangentKernel
  OrthogonalSmoothInclusion OrthogonalTangentFrame OrthogonalLieBracket
  OrthogonalFrameScalarCalculus OrthogonalFrameSumSquares OrthogonalPolynomialFunctions

section Degree
variable {σ : Type*}

private theorem exponent_sum_sub_single {s : σ →₀ ℕ} {i : σ} (hi : s i ≠ 0) :
    (s - Finsupp.single i 1).sum (fun _ e => e) + 1 = s.sum (fun _ e => e) := by
  simpa [Finsupp.weight_apply] using
    (Finsupp.weight_sub_single_add (w := fun _ : σ => (1 : ℕ)) hi)

/-- Linear variable images preserve the same monomial total-degree bound. -/
theorem mkDerivation_monomial_totalDegree_le
    (F : σ → MvPolynomial σ ℝ) (hF : ∀ i, (F i).totalDegree ≤ 1)
    (s : σ →₀ ℕ) (r : ℝ) (d : ℕ) (hs : s.sum (fun _ e => e) ≤ d) :
    (MvPolynomial.mkDerivation ℝ F (MvPolynomial.monomial s r)).totalDegree ≤ d := by
  classical
  rw [MvPolynomial.mkDerivation_monomial]
  apply (MvPolynomial.totalDegree_smul_le r _).trans
  unfold Finsupp.sum
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  have hsi : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
  dsimp only
  rw [smul_eq_mul]
  calc
    _ ≤ (MvPolynomial.monomial (s - Finsupp.single i 1) (s i : ℝ)).totalDegree +
        (F i).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ (s - Finsupp.single i 1).sum (fun _ e => e) + 1 :=
      Nat.add_le_add (MvPolynomial.totalDegree_monomial_le _ _) (hF i)
    _ = s.sum (fun _ e => e) := exponent_sum_sub_single hsi
    _ ≤ d := hs

/-- The actual polynomial derivation preserves every bounded total-degree submodule. -/
theorem mkDerivation_mem_restrictTotalDegree
    (F : σ → MvPolynomial σ ℝ) (hF : ∀ i, (F i).totalDegree ≤ 1)
    (d : ℕ) (p : MvPolynomial σ ℝ)
    (hp : p ∈ MvPolynomial.restrictTotalDegree σ ℝ d) :
    MvPolynomial.mkDerivation ℝ F p ∈ MvPolynomial.restrictTotalDegree σ ℝ d := by
  classical
  apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
  have hpd : p.totalDegree ≤ d := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp
  rw [p.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  exact mkDerivation_monomial_totalDegree_le F hF s (p.coeff s) d
    ((MvPolynomial.le_totalDegree hs).trans hpd)
end Degree

/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen smooth atlas on the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- Literal polynomial images of actual coordinate frame derivatives. -/
def variableImage {n : ℕ} (K : Skew n) (ij : Variables n) : MvPolynomial (Variables n) ℝ :=
  ∑ k : Fin n, (K.val k ij.2) • MvPolynomial.X (ij.1, k)

/-- The derivation of the polynomial algebra in the matrix-entry variables whose value on each variable is given by `variableImage K`. -/
def polynomialFrameDerivation {n : ℕ} (K : Skew n) :
    Derivation ℝ (MvPolynomial (Variables n) ℝ) (MvPolynomial (Variables n) ℝ) :=
  MvPolynomial.mkDerivation ℝ (variableImage K)

theorem variableImage_totalDegree_le {n : ℕ} (K : Skew n) (ij : Variables n) :
    (variableImage K ij).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  exact (MvPolynomial.totalDegree_smul_le _ _).trans_eq (MvPolynomial.totalDegree_X _)

/-- Actual coordinate differentiation comes from actual inclusion/frame images. -/
theorem specialFrameDeriv_coordinate {n : ℕ} (K : Skew n) (ij : Variables n) :
    specialFrameDeriv K (coordinate ij) = polynomialEval n (variableImage K ij) := by
  apply ContMDiffMap.ext
  intro A
  let T : Mat n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (coordinateLinear ij)
  have hj := ((contMDiff_special_val n) A).mdifferentiableAt (by simp)
  have hD : modelDerivative (E := Skew n) (F := ℝ) (coordinate ij) A =
      T.comp (specialDerivative A) :=
    ((T.hasFDerivAt.hasMFDerivAt).comp A hj.hasMFDerivAt).mfderiv
  change (modelDerivative (E := Skew n) (F := ℝ) (coordinate ij) A) (specialFrame K A) = _
  rw [hD]
  change T (specialDerivative A (specialFrame K A)) = _
  rw [specialFrame_image]
  let e : SmoothFunctions n →+* ℝ := ContMDiffMap.evalRingHom A
  change ((A : Mat n) * K.val) ij.1 ij.2 = e (polynomialEval n (variableImage K ij))
  rw [Matrix.mul_apply, variableImage, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul, polynomialEval_X]
  change (A : Mat n) ij.1 k * K.val k ij.2 = K.val k ij.2 * (A : Mat n) ij.1 k
  exact mul_comm _ _

/-- This zero is a consequence of the actual scalar Leibniz rule. -/
theorem specialFrameDeriv_one {n : ℕ} (K : Skew n) :
    specialFrameDeriv K (1 : SmoothFunctions n) = 0 := by
  have h : specialFrameDeriv K (1 : SmoothFunctions n) =
      specialFrameDeriv K (1 : SmoothFunctions n) + specialFrameDeriv K 1 := by
    simpa only [one_mul, mul_one] using specialFrameDeriv_mul K (1 : SmoothFunctions n) 1
  apply ContMDiffMap.ext
  intro A
  have he := congrArg (fun f : SmoothFunctions n => f A) h
  change specialFrameDeriv K (1 : SmoothFunctions n) A = 0
  change specialFrameDeriv K (1 : SmoothFunctions n) A =
    specialFrameDeriv K (1 : SmoothFunctions n) A + specialFrameDeriv K (1 : SmoothFunctions n) A at he
  linarith

/-- Universal derivation extensionality proves actual polynomial evaluation
intertwines the genuine scalar frame derivative and the explicit polynomial derivation. -/
theorem specialFrameDeriv_polynomialEval {n : ℕ} (K : Skew n)
    (p : MvPolynomial (Variables n) ℝ) :
    specialFrameDeriv K (polynomialEval n p) = polynomialEval n (polynomialFrameDerivation K p) := by
  let : Algebra (MvPolynomial (Variables n) ℝ) (SmoothFunctions n) := (polynomialEval n).toAlgebra
  let D₁ : Derivation ℝ (MvPolynomial (Variables n) ℝ) (SmoothFunctions n) :=
    { toLinearMap := (specialFrameDerivation n K).comp (polynomialEval n).toLinearMap
      map_one_eq_zero' := by
        change specialFrameDeriv K (polynomialEval n 1) = 0
        rw [map_one]
        exact specialFrameDeriv_one K
      leibniz' := by
        intro p q
        change specialFrameDeriv K (polynomialEval n (p * q)) =
          polynomialEval n p * specialFrameDeriv K (polynomialEval n q) +
            polynomialEval n q * specialFrameDeriv K (polynomialEval n p)
        rw [map_mul, specialFrameDeriv_mul]
        rw [mul_comm (specialFrameDeriv K (polynomialEval n p)) (polynomialEval n q)] }
  let D₂ : Derivation ℝ (MvPolynomial (Variables n) ℝ) (SmoothFunctions n) :=
    { toLinearMap := (polynomialEval n).toLinearMap.comp (polynomialFrameDerivation K).toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := by
        intro p q
        change polynomialEval n (polynomialFrameDerivation K (p * q)) =
          polynomialEval n p * polynomialEval n (polynomialFrameDerivation K q) +
            polynomialEval n q * polynomialEval n (polynomialFrameDerivation K p)
        rw [Derivation.leibniz]
        simp only [smul_eq_mul, map_add, map_mul] }
  have hD : D₁ = D₂ := MvPolynomial.derivation_ext fun ij => by
    change specialFrameDeriv K (polynomialEval n (MvPolynomial.X ij)) =
      polynomialEval n (polynomialFrameDerivation K (MvPolynomial.X ij))
    rw [polynomialEval_X]
    change specialFrameDeriv K (coordinate ij) =
      polynomialEval n (MvPolynomial.mkDerivation ℝ (variableImage K) (MvPolynomial.X ij))
    rw [MvPolynomial.mkDerivation_X]
    exact specialFrameDeriv_coordinate K ij
  exact congrArg (fun D : Derivation ℝ (MvPolynomial (Variables n) ℝ) (SmoothFunctions n) => D p) hD

/-- Every actual canonical frame derivative preserves the same actual bounded polynomial space. -/
theorem specialFrameDeriv_mem_polynomialSpace {n d : ℕ} (K : Skew n) (f : SmoothFunctions n)
    (hf : f ∈ polynomialSpace n d) : specialFrameDeriv K f ∈ polynomialSpace n d := by
  rcases Submodule.mem_map.mp hf with ⟨p, hp, rfl⟩
  refine Submodule.mem_map.mpr ⟨polynomialFrameDerivation K p, ?_, ?_⟩
  · exact mkDerivation_mem_restrictTotalDegree (variableImage K) (variableImage_totalDegree_le K) d p hp
  · exact (specialFrameDeriv_polynomialEval K p).symm

/-- The existing actual frame sum of squares preserves the identical polynomialSpace. -/
theorem specialFrameSumSquares_mem_polynomialSpace {n d : ℕ} (f : SmoothFunctions n)
    (hf : f ∈ polynomialSpace n d) : specialFrameSumSquares f ∈ polynomialSpace n d := by
  unfold specialFrameSumSquares
  exact (polynomialSpace n d).sum_mem fun p _ =>
    specialFrameDeriv_mem_polynomialSpace (SkewOrthonormalBasis.basis n p) _
      (specialFrameDeriv_mem_polynomialSpace (SkewOrthonormalBasis.basis n p) f hf)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialFrameInvariance
