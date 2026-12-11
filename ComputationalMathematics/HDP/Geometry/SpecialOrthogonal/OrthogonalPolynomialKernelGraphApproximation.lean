import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelSmoothing

/-!
# Polynomial approximation for the actual smooth frame-operator graph

Scalar frame commutation and finite summation prove commutation with the
actual specialFrameSumSquares operator. The same degree-m smooth polynomial
approximants converge both in function value and in frame-operator value,
each measured in the original canonical C(SO) sup norm. This concerns the
smooth frame operator, without asserting a closed C0 generator domain.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelGraphApproximation
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialDensity OrthogonalPolynomialKernelProbability
  OrthogonalPolynomialKernelSmoothing OrthogonalFrameScalarCalculus
/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The chosen charts of the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
/-- The Borel σ-algebra of the Frobenius metric on special orthogonal matrices. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

/-- Finite sums commute with actual smoothing because its literal integral is linear. -/
theorem smoothing_sum {ι : Type*} [Fintype ι] (n m : ℕ) (f : ι → SmoothFunctions n) :
    smoothing n m (smoothToContinuous n (∑ i, f i)) =
      ∑ i, smoothing n m (smoothToContinuous n (f i)) := by
  classical
  apply ContMDiffMap.ext
  intro A
  have heval (h : ι → SmoothFunctions n) (D : SpecialOrthogonal n) :
      (∑ i, h i) D = ∑ i, h i D := by
    exact map_sum (ContMDiffMap.evalRingHom D) h Finset.univ
  calc
    _ = ∫ B, normalizedSeed n m B * (∑ i, f i) (B * A) ∂probabilityHaar n :=
      smoothing_apply n m (smoothToContinuous n (∑ i, f i)) A
    _ = ∫ B, ∑ i, normalizedSeed n m B * f i (B * A) ∂probabilityHaar n := by
      apply integral_congr_ae
      exact ae_of_all _ fun B => by
        change normalizedSeed n m B * (∑ i, f i) (B * A) =
          ∑ i, normalizedSeed n m B * f i (B * A)
        rw [heval, Finset.mul_sum]
    _ = ∑ i, ∫ B, normalizedSeed n m B * f i (B * A) ∂probabilityHaar n := by
      apply integral_finsetSum
      intro i hi
      exact ((normalizedSeed n m).contMDiff.continuous.mul
        ((f i).contMDiff.continuous.comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    _ = (∑ i, smoothing n m (smoothToContinuous n (f i))) A := by
      rw [heval]
      apply Finset.sum_congr rfl
      intro i hi
      exact (smoothing_apply n m (smoothToContinuous n (f i)) A).symm

/-- Apply genuine frame commutation twice; no second-derivative profile is assumed. -/
theorem smoothing_twiceFrameDeriv (n m : ℕ) (K L : Skew n) (f : SmoothFunctions n) :
    specialFrameDeriv K (specialFrameDeriv L (smoothing n m (smoothToContinuous n f))) =
      smoothing n m (smoothToContinuous n (specialFrameDeriv K (specialFrameDeriv L f))) := by
  rw [smoothing_commutes_specialFrameDeriv n m L f,
    smoothing_commutes_specialFrameDeriv n m K (specialFrameDeriv L f)]

/-- The actual normalized finite basis sum of genuine iterated derivatives commutes with smoothing. -/
theorem smoothing_commutes_specialFrameSumSquares (n m : ℕ) (f : SmoothFunctions n) :
    specialFrameSumSquares (smoothing n m (smoothToContinuous n f)) =
      smoothing n m (smoothToContinuous n (specialFrameSumSquares f)) := by
  classical
  unfold specialFrameSumSquares
  simp_rw [smoothing_twiceFrameDeriv n m]
  exact (smoothing_sum n m (fun p : SkewOrthonormalBasis.UpperPair n =>
    specialFrameDeriv (SkewOrthonormalBasis.basis n p)
      (specialFrameDeriv (SkewOrthonormalBasis.basis n p) f))).symm

/-- Actual smooth polynomial approximants converge in the original C(SO) norm. -/
theorem smoothing_continuous_tendsto (n : ℕ) (f : SmoothFunctions n) :
    Tendsto (fun m : ℕ => smoothToContinuous n (smoothing n m (smoothToContinuous n f)))
      atTop (𝓝 (smoothToContinuous n f)) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (smoothing_tendstoUniformly n (smoothToContinuous n f))

/-- Their actual frame-operator values converge in the same original C(SO) norm. -/
theorem frameSumSquares_smoothing_continuous_tendsto (n : ℕ) (f : SmoothFunctions n) :
    Tendsto (fun m : ℕ => smoothToContinuous n
      (specialFrameSumSquares (smoothing n m (smoothToContinuous n f))))
      atTop (𝓝 (smoothToContinuous n (specialFrameSumSquares f))) := by
  simpa only [smoothing_commutes_specialFrameSumSquares] using
    smoothing_continuous_tendsto n (specialFrameSumSquares f)

/-- A genuine polynomial approximation of the graph of the actual smooth frame operator.
This statement is not an assertion about a closed C0 generator domain. -/
theorem exists_polynomial_graph_approximation (n : ℕ) (f : SmoothFunctions n) :
    ∃ g : ℕ → SmoothFunctions n,
      (∀ m, g m ∈ polynomialSpace n m) ∧
      Tendsto (fun m => smoothToContinuous n (g m)) atTop (𝓝 (smoothToContinuous n f)) ∧
      Tendsto (fun m => smoothToContinuous n (specialFrameSumSquares (g m))) atTop
        (𝓝 (smoothToContinuous n (specialFrameSumSquares f))) := by
  refine ⟨fun m => smoothing n m (smoothToContinuous n f), ?_, ?_, ?_⟩
  · intro m
    exact smoothing_mem_polynomialSpace n m (smoothToContinuous n f)
  · exact smoothing_continuous_tendsto n f
  · exact frameSumSquares_smoothing_continuous_tendsto n f

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelGraphApproximation
