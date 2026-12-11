import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameGammaTwo
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalHaarIntegrationByParts
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusMultiplication
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Chordal Frobenius Lipschitz bounds for actual SO frame derivatives

The genuine exponential orbit has constant ambient Frobenius speed. The mean
value inequality and an explicit named chordal-distance hypothesis bound its
scalar derivative. Full normalized-basis reconstruction gives the actual
frame carré du champ bound without a dimension factor. The default subtype
metric is never used for the Lipschitz hypothesis. All natural dimensions,
including empty skew bases, are retained.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold BigOperators NNReal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameGradientBound
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalFrameScalarCalculus
  OrthogonalFrameSumSquares OrthogonalFrameGammaTwo OrthogonalHaarIntegrationByParts
  SkewExponentialFlow FrobeniusMultiplication FrobeniusInnerProduct Frobenius

/-- A full orthonormal basis bounds all coefficient squares by the square of
an actual linear-functional bound, with no cardinality loss. -/
theorem sum_sq_basis_le_of_linear_bound {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (l : E →ₗ[ℝ] ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ v, |l v| ≤ L * ‖v‖) :
    (∑ i, (l (b i)) ^ 2) ≤ L ^ 2 := by
  classical
  let G : E := ∑ i, l (b i) • b i
  have hRep (v : E) : l v = inner ℝ G v := by
    calc
      l v = l (∑ i, inner ℝ (b i) v • b i) := congrArg l (b.sum_repr' v).symm
      _ = ∑ i, inner ℝ (b i) v * l (b i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = inner ℝ G v := by
        dsimp only [G]
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro i hi
        calc
          inner ℝ (b i) v * l (b i) = l (b i) * inner ℝ (b i) v := mul_comm _ _
          _ = inner ℝ (l (b i) • b i) v :=
            (real_inner_smul_left (b i) v (l (b i))).symm
  have hnorm : ‖G‖ ^ 2 = ∑ i, (l (b i)) ^ 2 := by
    rw [← b.sum_sq_inner_left G]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hRep (b i)]
  have hself : l G = ‖G‖ ^ 2 := by rw [hRep, real_inner_self_eq_norm_sq]
  have hsq : ‖G‖ ^ 2 ≤ L * ‖G‖ := by
    calc
      ‖G‖ ^ 2 = l G := hself.symm
      _ ≤ |l G| := le_abs_self _
      _ ≤ L * ‖G‖ := hl G
  have hn : ‖G‖ ≤ L := by nlinarith [norm_nonneg G]
  rw [← hnorm]
  nlinarith [norm_nonneg G]

/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) := matrixInnerProductSpace n
/-- The Frobenius inner product on real skew-symmetric matrices. -/
local instance skewInner (n : ℕ) : InnerProductSpace ℝ (Skew n) := skewInnerProductSpace n
/-- The charted-space structure on the special orthogonal group, modelled on skew-symmetric
matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- The named chordal distance is precisely the existing ambient Frobenius
norm of the difference; no subtype metric substitution is used. -/
theorem frobeniusDistance_eq_norm_sub {n : ℕ} (A B : SpecialOrthogonal n) :
    frobeniusDistance n A B = ‖(A : Mat n) - (B : Mat n)‖ := by
  rw [frobeniusDistance_eq]
  have hs : (∑ ij : Fin n × Fin n, (A.val ij.1 ij.2 - B.val ij.1 ij.2) ^ 2) =
      ‖(A : Mat n) - (B : Mat n)‖ ^ 2 := by
    rw [norm_matrix_sq_eq_entry_sum]
    simp only [Fintype.sum_prod_type, Matrix.sub_apply]
  rw [hs, Real.sqrt_sq (norm_nonneg _)]

/-- Actual ambient speed of the genuine translated exponential curve. -/
theorem specialOrbit_ambient_deriv_norm {n : ℕ} (K : Skew n)
    (A : SpecialOrthogonal n) (t : ℝ) :
    ‖deriv (fun s => (A : Mat n) * flowMatrix K s) t‖ = ‖K‖ := by
  rw [(left_mul_flow_hasDerivAt K (A : Mat n) t).deriv,
    norm_mul_left (A : Mat n) (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1,
    norm_mul_left (flowMatrix K t) (flowMatrix_orthogonal K t)]
  rfl

/-- The actual exponential orbit is globally Lipschitz in the ambient
Frobenius norm, by its proved constant speed. -/
theorem specialOrbit_ambient_lipschitz {n : ℕ} (K : Skew n)
    (A : SpecialOrthogonal n) :
    LipschitzWith ‖K‖₊ (fun s => (A : Mat n) * flowMatrix K s) := by
  apply lipschitzWith_of_nnNorm_deriv_le
    (fun t => (left_mul_flow_hasDerivAt K (A : Mat n) t).differentiableAt)
  intro t
  exact_mod_cast (specialOrbit_ambient_deriv_norm K A t).le

/-- The explicit chordal hypothesis transfers to the genuine scalar orbit. -/
theorem specialOrbit_scalar_lipschitz {n : ℕ}
    (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞)
    (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B)
    (K : Skew n) (A : SpecialOrthogonal n) :
    LipschitzWith (L * ‖K‖₊) (fun t => f (specialOrbit K A t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq]
  calc
    |f (specialOrbit K A s) - f (specialOrbit K A t)| ≤
        (L : ℝ) * frobeniusDistance n (specialOrbit K A s) (specialOrbit K A t) :=
      hLip _ _
    _ = (L : ℝ) * dist ((A : Mat n) * flowMatrix K s)
        ((A : Mat n) * flowMatrix K t) := by
      rw [frobeniusDistance_eq_norm_sub, dist_eq_norm]
      rfl
    _ ≤ (L : ℝ) * ((‖K‖₊ : ℝ) * dist s t) :=
      mul_le_mul_of_nonneg_left ((specialOrbit_ambient_lipschitz K A).dist_le_mul s t)
        L.coe_nonneg
    _ = ((L * ‖K‖₊ : ℝ≥0) : ℝ) * dist s t := by
      simp only [NNReal.coe_mul, mul_assoc]

/-- The actual scalar frame derivative has the correct Frobenius Lipschitz
normalization, obtained from the actual orbit derivative. -/
theorem specialFrameDeriv_abs_le {n : ℕ}
    (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞)
    (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B)
    (K : Skew n) (A : SpecialOrthogonal n) :
    |specialFrameDeriv K f A| ≤ (L : ℝ) * ‖K‖ := by
  have h := (specialOrbit_scalar_hasDerivAt K f A 0).le_of_lipschitz
    (specialOrbit_scalar_lipschitz f L hLip K A)
  simpa only [specialOrbit_zero, Real.norm_eq_abs, NNReal.coe_mul, coe_nnNorm] using h

/-- The actual normalized frame carré du champ is bounded by L². This
uses every normalized basis vector via a single functional representer. -/
theorem specialFrameGamma_le_sq {n : ℕ}
    (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞)
    (L : ℝ≥0)
    (hLip : ∀ A B, |f A - f B| ≤ (L : ℝ) * frobeniusDistance n A B)
    (A : SpecialOrthogonal n) : specialFrameGamma f A ≤ (L : ℝ) ^ 2 := by
  let l : Skew n →ₗ[ℝ] ℝ :=
    { toFun := fun K => specialFrameDeriv K f A
      map_add' := by
        intro K J
        exact congrArg (fun g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ)
          (SpecialOrthogonal n) ℝ ∞ => g A) (specialFrameDeriv_direction_add K J f)
      map_smul' := by
        intro c K
        exact congrArg (fun g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ)
          (SpecialOrthogonal n) ℝ ∞ => g A) (specialFrameDeriv_direction_smul c K f) }
  have h := sum_sq_basis_le_of_linear_bound (SkewOrthonormalBasis.basis n) l
    L.coe_nonneg (fun K => specialFrameDeriv_abs_le f L hLip K A)
  simpa only [specialFrameGamma_apply, l] using! h

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameGradientBound
