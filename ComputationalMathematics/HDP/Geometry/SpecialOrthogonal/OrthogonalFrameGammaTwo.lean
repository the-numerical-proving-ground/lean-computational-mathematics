import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameSumSquares

/-!
# Γ₂ lower bound for the actual normalized invariant frame operator

Γ is the sum of squared actual frame derivatives, and Γ₂ is defined from the
existing normalized frame sum-of-squares L by half LΓ minus the gradient-Lf
term. A differential algebra identity retains its explicit commutator
remainder; actual proved centrality removes that remainder, giving the sum of
squared iterated frame derivatives. A finite antisymmetric-square inequality,
full-basis reconstruction of the skew linear functional, Parseval, Frobenius
ad-invariance and normalized commutator energy give Γ₂ ≥ ((n : ℝ)-2)/4 Γ.
The chosen O and SO statements retain every natural dimension, including empty
basis cases, without asserting coefficient positivity in small dimensions.
These are actual frame-operator results; Laplace-Beltrami and heat
identifications remain separate mathematical obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameGammaTwo
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalFrameScalarCalculus
  OrthogonalFrameSumSquares OrthogonalCanonicalCurvatureTrace OrthogonalSmoothGroup

section SmoothEvaluation
variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype ι]

theorem smooth_sum_apply
    (f : ι → ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (A : M) :
    (∑ i, f i) A = ∑ i, f i A := by
  let ev : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞ →+ ℝ :=
    { toFun := fun g => g A
      map_zero' := rfl
      map_add' := fun g h => rfl }
  exact map_sum ev f Finset.univ
end SmoothEvaluation

section DifferentialAlgebra
variable {ι F : Type*} [Fintype ι] [CommRing F] [Module ℝ F]

/-- The real differential identity retains its commutator remainder. There
is no assumed sum-of-squares centrality or desired Γ₂ bound in this helper. -/
theorem gamma2_identity_with_remainder (D : ι → Module.End ℝ F)
    (hD : ∀ i f g, D i (f * g) = f * D i g + D i f * g) (f : F) :
    (1 / 2 : ℝ) • (∑ j, D j (D j (∑ i, D i f * D i f))) -
        (∑ i, D i f * D i (∑ j, D j (D j f))) =
      (∑ i, ∑ j, D j (D i f) * D j (D i f)) +
        (∑ i, D i f * ((∑ j, D j (D j (D i f))) - D i (∑ j, D j (D j f)))) := by
  classical
  have hsecond (i j : ι) : D j (D j (D i f * D i f)) =
      (2 : ℝ) • (D j (D i f) * D j (D i f)) +
        (2 : ℝ) • (D i f * D j (D j (D i f))) := by
    rw [hD, map_add, hD, hD]
    simp only [two_smul]
    ring
  have hexpand : (∑ j, D j (D j (∑ i, D i f * D i f))) =
      (2 : ℝ) • (∑ i, ∑ j, D j (D i f) * D j (D i f)) +
        (2 : ℝ) • (∑ i, D i f * (∑ j, D j (D j (D i f)))) := by
    simp only [map_sum]
    rw [Finset.sum_comm]
    simp only [hsecond, Finset.sum_add_distrib, Finset.smul_sum, Finset.mul_sum]
  rw [hexpand]
  calc
    (1 / 2 : ℝ) •
        ((2 : ℝ) • (∑ i, ∑ j, D j (D i f) * D j (D i f)) +
          (2 : ℝ) • (∑ i, D i f * (∑ j, D j (D j (D i f))))) -
        (∑ i, D i f * D i (∑ j, D j (D j f))) =
      (∑ i, ∑ j, D j (D i f) * D j (D i f)) +
        (∑ i, D i f * (∑ j, D j (D j (D i f)))) -
        (∑ i, D i f * D i (∑ j, D j (D j f))) := by module
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      abel
end DifferentialAlgebra

/-- Every finite real matrix controls the squared norm of its antisymmetric
part. Empty index sets are included. -/
theorem antisymmetric_square_le {ι : Type*} [Fintype ι] (a : ι → ι → ℝ) :
    (1 / 4 : ℝ) * (∑ i, ∑ j, (a i j - a j i) ^ 2) ≤ ∑ i, ∑ j, (a i j) ^ 2 := by
  classical
  have ht (i j : ι) : (a i j - a j i) ^ 2 ≤ 2 * (a i j) ^ 2 + 2 * (a j i) ^ 2 := by
    nlinarith [sq_nonneg (a i j + a j i)]
  have hh : (∑ i, ∑ j, (a i j - a j i) ^ 2) ≤
      ∑ i, ∑ j, (2 * (a i j) ^ 2 + 2 * (a j i) ^ 2) :=
    Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ht i j))
  have hs : (∑ i, ∑ j, (a j i) ^ 2) = ∑ i, ∑ j, (a i j) ^ 2 := by
    rw [Finset.sum_comm]
  have hr : (∑ i, ∑ j, (2 * (a i j) ^ 2 + 2 * (a j i) ^ 2)) =
      4 * (∑ i, ∑ j, (a i j) ^ 2) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hs]
    ring
  rw [hr] at hh
  nlinarith

/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices `Mat n`. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
/-- The Frobenius inner product on skew-symmetric matrices `Skew n`. -/
local instance skewInner (n : ℕ) : InnerProductSpace ℝ (Skew n) :=
  FrobeniusInnerProduct.skewInnerProductSpace n

/-- Contract an actual skew linear functional against all normalized basis
commutators. The proof constructs its full-basis representer explicitly. -/
theorem skew_functional_commutator_energy {n : ℕ} (l : Skew n →ₗ[ℝ] ℝ) :
    (∑ i : SkewOrthonormalBasis.UpperPair n, ∑ j : SkewOrthonormalBasis.UpperPair n,
      (l (skewCommutatorBilinear n (SkewOrthonormalBasis.basis n j)
        (SkewOrthonormalBasis.basis n i))) ^ 2) =
      ((n : ℝ) - 2) * (∑ i : SkewOrthonormalBasis.UpperPair n, (l (SkewOrthonormalBasis.basis n i)) ^ 2) := by
  classical
  let b := SkewOrthonormalBasis.basis n
  let G : Skew n := ∑ i, l (b i) • b i
  have hRep (K : Skew n) : l K = inner ℝ G K := by
    calc
      l K = l (∑ i, inner ℝ (b i) K • b i) := congrArg l (b.sum_repr' K).symm
      _ = ∑ i, inner ℝ (b i) K * l (b i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = inner ℝ G K := by
        dsimp only [G]
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro i hi
        calc
          inner ℝ (b i) K * l (b i) = l (b i) * inner ℝ (b i) K := mul_comm _ _
          _ = inner ℝ (l (b i) • b i) K := (real_inner_smul_left (b i) K (l (b i))).symm
  have hnorm : ‖G‖ ^ 2 = ∑ i, (l (b i)) ^ 2 := by
    rw [← b.sum_sq_inner_left G]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hRep (b i)]
  change (∑ i, ∑ j, (l (skewCommutatorBilinear n (b j) (b i))) ^ 2) = _
  calc
    (∑ i, ∑ j, (l (skewCommutatorBilinear n (b j) (b i))) ^ 2) =
        ∑ j, ∑ i, (inner ℝ G (skewCommutatorBilinear n (b j) (b i))) ^ 2 := by
      simp_rw [hRep]
      rw [Finset.sum_comm]
    _ = ∑ j, ‖skewCommutatorBilinear n G (b j)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      have had (i : SkewOrthonormalBasis.UpperPair n) :
          inner ℝ G (skewCommutatorBilinear n (b j) (b i)) =
            inner ℝ (skewCommutatorBilinear n G (b j)) (b i) := by
        change @inner ℝ (Mat n) _ G.val (SkewCommutatorEnergy.commutator (b j).val (b i).val) =
          @inner ℝ (Mat n) _ (SkewCommutatorEnergy.commutator G.val (b j).val) (b i).val
        exact (SkewFrobeniusConnectionAlgebra.frobenius_ad_invariant G (b j) (b i)).symm
      simp_rw [had]
      exact b.sum_sq_inner_left _
    _ = ∑ j, ‖SkewCommutatorEnergy.commutator (b j).val G.val‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      change ‖SkewCommutatorEnergy.commutator G.val (b j).val‖ ^ 2 = _
      rw [SkewFrobeniusConnectionAlgebra.commutator_swap G.val (b j).val, norm_neg]
    _ = ((n : ℝ) - 2) * ‖G‖ ^ 2 := SkewOrthonormalBasis.orthonormal_commutator_energy_sum G
    _ = ((n : ℝ) - 2) * (∑ i, (l (b i)) ^ 2) := by rw [hnorm]

/-- The smooth atlas of the orthogonal group, with charts valued in `Skew n`. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) := OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) := OrthogonalSmoothAtlas.isManifold n
/-- The smooth atlas of the special orthogonal group, with charts valued in `Skew n`. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) := SpecialOrthogonalSmoothAtlas.isManifold n

/-- Actual carré du champ of the normalized invariant frame operator. -/
def orthogonalFrameGamma {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞ :=
  ∑ i : SkewOrthonormalBasis.UpperPair n, orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (f) * orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (f)

theorem orthogonalFrameGamma_apply {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalFrameGamma f A = ∑ i : SkewOrthonormalBasis.UpperPair n, (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (f) A) ^ 2 := by
  simp only [orthogonalFrameGamma, smooth_sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply, pow_two]

/-- Actual Γ₂ for the existing normalized frame sum-of-squares L. -/
def orthogonalFrameGamma2 {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞ :=
  (1 / 2 : ℝ) • orthogonalFrameSumSquares (orthogonalFrameGamma f) -
    ∑ i : SkewOrthonormalBasis.UpperPair n, orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (f) * orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (orthogonalFrameSumSquares f)

/-- Leibniz gives an explicit derivative square identity after the actual
proved centrality cancels its computed commutator remainder. -/
theorem orthogonalFrameGamma2_eq_sum_iterated_frame_squares {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) :
    orthogonalFrameGamma2 f = ∑ i : SkewOrthonormalBasis.UpperPair n, ∑ j : SkewOrthonormalBasis.UpperPair n,
      orthogonalFrameDeriv (SkewOrthonormalBasis.basis n j) (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) * orthogonalFrameDeriv (SkewOrthonormalBasis.basis n j) (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) := by
  let D : SkewOrthonormalBasis.UpperPair n → Module.End ℝ (ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) :=
    fun i => orthogonalFrameDerivation n (SkewOrthonormalBasis.basis n i)
  have hh := gamma2_identity_with_remainder D
    (fun i g h => orthogonalFrameDeriv_mul (SkewOrthonormalBasis.basis n i) g h) f
  have hc (i : SkewOrthonormalBasis.UpperPair n) :
      (∑ j, D j (D j (D i f))) - D i (∑ j, D j (D j f)) = 0 := by
    apply sub_eq_zero.mpr
    exact orthogonalFrameSumSquares_commute (SkewOrthonormalBasis.basis n i) f
  simp only [hc, mul_zero, Finset.sum_const_zero, add_zero] at hh
  simpa only [orthogonalFrameGamma2, orthogonalFrameGamma, orthogonalFrameSumSquares,
    D, orthogonalFrameDerivation_apply] using hh

/-- The antisymmetric second derivatives are controlled by the actual Γ₂. -/
theorem orthogonalFrameGamma2_ge_antisymmetric {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (1 / 4 : ℝ) * (∑ i : SkewOrthonormalBasis.UpperPair n, ∑ j : SkewOrthonormalBasis.UpperPair n,
      (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n j) (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) A - orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n j) (f)) A) ^ 2) ≤
        orthogonalFrameGamma2 f A := by
  have hh := congrArg (fun g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞ => g A) (orthogonalFrameGamma2_eq_sum_iterated_frame_squares f)
  have hp : orthogonalFrameGamma2 f A = ∑ i : SkewOrthonormalBasis.UpperPair n, ∑ j : SkewOrthonormalBasis.UpperPair n,
      (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n j) (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) A) ^ 2 := by
    simpa only [smooth_sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply, pow_two] using hh
  rw [hp]
  exact antisymmetric_square_le (fun i j : SkewOrthonormalBasis.UpperPair n => orthogonalFrameDeriv (SkewOrthonormalBasis.basis n j) (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) A)

/-- Genuine frame Γ₂ lower bound from actual commutation and normalized
commutator energy, with real n−2 and every natural dimension retained. -/
theorem orthogonalFrameGamma2_ge {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (((n : ℝ) - 2) / 4) * orthogonalFrameGamma f A ≤ orthogonalFrameGamma2 f A := by
  let l : Skew n →ₗ[ℝ] ℝ :=
    { toFun := fun K => orthogonalFrameDeriv K f A
      map_add' := by
        intro K L
        exact congrArg (fun g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞ => g A) (orthogonalFrameDeriv_direction_add K L f)
      map_smul' := by
        intro c K
        exact congrArg (fun g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞ => g A) (orthogonalFrameDeriv_direction_smul c K f) }
  have he := skew_functional_commutator_energy l
  have hc (i j : SkewOrthonormalBasis.UpperPair n) :
      orthogonalFrameDeriv (SkewOrthonormalBasis.basis n j) (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) A - orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n j) (f)) A =
        orthogonalFrameDeriv (skewCommutatorBilinear n (SkewOrthonormalBasis.basis n j)
          (SkewOrthonormalBasis.basis n i)) f A :=
    congrArg (fun g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Matrix.orthogonalGroup (Fin n) ℝ) ℝ ∞ => g A)
      (orthogonalFrameDeriv_commutator (SkewOrthonormalBasis.basis n j) (SkewOrthonormalBasis.basis n i) f)
  have henergy : (∑ i : SkewOrthonormalBasis.UpperPair n, ∑ j : SkewOrthonormalBasis.UpperPair n,
      (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n j) (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) A - orthogonalFrameDeriv (SkewOrthonormalBasis.basis n i) (orthogonalFrameDeriv (SkewOrthonormalBasis.basis n j) (f)) A) ^ 2) =
        ((n : ℝ) - 2) * orthogonalFrameGamma f A := by
    simp_rw [hc]
    simpa only [l, orthogonalFrameGamma_apply] using! he
  have hb := orthogonalFrameGamma2_ge_antisymmetric f A
  rw [henergy] at hb
  calc
    (((n : ℝ) - 2) / 4) * orthogonalFrameGamma f A =
        (1 / 4 : ℝ) * (((n : ℝ) - 2) * orthogonalFrameGamma f A) := by ring
    _ ≤ orthogonalFrameGamma2 f A := hb

/-- Actual carré du champ of the normalized invariant frame operator. -/
def specialFrameGamma {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞ :=
  ∑ i : SkewOrthonormalBasis.UpperPair n, specialFrameDeriv (SkewOrthonormalBasis.basis n i) (f) * specialFrameDeriv (SkewOrthonormalBasis.basis n i) (f)

theorem specialFrameGamma_apply {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) (A : Frobenius.SpecialOrthogonal n) :
    specialFrameGamma f A = ∑ i : SkewOrthonormalBasis.UpperPair n, (specialFrameDeriv (SkewOrthonormalBasis.basis n i) (f) A) ^ 2 := by
  simp only [specialFrameGamma, smooth_sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply, pow_two]

/-- Actual Γ₂ for the existing normalized frame sum-of-squares L. -/
def specialFrameGamma2 {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞ :=
  (1 / 2 : ℝ) • specialFrameSumSquares (specialFrameGamma f) -
    ∑ i : SkewOrthonormalBasis.UpperPair n, specialFrameDeriv (SkewOrthonormalBasis.basis n i) (f) * specialFrameDeriv (SkewOrthonormalBasis.basis n i) (specialFrameSumSquares f)

/-- Leibniz gives an explicit derivative square identity after the actual
proved centrality cancels its computed commutator remainder. -/
theorem specialFrameGamma2_eq_sum_iterated_frame_squares {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) :
    specialFrameGamma2 f = ∑ i : SkewOrthonormalBasis.UpperPair n, ∑ j : SkewOrthonormalBasis.UpperPair n,
      specialFrameDeriv (SkewOrthonormalBasis.basis n j) (specialFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) * specialFrameDeriv (SkewOrthonormalBasis.basis n j) (specialFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) := by
  let D : SkewOrthonormalBasis.UpperPair n → Module.End ℝ (ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) :=
    fun i => specialFrameDerivation n (SkewOrthonormalBasis.basis n i)
  have hh := gamma2_identity_with_remainder D
    (fun i g h => specialFrameDeriv_mul (SkewOrthonormalBasis.basis n i) g h) f
  have hc (i : SkewOrthonormalBasis.UpperPair n) :
      (∑ j, D j (D j (D i f))) - D i (∑ j, D j (D j f)) = 0 := by
    apply sub_eq_zero.mpr
    exact specialFrameSumSquares_commute (SkewOrthonormalBasis.basis n i) f
  simp only [hc, mul_zero, Finset.sum_const_zero, add_zero] at hh
  simpa only [specialFrameGamma2, specialFrameGamma, specialFrameSumSquares,
    D, specialFrameDerivation_apply] using hh

/-- The antisymmetric second derivatives are controlled by the actual Γ₂. -/
theorem specialFrameGamma2_ge_antisymmetric {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) (A : Frobenius.SpecialOrthogonal n) :
    (1 / 4 : ℝ) * (∑ i : SkewOrthonormalBasis.UpperPair n, ∑ j : SkewOrthonormalBasis.UpperPair n,
      (specialFrameDeriv (SkewOrthonormalBasis.basis n j) (specialFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) A - specialFrameDeriv (SkewOrthonormalBasis.basis n i) (specialFrameDeriv (SkewOrthonormalBasis.basis n j) (f)) A) ^ 2) ≤
        specialFrameGamma2 f A := by
  have hh := congrArg (fun g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞ => g A) (specialFrameGamma2_eq_sum_iterated_frame_squares f)
  have hp : specialFrameGamma2 f A = ∑ i : SkewOrthonormalBasis.UpperPair n, ∑ j : SkewOrthonormalBasis.UpperPair n,
      (specialFrameDeriv (SkewOrthonormalBasis.basis n j) (specialFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) A) ^ 2 := by
    simpa only [smooth_sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply, pow_two] using hh
  rw [hp]
  exact antisymmetric_square_le (fun i j : SkewOrthonormalBasis.UpperPair n => specialFrameDeriv (SkewOrthonormalBasis.basis n j) (specialFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) A)

/-- Genuine frame Γ₂ lower bound from actual commutation and normalized
commutator energy, with real n−2 and every natural dimension retained. -/
theorem specialFrameGamma2_ge {n : ℕ} (f : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞) (A : Frobenius.SpecialOrthogonal n) :
    (((n : ℝ) - 2) / 4) * specialFrameGamma f A ≤ specialFrameGamma2 f A := by
  let l : Skew n →ₗ[ℝ] ℝ :=
    { toFun := fun K => specialFrameDeriv K f A
      map_add' := by
        intro K L
        exact congrArg (fun g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞ => g A) (specialFrameDeriv_direction_add K L f)
      map_smul' := by
        intro c K
        exact congrArg (fun g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞ => g A) (specialFrameDeriv_direction_smul c K f) }
  have he := skew_functional_commutator_energy l
  have hc (i j : SkewOrthonormalBasis.UpperPair n) :
      specialFrameDeriv (SkewOrthonormalBasis.basis n j) (specialFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) A - specialFrameDeriv (SkewOrthonormalBasis.basis n i) (specialFrameDeriv (SkewOrthonormalBasis.basis n j) (f)) A =
        specialFrameDeriv (skewCommutatorBilinear n (SkewOrthonormalBasis.basis n j)
          (SkewOrthonormalBasis.basis n i)) f A :=
    congrArg (fun g : ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (Frobenius.SpecialOrthogonal n) ℝ ∞ => g A)
      (specialFrameDeriv_commutator (SkewOrthonormalBasis.basis n j) (SkewOrthonormalBasis.basis n i) f)
  have henergy : (∑ i : SkewOrthonormalBasis.UpperPair n, ∑ j : SkewOrthonormalBasis.UpperPair n,
      (specialFrameDeriv (SkewOrthonormalBasis.basis n j) (specialFrameDeriv (SkewOrthonormalBasis.basis n i) (f)) A - specialFrameDeriv (SkewOrthonormalBasis.basis n i) (specialFrameDeriv (SkewOrthonormalBasis.basis n j) (f)) A) ^ 2) =
        ((n : ℝ) - 2) * specialFrameGamma f A := by
    simp_rw [hc]
    simpa only [l, specialFrameGamma_apply] using! he
  have hb := specialFrameGamma2_ge_antisymmetric f A
  rw [henergy] at hb
  calc
    (((n : ℝ) - 2) / 4) * specialFrameGamma f A =
        (1 / 4 : ℝ) * (((n : ℝ) - 2) * specialFrameGamma f A) := by ring
    _ ≤ specialFrameGamma2 f A := hb

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameGammaTwo
