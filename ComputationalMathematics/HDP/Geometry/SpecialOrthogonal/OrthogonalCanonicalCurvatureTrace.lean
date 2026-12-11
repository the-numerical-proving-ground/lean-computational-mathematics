import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalCurvatureContraction
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Canonical-extension pointwise curvature and its trace

The pointwise operation evaluates the actual projected curvature on canonical
builtin invariant extensions. Real trilinearity is proved through the actual
inclusion-derivative image and explicit double matrix commutator. Conjugacy
through the actual metric tangent isometry transports its endomorphism trace
to the fixed skew space, where the normalized basis energy computes it. The
result equals the actual canonical-extension contraction and uses the actual
metric tangent norm. Extension independence and standard curvature/Ricci tensor
identification remain separate obligations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology ContDiff Manifold

namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalCanonicalCurvatureTrace

open OrthogonalLinearization OrthogonalFixedSkew OrthogonalTangentKernel
  OrthogonalSmoothInclusion FrobeniusInducedMetric FrobeniusTangentIsometry
  OrthogonalTangentFrame OrthogonalInvariantCurvature OrthogonalCurvatureContraction

/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
/-- The Frobenius inner product on real skew-symmetric matrices. -/
local instance skewInner (n : ℕ) : InnerProductSpace ℝ (Skew n) :=
  FrobeniusInnerProduct.skewInnerProductSpace n

/-- Bundle the existing explicit matrix commutator on the original skew
submodule as a real bilinear map. No builtin bracket instance is replaced. -/
def skewCommutatorBilinear (n : ℕ) : Skew n →ₗ[ℝ] Skew n →ₗ[ℝ] Skew n where
  toFun K :=
    { toFun := fun L => ⟨SkewCommutatorEnergy.commutator K.val L.val,
        SkewFrobeniusConnectionAlgebra.commutator_mem_skew K L⟩
      map_add' := by
        intro L M
        apply Subtype.ext
        change SkewCommutatorEnergy.commutator K.val (L.val + M.val) =
          SkewCommutatorEnergy.commutator K.val L.val +
            SkewCommutatorEnergy.commutator K.val M.val
        simp only [SkewCommutatorEnergy.commutator, Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := by
        intro c L
        apply Subtype.ext
        change SkewCommutatorEnergy.commutator K.val (c • L.val) =
          c • SkewCommutatorEnergy.commutator K.val L.val
        simp only [SkewCommutatorEnergy.commutator, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
  map_add' := by
    intro K L
    apply LinearMap.ext
    intro M
    apply Subtype.ext
    change SkewCommutatorEnergy.commutator (K.val + L.val) M.val =
      SkewCommutatorEnergy.commutator K.val M.val +
        SkewCommutatorEnergy.commutator L.val M.val
    simp only [SkewCommutatorEnergy.commutator, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' := by
    intro c K
    apply LinearMap.ext
    intro L
    apply Subtype.ext
    change SkewCommutatorEnergy.commutator (c • K.val) L.val =
      c • SkewCommutatorEnergy.commutator K.val L.val
    simp only [SkewCommutatorEnergy.commutator, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem skewCommutatorBilinear_val {n : ℕ} (K L : Skew n) :
    (skewCommutatorBilinear n K L).val = SkewCommutatorEnergy.commutator K.val L.val := rfl

/-- Real trilinear algebra for the literal negative-quarter double
commutator; the geometric binding is proved separately below. -/
def doubleCommutatorTrilinear (n : ℕ) :
    Skew n →ₗ[ℝ] Skew n →ₗ[ℝ] Skew n →ₗ[ℝ] Skew n :=
  (-1 / 4 : ℝ) •
    (((LinearMap.llcomp ℝ (Skew n) (Skew n) (Skew n →ₗ[ℝ] Skew n))
      (skewCommutatorBilinear n)).comp (skewCommutatorBilinear n))

theorem doubleCommutatorTrilinear_val {n : ℕ} (K L M : Skew n) :
    (doubleCommutatorTrilinear n K L M).val =
      (-1 / 4 : ℝ) • SkewCommutatorEnergy.commutator
        (SkewCommutatorEnergy.commutator K.val L.val) M.val := rfl

/-- Transport all three inputs and the output of a real trilinear map
through a linear equivalence. Norms play no role in this algebraic helper. -/
def transportTrilinear {S T : Type*} [AddCommMonoid S] [AddCommMonoid T]
    [Module ℝ S] [Module ℝ T] (e : T ≃ₗ[ℝ] S)
    (t : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] S) :
    T →ₗ[ℝ] T →ₗ[ℝ] T →ₗ[ℝ] T :=
  (e.symm.arrowCongr (e.symm.arrowCongr (e.symm.arrowCongr e.symm))) t

theorem transportTrilinear_apply {S T : Type*} [AddCommMonoid S] [AddCommMonoid T]
    [Module ℝ S] [Module ℝ T] (e : T ≃ₗ[ℝ] S)
    (t : S →ₗ[ℝ] S →ₗ[ℝ] S →ₗ[ℝ] S) (u v w : T) :
    transportTrilinear e t u v w = e.symm (t (e u) (e v) (e w)) := rfl

/-- The fixed skew-space endomorphism used only after proving actual
isometry conjugacy with the canonical actual curvature endomorphism. -/
private def fixedSkewJacobi {n : ℕ} (K : Skew n) : Skew n →ₗ[ℝ] Skew n :=
  ((doubleCommutatorTrilinear n).flip K).flip K

private theorem fixedSkewJacobi_val {n : ℕ} (K X : Skew n) :
    (fixedSkewJacobi K X).val = (-1 / 4 : ℝ) •
      SkewCommutatorEnergy.commutator (SkewCommutatorEnergy.commutator X.val K.val) K.val := rfl

private theorem fixedSkewJacobi_trace {n : ℕ} (K : Skew n) :
    LinearMap.trace ℝ (Skew n) (fixedSkewJacobi K) = (((n : ℝ) - 2) / 4) * ‖K‖ ^ 2 := by
  refine (LinearMap.trace_eq_sum_inner (fixedSkewJacobi K) (SkewOrthonormalBasis.basis n)).trans ?_
  calc
    _ = ∑ p : SkewOrthonormalBasis.UpperPair n,
        (1 / 4 : ℝ) *
          ‖SkewCommutatorEnergy.commutator (SkewOrthonormalBasis.basis n p).val K.val‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro p _
      change inner ℝ (SkewOrthonormalBasis.basis n p).val
        (fixedSkewJacobi K (SkewOrthonormalBasis.basis n p)).val = _
      rw [real_inner_comm, fixedSkewJacobi_val, real_inner_smul_left]
      exact SkewFrobeniusConnectionAlgebra.quarter_commutator_energy
        (SkewOrthonormalBasis.basis n p) K
    _ = (1 / 4 : ℝ) * (∑ p : SkewOrthonormalBasis.UpperPair n,
        ‖SkewCommutatorEnergy.commutator (SkewOrthonormalBasis.basis n p).val K.val‖ ^ 2) :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [SkewOrthonormalBasis.orthonormal_commutator_energy_sum K]; ring

/-- The chosen charted-space structure on the orthogonal group, modelled on skew-symmetric
matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
/-- The chosen charted-space structure on the special orthogonal group, modelled on
skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.isManifold n
local instance specialSmooth (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
local instance orthogonalOne (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) 1 (Matrix.orthogonalGroup (Fin n) ℝ) :=
  IsManifold.of_le (n := ∞) (by simp)
local instance specialOne (n : ℕ) :
    IsManifold (𝓘(ℝ, Skew n)) 1 (Frobenius.SpecialOrthogonal n) :=
  IsManifold.of_le (n := ∞) (by simp)
/-- The topology on the tangent bundle of the orthogonal group given by its tangent bundle core. -/
local instance orthogonalTangentTopology (n : ℕ) :
    TopologicalSpace (TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) :=
  (tangentBundleCore (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)).toTopologicalSpace
/-- The topology on the tangent bundle of the special orthogonal group given by its tangent
bundle core. -/
local instance specialTangentTopology (n : ℕ) :
    TopologicalSpace (TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) :=
  (tangentBundleCore (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)).toTopologicalSpace

open scoped Bundle

/-- Evaluate the named actual projected curvature on the canonical builtin
invariant extensions of these three actual tangent vectors. Extension
independence is not asserted by this definition. -/
def orthogonalCanonicalCurvatureAt {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (u v w : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    TangentSpace (𝓘(ℝ, Skew n)) A := by
  letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  exact orthogonalCurvature (orthogonalFrame (orthogonalTangentIsometry A u)) (orthogonalFrame (orthogonalTangentIsometry A v))
    (orthogonalFrame (orthogonalTangentIsometry A w)) A

theorem orthogonalCanonicalCurvatureAt_image {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (u v w : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    orthogonalDerivative A (orthogonalCanonicalCurvatureAt A u v w) =
      (-1 / 4 : ℝ) • ((A : Mat n) * SkewCommutatorEnergy.commutator
        (SkewCommutatorEnergy.commutator (orthogonalTangentIsometry A u).val (orthogonalTangentIsometry A v).val)
        (orthogonalTangentIsometry A w).val) := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  have h := orthogonalDerivative_curvature_invariant
    ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm (orthogonalTangentIsometry A u))
    ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm (orthogonalTangentIsometry A v))
    ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm (orthogonalTangentIsometry A w)) A
  simpa only [orthogonalCanonicalCurvatureAt, orthogonalFrame, orthogonalIdentityReadout_inverse_image] using h

/-- A real trilinear map, bound below to the actual canonical-extension
operation by actual inclusion-derivative injectivity. -/
def orthogonalCanonicalCurvatureTrilinear {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    TangentSpace (𝓘(ℝ, Skew n)) A →ₗ[ℝ] TangentSpace (𝓘(ℝ, Skew n)) A →ₗ[ℝ] TangentSpace (𝓘(ℝ, Skew n)) A →ₗ[ℝ] TangentSpace (𝓘(ℝ, Skew n)) A := by
  letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  exact transportTrilinear (orthogonalTangentIsometry A).toLinearEquiv (doubleCommutatorTrilinear n)

theorem orthogonalCanonicalCurvatureTrilinear_apply {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (u v w : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    orthogonalCanonicalCurvatureTrilinear A u v w = orthogonalCanonicalCurvatureAt A u v w := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  let K := doubleCommutatorTrilinear n (orthogonalTangentIsometry A u) (orthogonalTangentIsometry A v) (orthogonalTangentIsometry A w)
  have hf : orthogonalCanonicalCurvatureTrilinear A u v w = (orthogonalFrame K A : TangentSpace (𝓘(ℝ, Skew n)) A) := by
    change (orthogonalTangentIsometry A).symm K = _
    exact (orthogonalFrame_eq_tangentIsometry_symm K A).symm
  apply orthogonal_mfderiv_val_injective A
  change orthogonalDerivative A (orthogonalCanonicalCurvatureTrilinear A u v w) = orthogonalDerivative A (orthogonalCanonicalCurvatureAt A u v w)
  calc
    _ = (A : Mat n) * K.val :=
      (congrArg (fun z : TangentSpace (𝓘(ℝ, Skew n)) A => orthogonalDerivative A z) hf).trans (orthogonalFrame_image K A)
    _ = (-1 / 4 : ℝ) • ((A : Mat n) * SkewCommutatorEnergy.commutator
        (SkewCommutatorEnergy.commutator (orthogonalTangentIsometry A u).val (orthogonalTangentIsometry A v).val)
        (orthogonalTangentIsometry A w).val) := by
      dsimp only [K]
      rw [doubleCommutatorTrilinear_val, Matrix.mul_smul]
    _ = _ := (orthogonalCanonicalCurvatureAt_image A u v w).symm

/-- The canonical endomorphism has the literal actual curvature operation
as its function. Its first-slot linearity follows from the proved real
trilinearity, with both other arguments fixed to the actual vector v. -/
def orthogonalCanonicalJacobiAt {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    TangentSpace (𝓘(ℝ, Skew n)) A →ₗ[ℝ] TangentSpace (𝓘(ℝ, Skew n)) A := by
  letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  exact
    { toFun := fun u => orthogonalCanonicalCurvatureAt A u v v
      map_add' := by
        intro u₁ u₂
        simp only [← orthogonalCanonicalCurvatureTrilinear_apply, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c u
        simp only [← orthogonalCanonicalCurvatureTrilinear_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }

theorem orthogonalCanonicalJacobiAt_apply {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (u v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    orthogonalCanonicalJacobiAt A v u = orthogonalCanonicalCurvatureAt A u v v := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  rfl

-- The trace proofs need only the endomorphism interface. Avoid reducing
-- the actual nested manifold-curvature definition during elaboration.
attribute [local irreducible] orthogonalCanonicalJacobiAt

private theorem orthogonalCanonicalJacobiAt_conj {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    (orthogonalTangentIsometry A).toLinearEquiv.conj (orthogonalCanonicalJacobiAt A v) = fixedSkewJacobi (orthogonalTangentIsometry A v) := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  apply LinearMap.ext
  intro X
  change orthogonalTangentIsometry A (orthogonalCanonicalJacobiAt A v ((orthogonalTangentIsometry A).symm X)) = _
  rw [orthogonalCanonicalJacobiAt_apply, ← orthogonalCanonicalCurvatureTrilinear_apply]
  change orthogonalTangentIsometry A ((orthogonalTangentIsometry A).symm
    (doubleCommutatorTrilinear n (orthogonalTangentIsometry A ((orthogonalTangentIsometry A).symm X))
      (orthogonalTangentIsometry A v) (orthogonalTangentIsometry A v))) = _
  rw [(orthogonalTangentIsometry A).apply_symm_apply, (orthogonalTangentIsometry A).apply_symm_apply]
  rfl

private theorem orthogonalCanonicalJacobiAt_trace_model {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    LinearMap.trace ℝ (TangentSpace (𝓘(ℝ, Skew n)) A) (orthogonalCanonicalJacobiAt A v) =
      (((n : ℝ) - 2) / 4) * ‖orthogonalTangentIsometry A v‖ ^ 2 := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  calc
    _ = LinearMap.trace ℝ (Skew n)
        ((orthogonalTangentIsometry A).toLinearEquiv.conj (orthogonalCanonicalJacobiAt A v)) :=
      (LinearMap.trace_conj' (orthogonalCanonicalJacobiAt A v) (orthogonalTangentIsometry A).toLinearEquiv).symm
    _ = LinearMap.trace ℝ (Skew n) (fixedSkewJacobi (orthogonalTangentIsometry A v)) :=
      congrArg (LinearMap.trace ℝ (Skew n)) (orthogonalCanonicalJacobiAt_conj A v)
    _ = _ := fixedSkewJacobi_trace (orthogonalTangentIsometry A v)

/-- Identify the basis-independent trace of this canonical endomorphism
with the already computed explicit canonical-extension contraction. This
alone does not identify arbitrary-field curvature with the canonical one. -/
theorem orthogonalCanonicalJacobiAt_trace_eq_contraction {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    LinearMap.trace ℝ (TangentSpace (𝓘(ℝ, Skew n)) A) (orthogonalCanonicalJacobiAt A v) = orthogonalCurvatureContraction A v := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  have h := orthogonalCanonicalJacobiAt_trace_model A v
  rw [(orthogonalTangentIsometry A).norm_map] at h
  exact h.trans (orthogonalCurvatureContraction_eq A v).symm

theorem orthogonalCanonicalJacobiAt_trace_eq {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
    LinearMap.trace ℝ (TangentSpace (𝓘(ℝ, Skew n)) A) (orthogonalCanonicalJacobiAt A v) =
      (((n : ℝ) - 2) / 4) * (@norm (TangentSpace (𝓘(ℝ, Skew n)) A) _ v) ^ 2 := by
  let : Bundle.RiemannianBundle
      (fun B : Matrix.orthogonalGroup (Fin n) ℝ => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(orthogonalMetric n).toRiemannianMetric⟩
  exact (orthogonalCanonicalJacobiAt_trace_eq_contraction A v).trans (orthogonalCurvatureContraction_eq A v)

/-- Evaluate the named actual projected curvature on the canonical builtin
invariant extensions of these three actual tangent vectors. Extension
independence is not asserted by this definition. -/
def specialCanonicalCurvatureAt {n : ℕ} (A : Frobenius.SpecialOrthogonal n) (u v w : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    TangentSpace (𝓘(ℝ, Skew n)) A := by
  letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  exact specialCurvature (specialFrame (specialTangentIsometry A u)) (specialFrame (specialTangentIsometry A v))
    (specialFrame (specialTangentIsometry A w)) A

theorem specialCanonicalCurvatureAt_image {n : ℕ} (A : Frobenius.SpecialOrthogonal n) (u v w : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    specialDerivative A (specialCanonicalCurvatureAt A u v w) =
      (-1 / 4 : ℝ) • ((A : Mat n) * SkewCommutatorEnergy.commutator
        (SkewCommutatorEnergy.commutator (specialTangentIsometry A u).val (specialTangentIsometry A v).val)
        (specialTangentIsometry A w).val) := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  have h := specialDerivative_curvature_invariant
    ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm (specialTangentIsometry A u))
    ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm (specialTangentIsometry A v))
    ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm (specialTangentIsometry A w)) A
  simpa only [specialCanonicalCurvatureAt, specialFrame, specialIdentityReadout_inverse_image] using h

/-- A real trilinear map, bound below to the actual canonical-extension
operation by actual inclusion-derivative injectivity. -/
def specialCanonicalCurvatureTrilinear {n : ℕ} (A : Frobenius.SpecialOrthogonal n) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    TangentSpace (𝓘(ℝ, Skew n)) A →ₗ[ℝ] TangentSpace (𝓘(ℝ, Skew n)) A →ₗ[ℝ] TangentSpace (𝓘(ℝ, Skew n)) A →ₗ[ℝ] TangentSpace (𝓘(ℝ, Skew n)) A := by
  letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  exact transportTrilinear (specialTangentIsometry A).toLinearEquiv (doubleCommutatorTrilinear n)

theorem specialCanonicalCurvatureTrilinear_apply {n : ℕ} (A : Frobenius.SpecialOrthogonal n) (u v w : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    specialCanonicalCurvatureTrilinear A u v w = specialCanonicalCurvatureAt A u v w := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  let K := doubleCommutatorTrilinear n (specialTangentIsometry A u) (specialTangentIsometry A v) (specialTangentIsometry A w)
  have hf : specialCanonicalCurvatureTrilinear A u v w = (specialFrame K A : TangentSpace (𝓘(ℝ, Skew n)) A) := by
    change (specialTangentIsometry A).symm K = _
    exact (specialFrame_eq_tangentIsometry_symm K A).symm
  apply special_mfderiv_val_injective A
  change specialDerivative A (specialCanonicalCurvatureTrilinear A u v w) = specialDerivative A (specialCanonicalCurvatureAt A u v w)
  calc
    _ = (A : Mat n) * K.val :=
      (congrArg (fun z : TangentSpace (𝓘(ℝ, Skew n)) A => specialDerivative A z) hf).trans (specialFrame_image K A)
    _ = (-1 / 4 : ℝ) • ((A : Mat n) * SkewCommutatorEnergy.commutator
        (SkewCommutatorEnergy.commutator (specialTangentIsometry A u).val (specialTangentIsometry A v).val)
        (specialTangentIsometry A w).val) := by
      dsimp only [K]
      rw [doubleCommutatorTrilinear_val, Matrix.mul_smul]
    _ = _ := (specialCanonicalCurvatureAt_image A u v w).symm

/-- The canonical endomorphism has the literal actual curvature operation
as its function. Its first-slot linearity follows from the proved real
trilinearity, with both other arguments fixed to the actual vector v. -/
def specialCanonicalJacobiAt {n : ℕ} (A : Frobenius.SpecialOrthogonal n) (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    TangentSpace (𝓘(ℝ, Skew n)) A →ₗ[ℝ] TangentSpace (𝓘(ℝ, Skew n)) A := by
  letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  exact
    { toFun := fun u => specialCanonicalCurvatureAt A u v v
      map_add' := by
        intro u₁ u₂
        simp only [← specialCanonicalCurvatureTrilinear_apply, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c u
        simp only [← specialCanonicalCurvatureTrilinear_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }

theorem specialCanonicalJacobiAt_apply {n : ℕ} (A : Frobenius.SpecialOrthogonal n) (u v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    specialCanonicalJacobiAt A v u = specialCanonicalCurvatureAt A u v v := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  rfl

-- The trace proofs need only the endomorphism interface. Avoid reducing
-- the actual nested manifold-curvature definition during elaboration.
attribute [local irreducible] specialCanonicalJacobiAt

private theorem specialCanonicalJacobiAt_conj {n : ℕ} (A : Frobenius.SpecialOrthogonal n)
    (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    (specialTangentIsometry A).toLinearEquiv.conj (specialCanonicalJacobiAt A v) = fixedSkewJacobi (specialTangentIsometry A v) := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  apply LinearMap.ext
  intro X
  change specialTangentIsometry A (specialCanonicalJacobiAt A v ((specialTangentIsometry A).symm X)) = _
  rw [specialCanonicalJacobiAt_apply, ← specialCanonicalCurvatureTrilinear_apply]
  change specialTangentIsometry A ((specialTangentIsometry A).symm
    (doubleCommutatorTrilinear n (specialTangentIsometry A ((specialTangentIsometry A).symm X))
      (specialTangentIsometry A v) (specialTangentIsometry A v))) = _
  rw [(specialTangentIsometry A).apply_symm_apply, (specialTangentIsometry A).apply_symm_apply]
  rfl

private theorem specialCanonicalJacobiAt_trace_model {n : ℕ} (A : Frobenius.SpecialOrthogonal n)
    (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    LinearMap.trace ℝ (TangentSpace (𝓘(ℝ, Skew n)) A) (specialCanonicalJacobiAt A v) =
      (((n : ℝ) - 2) / 4) * ‖specialTangentIsometry A v‖ ^ 2 := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  calc
    _ = LinearMap.trace ℝ (Skew n)
        ((specialTangentIsometry A).toLinearEquiv.conj (specialCanonicalJacobiAt A v)) :=
      (LinearMap.trace_conj' (specialCanonicalJacobiAt A v) (specialTangentIsometry A).toLinearEquiv).symm
    _ = LinearMap.trace ℝ (Skew n) (fixedSkewJacobi (specialTangentIsometry A v)) :=
      congrArg (LinearMap.trace ℝ (Skew n)) (specialCanonicalJacobiAt_conj A v)
    _ = _ := fixedSkewJacobi_trace (specialTangentIsometry A v)

/-- Identify the basis-independent trace of this canonical endomorphism
with the already computed explicit canonical-extension contraction. This
alone does not identify arbitrary-field curvature with the canonical one. -/
theorem specialCanonicalJacobiAt_trace_eq_contraction {n : ℕ} (A : Frobenius.SpecialOrthogonal n) (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    LinearMap.trace ℝ (TangentSpace (𝓘(ℝ, Skew n)) A) (specialCanonicalJacobiAt A v) = specialCurvatureContraction A v := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  have h := specialCanonicalJacobiAt_trace_model A v
  rw [(specialTangentIsometry A).norm_map] at h
  exact h.trans (specialCurvatureContraction_eq A v).symm

theorem specialCanonicalJacobiAt_trace_eq {n : ℕ} (A : Frobenius.SpecialOrthogonal n) (v : TangentSpace (𝓘(ℝ, Skew n)) A) :
    letI : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
    LinearMap.trace ℝ (TangentSpace (𝓘(ℝ, Skew n)) A) (specialCanonicalJacobiAt A v) =
      (((n : ℝ) - 2) / 4) * (@norm (TangentSpace (𝓘(ℝ, Skew n)) A) _ v) ^ 2 := by
  let : Bundle.RiemannianBundle
      (fun B : Frobenius.SpecialOrthogonal n => TangentSpace (𝓘(ℝ, Skew n)) B) :=
        ⟨(specialMetric n).toRiemannianMetric⟩
  exact (specialCanonicalJacobiAt_trace_eq_contraction A v).trans (specialCurvatureContraction_eq A v)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalCanonicalCurvatureTrace
