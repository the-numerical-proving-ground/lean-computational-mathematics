import ComputationalMathematics.Analysis.Geometry.ConnectionUniqueness
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothConnection
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalTangentFrame
import Mathlib.Tactic.Abel

/-!
# Uniqueness of the actual orthogonal metric connections

The actual invariant frames give smooth global tangent sections with every
prescribed value at a point. Compare any smooth connection with the actual
projected connection: zero torsion makes their difference symmetric, while
compatibility with the same actual induced Frobenius metric makes its inner
pairings skew. Actual matrix inclusion images and actual smooth frame probes
then prove that difference vanishes. Both existing O and SO carriers have a
unique smooth torsion-free metric-compatible connection in the chosen atlases,
for every natural matrix dimension. No tangent norm is replaced and no
curvature or Ricci formula is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalConnectionUniqueness
open NumStability.Analysis.Geometry NumStability.Analysis.Geometry.ConnectionUniqueness
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalTangentKernel
  OrthogonalSmoothConnection OrthogonalTangentFrame OrthogonalInvariantFrameRegularity
  OrthogonalSmoothGroup OrthogonalSmoothInclusion FrobeniusInducedMetric
/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n

/-- The chosen charts of the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) : ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.isManifold n
local instance orthogonalOne (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) 1 (Matrix.orthogonalGroup (Fin n) ℝ) :=
  IsManifold.of_le (n := ∞) (by simp)
/-- The topology on the tangent bundle of the orthogonal group given by its tangent bundle
core. -/
local instance orthogonalTangentTopology (n : ℕ) :
    TopologicalSpace (TangentBundle (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) :=
  (tangentBundleCore (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)).toTopologicalSpace
local instance orthogonalGroup (n : ℕ) : LieGroup (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  orthogonalLieGroup n

/-- A genuine smooth section, built from the actual invariant frame. -/
def orthogonalSmoothFrame {n : ℕ} (K : Skew n) :
    SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ) where
  toFun := orthogonalFrame K
  contMDiff_toFun := contMDiff_mulInvariantVectorField_infty
    ((orthogonalLeftReadout (1 : Matrix.orthogonalGroup (Fin n) ℝ)).symm K)

theorem orthogonal_smoothField_eval_surjective {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Function.Surjective
      (fun V : SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ) => V A) := by
  intro v
  refine ⟨orthogonalSmoothFrame (orthogonalLeftReadout A v), ?_⟩
  change orthogonalFrame (orthogonalLeftReadout A v) A = v
  rw [orthogonalFrame_eq_readout_symm, ContinuousLinearEquiv.symm_apply_apply]

/-- Zero torsion relative to the actual builtin manifold bracket. -/
def orthogonalTorsionFree {n : ℕ}
    (C : SmoothConnection (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) : Prop :=
  ∀ (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) (A : Matrix.orthogonalGroup (Fin n) ℝ),
    C.covDeriv V W A - C.covDeriv W V A =
      VectorField.mlieBracket (𝓘(ℝ, Skew n)) V W A

/-- Compatibility with the actual induced Frobenius metric. -/
def orthogonalMetricCompatible {n : ℕ}
    (C : SmoothConnection (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) : Prop :=
  ∀ (V W Z : SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) (A : Matrix.orthogonalGroup (Fin n) ℝ),
    OrthogonalLieBracket.modelDerivative (E := Skew n) (F := ℝ)
      (fun B => (orthogonalMetric n).inner B (W B) (Z B)) A (V A) =
      (orthogonalMetric n).inner A (C.covDeriv V W A) (Z A) +
        (orthogonalMetric n).inner A (W A) (C.covDeriv V Z A)

/-- Uniqueness is proved through actual inclusion images and actual smooth
frame probes, without installing a norm on raw tangent coordinates. -/
theorem orthogonalConnection_unique {n : ℕ}
    (C : SmoothConnection (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))
    (hT : orthogonalTorsionFree C) (hM : orthogonalMetricCompatible C) :
    C = orthogonalConnection n := by
  have pointwise
      (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
      (orthogonalConnection n).covDeriv V W A = C.covDeriv V W A := by
    let q := fun (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) =>
      orthogonalDerivative A ((orthogonalConnection n).covDeriv V W A - C.covDeriv V W A)
    let e := fun (Z : SmoothTangentField (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) =>
      orthogonalDerivative A (Z A)
    have hs : ∀ V W, q V W = q W V := by
      intro V W
      have ht : (orthogonalConnection n).covDeriv V W A -
          (orthogonalConnection n).covDeriv W V A =
          C.covDeriv V W A - C.covDeriv W V A :=
        (orthogonalConnection_torsion V W A).trans (hT V W A).symm
      have hd : (orthogonalConnection n).covDeriv V W A - C.covDeriv V W A =
          (orthogonalConnection n).covDeriv W V A - C.covDeriv W V A := by
        apply sub_eq_zero.mp
        calc
          _ = ((orthogonalConnection n).covDeriv V W A -
              (orthogonalConnection n).covDeriv W V A) -
              (C.covDeriv V W A - C.covDeriv W V A) := by abel
          _ = 0 := sub_eq_zero.mpr ht
      exact congrArg (orthogonalDerivative A) hd
    have hm : ∀ V W Z, inner ℝ (q V W) (e Z) + inner ℝ (e W) (q V Z) = 0 := by
      intro V W Z
      have hd := (orthogonalConnection_metric_compatible V W Z A).symm.trans (hM V W Z A)
      change inner ℝ (orthogonalDerivative A ((orthogonalConnection n).covDeriv V W A))
          (orthogonalDerivative A (Z A)) +
        inner ℝ (orthogonalDerivative A (W A))
          (orthogonalDerivative A ((orthogonalConnection n).covDeriv V Z A)) =
        inner ℝ (orthogonalDerivative A (C.covDeriv V W A)) (orthogonalDerivative A (Z A)) +
        inner ℝ (orthogonalDerivative A (W A)) (orthogonalDerivative A (C.covDeriv V Z A)) at hd
      dsimp [q, e]
      simp only [map_sub, inner_sub_left, inner_sub_right]
      linarith
    have hp : ∀ V W, ∃ Z, e Z = q V W := by
      intro V W
      obtain ⟨Z, hZ⟩ := orthogonal_smoothField_eval_surjective A
        ((orthogonalConnection n).covDeriv V W A - C.covDeriv V W A)
      refine ⟨Z, ?_⟩
      change Z A = (orthogonalConnection n).covDeriv V W A - C.covDeriv V W A at hZ
      change orthogonalDerivative A (Z A) = _
      rw [hZ]
    have hz := eq_zero_of_symmetric_of_inner_skew q e hs hm hp V W
    have hv : (orthogonalConnection n).covDeriv V W A - C.covDeriv V W A = 0 :=
      orthogonal_mfderiv_val_injective A (by simpa only [map_zero] using! hz)
    exact sub_eq_zero.mp hv
  apply smoothConnection_ext C (orthogonalConnection n)
  funext V W
  apply ContMDiffSection.ext
  intro A
  exact (pointwise V W A).symm

/-- The actual torsion-free metric connection exists and is unique. -/
theorem orthogonalConnection_existsUnique (n : ℕ) :
    ∃! C : SmoothConnection (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ),
      orthogonalTorsionFree C ∧ orthogonalMetricCompatible C := by
  refine ⟨orthogonalConnection n, ⟨?_, ?_⟩, ?_⟩
  · exact orthogonalConnection_torsion
  · exact orthogonalConnection_metric_compatible
  · intro C hC
    exact orthogonalConnection_unique C hC.1 hC.2

/-- The chosen charts of the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
local instance specialOne (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) 1 (Frobenius.SpecialOrthogonal n) :=
  IsManifold.of_le (n := ∞) (by simp)
/-- The topology on the tangent bundle of the special orthogonal group given by its tangent
bundle core. -/
local instance specialTangentTopology (n : ℕ) :
    TopologicalSpace (TangentBundle (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) :=
  (tangentBundleCore (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)).toTopologicalSpace
local instance specialGroup (n : ℕ) : LieGroup (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  specialLieGroup n

/-- A genuine smooth section, built from the actual invariant frame. -/
def specialSmoothFrame {n : ℕ} (K : Skew n) :
    SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n) where
  toFun := specialFrame K
  contMDiff_toFun := contMDiff_mulInvariantVectorField_infty
    ((specialLeftReadout (1 : Frobenius.SpecialOrthogonal n)).symm K)

theorem special_smoothField_eval_surjective {n : ℕ} (A : Frobenius.SpecialOrthogonal n) :
    Function.Surjective
      (fun V : SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n) => V A) := by
  intro v
  refine ⟨specialSmoothFrame (specialLeftReadout A v), ?_⟩
  change specialFrame (specialLeftReadout A v) A = v
  rw [specialFrame_eq_readout_symm, ContinuousLinearEquiv.symm_apply_apply]

/-- Zero torsion relative to the actual builtin manifold bracket. -/
def specialTorsionFree {n : ℕ}
    (C : SmoothConnection (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) : Prop :=
  ∀ (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) (A : Frobenius.SpecialOrthogonal n),
    C.covDeriv V W A - C.covDeriv W V A =
      VectorField.mlieBracket (𝓘(ℝ, Skew n)) V W A

/-- Compatibility with the actual induced Frobenius metric. -/
def specialMetricCompatible {n : ℕ}
    (C : SmoothConnection (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) : Prop :=
  ∀ (V W Z : SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) (A : Frobenius.SpecialOrthogonal n),
    OrthogonalLieBracket.modelDerivative (E := Skew n) (F := ℝ)
      (fun B => (specialMetric n).inner B (W B) (Z B)) A (V A) =
      (specialMetric n).inner A (C.covDeriv V W A) (Z A) +
        (specialMetric n).inner A (W A) (C.covDeriv V Z A)

/-- Uniqueness is proved through actual inclusion images and actual smooth
frame probes, without installing a norm on raw tangent coordinates. -/
theorem specialConnection_unique {n : ℕ}
    (C : SmoothConnection (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))
    (hT : specialTorsionFree C) (hM : specialMetricCompatible C) :
    C = specialConnection n := by
  have pointwise
      (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) (A : Frobenius.SpecialOrthogonal n) :
      (specialConnection n).covDeriv V W A = C.covDeriv V W A := by
    let q := fun (V W : SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) =>
      specialDerivative A ((specialConnection n).covDeriv V W A - C.covDeriv V W A)
    let e := fun (Z : SmoothTangentField (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) =>
      specialDerivative A (Z A)
    have hs : ∀ V W, q V W = q W V := by
      intro V W
      have ht : (specialConnection n).covDeriv V W A -
          (specialConnection n).covDeriv W V A =
          C.covDeriv V W A - C.covDeriv W V A :=
        (specialConnection_torsion V W A).trans (hT V W A).symm
      have hd : (specialConnection n).covDeriv V W A - C.covDeriv V W A =
          (specialConnection n).covDeriv W V A - C.covDeriv W V A := by
        apply sub_eq_zero.mp
        calc
          _ = ((specialConnection n).covDeriv V W A -
              (specialConnection n).covDeriv W V A) -
              (C.covDeriv V W A - C.covDeriv W V A) := by abel
          _ = 0 := sub_eq_zero.mpr ht
      exact congrArg (specialDerivative A) hd
    have hm : ∀ V W Z, inner ℝ (q V W) (e Z) + inner ℝ (e W) (q V Z) = 0 := by
      intro V W Z
      have hd := (specialConnection_metric_compatible V W Z A).symm.trans (hM V W Z A)
      change inner ℝ (specialDerivative A ((specialConnection n).covDeriv V W A))
          (specialDerivative A (Z A)) +
        inner ℝ (specialDerivative A (W A))
          (specialDerivative A ((specialConnection n).covDeriv V Z A)) =
        inner ℝ (specialDerivative A (C.covDeriv V W A)) (specialDerivative A (Z A)) +
        inner ℝ (specialDerivative A (W A)) (specialDerivative A (C.covDeriv V Z A)) at hd
      dsimp [q, e]
      simp only [map_sub, inner_sub_left, inner_sub_right]
      linarith
    have hp : ∀ V W, ∃ Z, e Z = q V W := by
      intro V W
      obtain ⟨Z, hZ⟩ := special_smoothField_eval_surjective A
        ((specialConnection n).covDeriv V W A - C.covDeriv V W A)
      refine ⟨Z, ?_⟩
      change Z A = (specialConnection n).covDeriv V W A - C.covDeriv V W A at hZ
      change specialDerivative A (Z A) = _
      rw [hZ]
    have hz := eq_zero_of_symmetric_of_inner_skew q e hs hm hp V W
    have hv : (specialConnection n).covDeriv V W A - C.covDeriv V W A = 0 :=
      special_mfderiv_val_injective A (by simpa only [map_zero] using! hz)
    exact sub_eq_zero.mp hv
  apply smoothConnection_ext C (specialConnection n)
  funext V W
  apply ContMDiffSection.ext
  intro A
  exact (pointwise V W A).symm

/-- The actual torsion-free metric connection exists and is unique. -/
theorem specialConnection_existsUnique (n : ℕ) :
    ∃! C : SmoothConnection (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n),
      specialTorsionFree C ∧ specialMetricCompatible C := by
  refine ⟨specialConnection n, ⟨?_, ?_⟩, ?_⟩
  · exact specialConnection_torsion
  · exact specialConnection_metric_compatible
  · intro C hC
    exact specialConnection_unique C hC.1 hC.2

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalConnectionUniqueness
