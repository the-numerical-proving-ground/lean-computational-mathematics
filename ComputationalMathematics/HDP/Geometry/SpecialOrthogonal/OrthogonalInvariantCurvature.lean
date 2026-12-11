import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalInvariantConnection

/-!
# Curvature commutator of the actual projected orthogonal derivative

The curvature operator is the literal iterated projected derivative minus its
swapped term and its actual manifold-bracket term. On Mathlib's builtin
invariant fields, the previously proved half-bracket formula and Jacobi identity
give minus one quarter of the double bracket. The O and SO specializations and
their actual ambient inclusion images are proved for their chosen atlases.
This module does not assert tensoriality, Levi-Civita uniqueness, a Ricci
tensor identity or concentration.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalInvariantCurvature
open OrthogonalLinearization OrthogonalFixedSkew OrthogonalSmoothGroup
  OrthogonalProjectedDerivative OrthogonalInvariantConnection OrthogonalTangentKernel
  OrthogonalTranslationDerivative OrthogonalLieBracket

section Generic
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The literal curvature commutator of an operation on actual tangent fields,
using the actual builtin manifold bracket. No curvature identity is stipulated. -/
def curvatureOperator (D : (M → E) → (M → E) → M → E) (U V W : M → E) (x : M) : E :=
  D U (D V W) x - D V (D U W) x -
    D (VectorField.mlieBracket (𝓘(ℝ, E)) U V) W x
end Generic

section LieGroup
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup (𝓘(ℝ, E)) (minSmoothness ℝ 3) G]

/-- Compute the actual curvature commutator on builtin invariant fields from
an actual half-bracket formula for the given operation. -/
theorem curvatureOperator_invariant_half_bracket
    (D : (G → E) → (G → E) → G → E)
    (hD : ∀ v w : GroupLieAlgebra (𝓘(ℝ, E)) G,
      D (mulInvariantVectorField v) (mulInvariantVectorField w) =
        mulInvariantVectorField ((1 / 2 : ℝ) • ⁅v, w⁆))
    (u v w : GroupLieAlgebra (𝓘(ℝ, E)) G) (A : G) :
    curvatureOperator D (mulInvariantVectorField u) (mulInvariantVectorField v)
      (mulInvariantVectorField w) A =
      (-1 / 4 : ℝ) • mulInvariantVectorField ⁅⁅u, v⁆, w⁆ A := by
  have hb : VectorField.mlieBracket (𝓘(ℝ, E))
      (mulInvariantVectorField u) (mulInvariantVectorField v) =
      mulInvariantVectorField (⁅u, v⁆ : GroupLieAlgebra (𝓘(ℝ, E)) G) :=
    (mulInvariantVector_mlieBracket u v).symm
  unfold curvatureOperator
  rw [hb, hD v w, hD u w, hD u ((1 / 2 : ℝ) • ⁅v, w⁆),
    hD v ((1 / 2 : ℝ) • ⁅u, w⁆), hD ⁅u, v⁆ w]
  have halg :
      (1 / 2 : ℝ) • ⁅u, (1 / 2 : ℝ) • ⁅v, w⁆⁆ -
          (1 / 2 : ℝ) • ⁅v, (1 / 2 : ℝ) • ⁅u, w⁆⁆ -
        (1 / 2 : ℝ) • ⁅⁅u, v⁆, w⁆ = (-1 / 4 : ℝ) • ⁅⁅u, v⁆, w⁆ := by
    rw [lie_smul, lie_smul, lie_lie]
    module
  let T : E →L[ℝ] E := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (A * ·) (1 : G)
  change T ((1 / 2 : ℝ) • ⁅u, (1 / 2 : ℝ) • ⁅v, w⁆⁆) -
      T ((1 / 2 : ℝ) • ⁅v, (1 / 2 : ℝ) • ⁅u, w⁆⁆) -
      T ((1 / 2 : ℝ) • ⁅⁅u, v⁆, w⁆) = (-1 / 4 : ℝ) • T (⁅⁅u, v⁆, w⁆ : GroupLieAlgebra (𝓘(ℝ, E)) G)
  simpa only [map_sub, map_smul] using congrArg T halg
end LieGroup

/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra

/-- The smooth atlas of the orthogonal group, with charts valued in `Skew n`. -/
local instance orthogonalCharts (n : ℕ) : ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalGroup (n : ℕ) : LieGroup (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  orthogonalLieGroup n
local instance orthogonalMinGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) (minSmoothness ℝ 3) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  LieGroup.of_le (n := ∞)
    (by simp)

/-- The literal curvature commutator of the actual projected derivative. -/
def orthogonalCurvature {n : ℕ} (U V W : (Matrix.orthogonalGroup (Fin n) ℝ) → Skew n)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) : TangentSpace (𝓘(ℝ, Skew n)) A :=
  curvatureOperator (E := Skew n) (M := Matrix.orthogonalGroup (Fin n) ℝ) orthogonalProjectedDerivative U V W A

/-- Actual curvature commutator on the builtin invariant fields. -/
theorem orthogonalCurvature_invariant {n : ℕ}
    (u v w : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalCurvature (mulInvariantVectorField u) (mulInvariantVectorField v)
      (mulInvariantVectorField w) A =
      (-1 / 4 : ℝ) • mulInvariantVectorField (⁅⁅u, v⁆, w⁆ :
        GroupLieAlgebra (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) A := by
  refine curvatureOperator_invariant_half_bracket (E := Skew n) (G := Matrix.orthogonalGroup (Fin n) ℝ)
    orthogonalProjectedDerivative ?_ u v w A
  intro a b
  funext B
  simpa only [mulInvariantVectorField_smul, Pi.smul_apply] using
    orthogonalProjectedDerivative_invariant a b B

/-- Read this actual curvature computation through the actual inclusion
at A, retaining its genuine differential at the identity. -/
theorem orthogonalDerivative_curvature_invariant {n : ℕ}
    (u v w : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalDerivative A (orthogonalCurvature (mulInvariantVectorField u)
      (mulInvariantVectorField v) (mulInvariantVectorField w) A) =
      (-1 / 4 : ℝ) • ((A : Mat n) * SkewCommutatorEnergy.commutator
        (SkewCommutatorEnergy.commutator
          (orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) u)
          (orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) v))
        (orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) w)) := by
  rw [orthogonalCurvature_invariant, map_smul]
  rw [orthogonalDerivative_mulInvariantVectorField, orthogonalDerivative_bracket,
    orthogonalDerivative_bracket]
  rfl

/-- The smooth atlas of the special orthogonal group, with charts valued in `Skew n`. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialGroup (n : ℕ) : LieGroup (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  specialLieGroup n
local instance specialMinGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) (minSmoothness ℝ 3) (Frobenius.SpecialOrthogonal n) :=
  LieGroup.of_le (n := ∞)
    (by simp)

/-- The literal curvature commutator of the actual projected derivative. -/
def specialCurvature {n : ℕ} (U V W : (Frobenius.SpecialOrthogonal n) → Skew n)
    (A : Frobenius.SpecialOrthogonal n) : TangentSpace (𝓘(ℝ, Skew n)) A :=
  curvatureOperator (E := Skew n) (M := Frobenius.SpecialOrthogonal n) specialProjectedDerivative U V W A

/-- Actual curvature commutator on the builtin invariant fields. -/
theorem specialCurvature_invariant {n : ℕ}
    (u v w : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))
    (A : Frobenius.SpecialOrthogonal n) :
    specialCurvature (mulInvariantVectorField u) (mulInvariantVectorField v)
      (mulInvariantVectorField w) A =
      (-1 / 4 : ℝ) • mulInvariantVectorField (⁅⁅u, v⁆, w⁆ :
        GroupLieAlgebra (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) A := by
  refine curvatureOperator_invariant_half_bracket (E := Skew n) (G := Frobenius.SpecialOrthogonal n)
    specialProjectedDerivative ?_ u v w A
  intro a b
  funext B
  simpa only [mulInvariantVectorField_smul, Pi.smul_apply] using
    specialProjectedDerivative_invariant a b B

/-- Read this actual curvature computation through the actual inclusion
at A, retaining its genuine differential at the identity. -/
theorem specialDerivative_curvature_invariant {n : ℕ}
    (u v w : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n))
    (A : Frobenius.SpecialOrthogonal n) :
    specialDerivative A (specialCurvature (mulInvariantVectorField u)
      (mulInvariantVectorField v) (mulInvariantVectorField w) A) =
      (-1 / 4 : ℝ) • ((A : Mat n) * SkewCommutatorEnergy.commutator
        (SkewCommutatorEnergy.commutator
          (specialDerivative (1 : Frobenius.SpecialOrthogonal n) u)
          (specialDerivative (1 : Frobenius.SpecialOrthogonal n) v))
        (specialDerivative (1 : Frobenius.SpecialOrthogonal n) w)) := by
  rw [specialCurvature_invariant, map_smul]
  rw [specialDerivative_mulInvariantVectorField, specialDerivative_bracket,
    specialDerivative_bracket]
  rfl

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalInvariantCurvature
