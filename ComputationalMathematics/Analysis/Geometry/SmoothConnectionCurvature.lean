import ComputationalMathematics.Analysis.Geometry.SmoothConnection
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.Abel

/-!
# Actual smooth Lie brackets and curvature of a smooth connection

The bracket is Mathlib's actual manifold Lie bracket, bundled using its proved
smoothness. Curvature is the actual commutator of the given genuine smooth
connection, with the actual bracket correction. Alternation is proved from
these operations. This is a generic API for a SmoothConnection; it does not
construct a Levi-Civita connection or assume a desired curvature profile.
Complete real model spaces retain their given norms; all finite models,
including dimension zero, are included.
-/
noncomputable section
set_option autoImplicit false
open VectorField
open scoped Manifold ContDiff
namespace NumStability.Analysis.Geometry.SmoothConnectionCurvature
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- The actual manifold Lie bracket, as a genuine bundled smooth section. -/
def bracket (U V : SmoothTangentField I M) : SmoothTangentField I M where
  toFun := mlieBracket I U V
  contMDiff_toFun := by
    let : IsManifold I ((⊤ : ℕ∞) + 1) M := by
      simpa using (inferInstance : IsManifold I ∞ M)
    have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top
    let : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) h2
    exact ContDiff.mlieBracket_vectorField (m := ⊤) (n := ⊤)
      U.contMDiff V.contMDiff (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top)

@[simp]
theorem bracket_apply (U V : SmoothTangentField I M) (x : M) :
    bracket I M U V x = mlieBracket I U V x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Antisymmetry is inherited from the actual builtin bracket. -/
theorem bracket_swap (U V : SmoothTangentField I M) :
    bracket I M U V = -bracket I M V U := by
  ext x
  exact mlieBracket_swap_apply

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem bracket_self (U : SmoothTangentField I M) : bracket I M U U = 0 := by
  ext x
  change mlieBracket I U U x = 0
  rw [mlieBracket_self]
  rfl

omit [CompleteSpace E] in
private theorem connection_zero_left (C : SmoothConnection I M)
    (W : SmoothTangentField I M) : C.covDeriv 0 W = 0 := by
  have h : C.covDeriv 0 W = C.covDeriv 0 W + C.covDeriv 0 W := by
    simpa only [zero_add] using C.add_left 0 0 W
  apply add_left_cancel (a := C.covDeriv 0 W)
  simpa only [add_zero] using h.symm

omit [CompleteSpace E] in
private theorem connection_neg_left (C : SmoothConnection I M)
    (U W : SmoothTangentField I M) : C.covDeriv (-U) W = -C.covDeriv U W := by
  have h := C.add_left U (-U) W
  rw [add_neg_cancel, connection_zero_left I M C W] at h
  apply eq_neg_iff_add_eq_zero.mpr
  rw [add_comm]
  exact h.symm

/-- Curvature is the actual connection commutator with builtin bracket correction. -/
def curvature (C : SmoothConnection I M) (U V W : SmoothTangentField I M) :
    SmoothTangentField I M :=
  C.covDeriv U (C.covDeriv V W) - C.covDeriv V (C.covDeriv U W) -
    C.covDeriv (bracket I M U V) W

@[simp]
theorem curvature_apply (C : SmoothConnection I M)
    (U V W : SmoothTangentField I M) (x : M) :
    curvature I M C U V W x =
      C.covDeriv U (C.covDeriv V W) x - C.covDeriv V (C.covDeriv U W) x -
        C.covDeriv (bracket I M U V) W x := rfl

/-- The constructed curvature vanishes when its first two fields coincide. -/
theorem curvature_self (C : SmoothConnection I M) (U W : SmoothTangentField I M) :
    curvature I M C U U W = 0 := by
  simp only [curvature, bracket_self, connection_zero_left, sub_self]

/-- The constructed curvature is alternating in its first two fields. -/
theorem curvature_swap (C : SmoothConnection I M) (U V W : SmoothTangentField I M) :
    curvature I M C U V W = -curvature I M C V U W := by
  rw [curvature, curvature, bracket_swap I M U V, connection_neg_left]
  abel

end NumStability.Analysis.Geometry.SmoothConnectionCurvature
