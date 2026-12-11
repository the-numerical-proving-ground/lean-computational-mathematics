import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalTranslationDerivative

/-!
# The actual orthogonal Lie bracket in ambient matrices

A chain identity for the actual manifold
bracket is obtained in actual source charts from the ordinary C² identity.
Only chart derivatives are inverted. The rectangular ambient inclusion is
never used as a pullback map. The final identities use the existing builtin
GroupLieAlgebra bracket, chosen atlases, and actual inclusion derivatives.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle
open scoped Topology ContDiff Manifold

namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalLieBracket

open VectorField OrthogonalLinearization OrthogonalFixedSkew OrthogonalTangentKernel
  OrthogonalSmoothInclusion OrthogonalSmoothGroup OrthogonalTranslationDerivative

/-- The actual manifold derivative with its existing underlying model types
explicit, without installing a norm on an abstract tangent fiber. -/
abbrev modelDerivative {E F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] (f : M → F) (x : M) : E →L[ℝ] F :=
  (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f x : E →L[ℝ] F)

section ChainIdentity

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]

omit [CompleteSpace E] in
/-- In actual source coordinates, apply the derivative of the map to a
pulled-back vector. Only the invertible chart derivative is cancelled. -/
theorem fderiv_chart_symm_apply_pullback
    (f : M → F) (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ f)
    (X : M → E) (x : M) {z : E}
    (hz : z ∈ (extChartAt (𝓘(ℝ, E)) x).target) :
    fderiv ℝ (f ∘ (extChartAt (𝓘(ℝ, E)) x).symm) z
        (mpullbackWithin (𝓘(ℝ, E)) (𝓘(ℝ, E))
          (extChartAt (𝓘(ℝ, E)) x).symm X univ z) =
      modelDerivative (E := E) (F := F) f
        ((extChartAt (𝓘(ℝ, E)) x).symm z)
        (X ((extChartAt (𝓘(ℝ, E)) x).symm z)) := by
  have hs : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (extChartAt (𝓘(ℝ, E)) x).symm z := by
    simpa using! contMDiffWithinAt_extChartAt_symm_range (n := ∞) x hz
  have hinv : ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E))
      (extChartAt (𝓘(ℝ, E)) x).symm z : E →L[ℝ] E)).IsInvertible := by
    simpa using isInvertible_mfderivWithin_extChartAt_symm hz
  have hc : fderiv ℝ (f ∘ (extChartAt (𝓘(ℝ, E)) x).symm) z =
      (modelDerivative (E := E) (F := F) f ((extChartAt (𝓘(ℝ, E)) x).symm z)).comp
        (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E))
          (extChartAt (𝓘(ℝ, E)) x).symm z : E →L[ℝ] E) := by
    simpa only [mfderiv_eq_fderiv, modelDerivative] using! mfderiv_comp z
      ((hf _).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      (hs.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  rw [hc, ContinuousLinearMap.comp_apply]
  simp only [mpullbackWithin_apply, mfderivWithin_univ]
  exact congrArg (modelDerivative (E := E) (F := F) f ((extChartAt (𝓘(ℝ, E)) x).symm z))
    (hinv.self_apply_inverse _)

/-- The derivative of a smooth map applied to the actual manifold bracket is
the commutator of its two directional derivatives. The directional-image
maps are assumed differentiable at the point, avoiding any identification of
moving tangent coordinates with constant coordinates. -/
theorem mfderiv_apply_mlieBracket
    (f : M → F) (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ f)
    (U V : M → E) (x : M)
    (hU : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun y => (TotalSpace.mk' E y (U y) : TangentBundle (𝓘(ℝ, E)) M)) x)
    (hV : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun y => (TotalSpace.mk' E y (V y) : TangentBundle (𝓘(ℝ, E)) M)) x)
    (hDU : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, F))
      (fun y => modelDerivative (E := E) (F := F) f y (U y)) x)
    (hDV : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, F))
      (fun y => modelDerivative (E := E) (F := F) f y (V y)) x) :
    modelDerivative (E := E) (F := F) f x (mlieBracket (𝓘(ℝ, E)) U V x) =
      modelDerivative (E := E) (F := F)
          (fun y => modelDerivative (E := E) (F := F) f y (V y)) x (U x) -
        modelDerivative (E := E) (F := F)
          (fun y => modelDerivative (E := E) (F := F) f y (U y)) x (V x) := by
  let e := extChartAt (𝓘(ℝ, E)) x
  let z := e x
  let s : E → M := e.symm
  let U' : E → E := mpullbackWithin (𝓘(ℝ, E)) (𝓘(ℝ, E)) s U univ
  let V' : E → E := mpullbackWithin (𝓘(ℝ, E)) (𝓘(ℝ, E)) s V univ
  have hsx : s z = x := extChartAt_to_inv x
  have hs : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ s z := by
    simpa [s, z, e] using!
      contMDiffWithinAt_extChartAt_symm_range_self (I := 𝓘(ℝ, E)) (n := ∞) x
  have hsD := hs.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hcoord : ContDiffAt ℝ ∞ (f ∘ s) z :=
    ((hf (s z)).comp z hs).contDiffAt
  have hU' : DifferentiableAt ℝ U' z := by
    simpa [U', s, z, e, differentiableWithinAt_univ] using
      (hU.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
  have hV' : DifferentiableAt ℝ V' z := by
    simpa [V', s, z, e, differentiableWithinAt_univ] using
      (hV.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
  have hs_inv : ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) s z : E →L[ℝ] E)).IsInvertible := by
    simpa [s, z, e] using
      isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) (mem_extChartAt_target x)
  have hInv : (modelDerivative (E := E) (F := E) (e : M → E) x).inverse =
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) s z : E →L[ℝ] E) := by
    apply ContinuousLinearMap.inverse_eq
    · simpa [e, s, z] using!
        mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm'
          (I := 𝓘(ℝ, E)) (mem_extChartAt_source x)
    · simpa [e, s, z] using!
        mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
          (I := 𝓘(ℝ, E)) (mem_extChartAt_source x)
  have hbr : mlieBracket (𝓘(ℝ, E)) U V x =
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) s z : E →L[ℝ] E) (lieBracket (E := E) ℝ U' V' z) := by
    simpa only [mlieBracket, mlieBracketWithin_apply, ModelWithCorners.range_eq_univ,
      preimage_univ, univ_inter, lieBracketWithin_univ, e, s, z, U', V'] using!
      congrArg (fun L => L (lieBracket (E := E) ℝ U' V' z)) hInv
  have hvec (X : M → E) :
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) s z : E →L[ℝ] E)
        (mpullbackWithin (𝓘(ℝ, E)) (𝓘(ℝ, E)) s X univ z) = X x := by
    simp only [mpullbackWithin_apply, mfderivWithin_univ, hs_inv.self_apply_inverse, hsx]
  have htransfer
      (X Y : M → E)
      (hDX : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, F))
        (fun y => modelDerivative (E := E) (F := F) f y (X y)) x) :
      fderiv ℝ (fun q => fderiv ℝ (f ∘ s) q
        (mpullbackWithin (𝓘(ℝ, E)) (𝓘(ℝ, E)) s X univ q)) z
        (mpullbackWithin (𝓘(ℝ, E)) (𝓘(ℝ, E)) s Y univ z) =
      modelDerivative (E := E) (F := F)
        (fun y => modelDerivative (E := E) (F := F) f y (X y)) x (Y x) := by
    have heq : (fun q => fderiv ℝ (f ∘ s) q
        (mpullbackWithin (𝓘(ℝ, E)) (𝓘(ℝ, E)) s X univ q)) =ᶠ[𝓝 z]
        (fun y => modelDerivative (E := E) (F := F) f y (X y)) ∘ s := by
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x] with q hq
      exact fderiv_chart_symm_apply_pullback f hf X x hq
    have hc : fderiv ℝ ((fun y => modelDerivative (E := E) (F := F) f y (X y)) ∘ s) z =
        (modelDerivative (E := E) (F := F) (fun y => modelDerivative (E := E) (F := F) f y (X y)) (s z)).comp
          (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) s z : E →L[ℝ] E) := by
      have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, F)) z
        (g := fun y => modelDerivative (E := E) (F := F) f y (X y)) (f := s)
        (by simpa only [hsx] using hDX) hsD
      rw [mfderiv_eq_fderiv] at h
      exact h
    rw [heq.fderiv_eq, hc, ContinuousLinearMap.comp_apply]
    simpa only [hsx] using! congrArg
      (modelDerivative (E := E) (F := F)
        (fun y => modelDerivative (E := E) (F := F) f y (X y)) (s z)) (hvec Y)
  calc
    modelDerivative (E := E) (F := F) f x (mlieBracket (𝓘(ℝ, E)) U V x) =
        fderiv ℝ (f ∘ s) z (lieBracket (E := E) ℝ U' V' z) := by
      have hc : fderiv ℝ (f ∘ s) z = (modelDerivative (E := E) (F := F) f (s z)).comp
          (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) s z : E →L[ℝ] E) := by
        simpa only [mfderiv_eq_fderiv, modelDerivative] using! mfderiv_comp z
          ((hf (s z)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)) hsD
      rw [hbr, hc, ContinuousLinearMap.comp_apply, hsx]
      rfl
    _ = fderiv ℝ (fun q => fderiv ℝ (f ∘ s) q (V' q)) z (U' z) -
        fderiv ℝ (fun q => fderiv ℝ (f ∘ s) q (U' q)) z (V' z) :=
      fderiv_apply_lieBracket (E := E) (F := F) hcoord
        (by simp) hU' hV'
    _ = _ := by
      simpa only [U', V'] using congrArg₂ (fun a b : F => a - b)
        (htransfer V U hDV) (htransfer U V hDU)

end ChainIdentity

/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra

section MatrixImages

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]

/-- Matrix-valued directional images given by fixed right multiplications
convert the actual bracket chain identity into an actual matrix expression. -/
theorem mfderiv_mlieBracket_of_matrix_images {n : ℕ}
    (j : M → Mat n) (hj : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, Mat n)) ∞ j)
    (U V : M → E) (x : M)
    (hU : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun y => (TotalSpace.mk' E y (U y) : TangentBundle (𝓘(ℝ, E)) M)) x)
    (hV : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun y => (TotalSpace.mk' E y (V y) : TangentBundle (𝓘(ℝ, E)) M)) x)
    (K L : Mat n)
    (hK : ∀ y, modelDerivative (E := E) (F := Mat n) j y (U y) = j y * K)
    (hL : ∀ y, modelDerivative (E := E) (F := Mat n) j y (V y) = j y * L) :
    modelDerivative (E := E) (F := Mat n) j x (mlieBracket (𝓘(ℝ, E)) U V x) =
      (j x * K) * L - (j x * L) * K := by
  let RK := (ContinuousLinearMap.mul ℝ (Mat n)).flip K
  let RL := (ContinuousLinearMap.mul ℝ (Mat n)).flip L
  have hJK := (RK.hasFDerivAt.hasMFDerivAt.comp x
    ((hj x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt)
  have hJL := (RL.hasFDerivAt.hasMFDerivAt.comp x
    ((hj x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt)
  have heqK : (fun y => modelDerivative (E := E) (F := Mat n) j y (U y)) =
      (RK : Mat n → Mat n) ∘ j := funext hK
  have heqL : (fun y => modelDerivative (E := E) (F := Mat n) j y (V y)) =
      (RL : Mat n → Mat n) ∘ j := funext hL
  have hDK : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, Mat n))
      (fun y => modelDerivative (E := E) (F := Mat n) j y (U y)) x := by
    rw [heqK]; exact hJK.mdifferentiableAt
  have hDL : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, Mat n))
      (fun y => modelDerivative (E := E) (F := Mat n) j y (V y)) x := by
    rw [heqL]; exact hJL.mdifferentiableAt
  have hJK' : modelDerivative (E := E) (F := Mat n) ((RK : Mat n → Mat n) ∘ j) x =
      RK.comp (modelDerivative (E := E) (F := Mat n) j x) := hJK.mfderiv
  have hJL' : modelDerivative (E := E) (F := Mat n) ((RL : Mat n → Mat n) ∘ j) x =
      RL.comp (modelDerivative (E := E) (F := Mat n) j x) := hJL.mfderiv
  rw [mfderiv_apply_mlieBracket j hj U V x hU hV hDK hDL,
    heqK, heqL, hJK', hJL']
  simp only [ContinuousLinearMap.comp_apply, hK, hL]
  rfl

end MatrixImages

/-- The chosen charts of the orthogonal group, modelled on skew-symmetric matrices. -/
local instance orthogonalCharts (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  OrthogonalSmoothAtlas.chosenChartedSpace n
local instance orthogonalGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  orthogonalLieGroup n
/-- The chosen charts of the special orthogonal group, modelled on skew-symmetric matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (Frobenius.SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) ∞ (Frobenius.SpecialOrthogonal n) :=
  specialLieGroup n
local instance orthogonalMinGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) (minSmoothness ℝ 3) (Matrix.orthogonalGroup (Fin n) ℝ) :=
  LieGroup.of_le (n := ∞)
    (by simp)
local instance specialMinGroup (n : ℕ) :
    LieGroup (𝓘(ℝ, Skew n)) (minSmoothness ℝ 3) (Frobenius.SpecialOrthogonal n) :=
  LieGroup.of_le (n := ∞)
    (by simp)

/-- The actual builtin Lie algebra bracket on O maps to the matrix commutator
of the two actual inclusion-derivative images at the identity. -/
theorem orthogonalDerivative_bracket {n : ℕ}
    (v w : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) :
    orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ)
        (⁅v, w⁆ : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Matrix.orthogonalGroup (Fin n) ℝ)) =
      orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) v *
          orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) w -
        orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) w *
          orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) v := by
  rw [GroupLieAlgebra.bracket_def]
  simpa using! mfderiv_mlieBracket_of_matrix_images
    (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Mat n)
    (contMDiff_orthogonal_val n) (mulInvariantVectorField v) (mulInvariantVectorField w)
    (1 : Matrix.orthogonalGroup (Fin n) ℝ)
    ((contMDiff_mulInvariantVectorField v 1).mdifferentiableAt (by simp))
    ((contMDiff_mulInvariantVectorField w 1).mdifferentiableAt (by simp))
    (orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) v)
    (orthogonalDerivative (1 : Matrix.orthogonalGroup (Fin n) ℝ) w)
    (fun A => orthogonalDerivative_mulInvariantVectorField v A)
    (fun A => orthogonalDerivative_mulInvariantVectorField w A)

/-- The same actual builtin bracket identity on SO, for its identical chosen
transported atlas and every natural matrix dimension, including zero. -/
theorem specialDerivative_bracket {n : ℕ}
    (v w : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) :
    specialDerivative (1 : Frobenius.SpecialOrthogonal n)
        (⁅v, w⁆ : GroupLieAlgebra (𝓘(ℝ, Skew n)) (Frobenius.SpecialOrthogonal n)) =
      specialDerivative (1 : Frobenius.SpecialOrthogonal n) v *
          specialDerivative (1 : Frobenius.SpecialOrthogonal n) w -
        specialDerivative (1 : Frobenius.SpecialOrthogonal n) w *
          specialDerivative (1 : Frobenius.SpecialOrthogonal n) v := by
  rw [GroupLieAlgebra.bracket_def]
  simpa using! mfderiv_mlieBracket_of_matrix_images
    (Subtype.val : Frobenius.SpecialOrthogonal n → Mat n)
    (contMDiff_special_val n) (mulInvariantVectorField v) (mulInvariantVectorField w)
    (1 : Frobenius.SpecialOrthogonal n)
    ((contMDiff_mulInvariantVectorField v 1).mdifferentiableAt (by simp))
    ((contMDiff_mulInvariantVectorField w 1).mdifferentiableAt (by simp))
    (specialDerivative (1 : Frobenius.SpecialOrthogonal n) v)
    (specialDerivative (1 : Frobenius.SpecialOrthogonal n) w)
    (fun A => specialDerivative_mulInvariantVectorField v A)
    (fun A => specialDerivative_mulInvariantVectorField w A)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalLieBracket
