import ComputationalMathematics.HDP.Matrix.Projection.HaarLaw
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Canonical laws of orthogonal projection matrices

Haar orbit laws depend only on the exact projection rank. Averaging over
actual orthogonal conjugations shows that every invariant probability law
supported on those projectors is the same canonical law, including dimension zero.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal
open NumStability.EuclideanProjection NumStability.RealProjection
namespace NumStability.HDP.Matrix.Projection

private lemma exists_perm_mem_iff {n : ℕ} (I J : Finset (Fin n)) (h : I.card = J.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ J ↔ i ∈ I := by
  classical
  let S : Set (Fin n) := I
  let T : Set (Fin n) := J
  let e1 : S ≃ T := Fintype.equivOfCardEq (by simpa [S,T] using h)
  let e2 : (Sᶜ : Set (Fin n)) ≃ (Tᶜ : Set (Fin n)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_congr e1])
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl S).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl T))
  refine ⟨σ, ?_⟩
  intro i
  by_cases hi : i ∈ I
  · have he : σ i = (e1 ⟨i,hi⟩).val := by
      dsimp [σ]
      rw [Equiv.Set.sumCompl_symm_apply_of_mem (show i ∈ S from hi)]
      rfl
    have hj : σ i ∈ J := by rw [he]; exact (e1 ⟨i,hi⟩).property
    simp [hj,hi]
  · have he : σ i = (e2 ⟨i,hi⟩).val := by
      dsimp [σ]
      rw [Equiv.Set.sumCompl_symm_apply_of_notMem (show i ∉ S from hi)]
      rfl
    have hj : σ i ∉ J := by rw [he]; exact (e2 ⟨i,hi⟩).property
    simp [hj,hi]

private def permutationOrthogonal {n : ℕ} (σ : Equiv.Perm (Fin n)) : RealOrthogonalGroup n :=
  ⟨σ.permMatrix ℝ, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr (by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
    simp)⟩

private lemma perm_conjugate_coordinate {n : ℕ} (I J : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (h : ∀ i, σ i ∈ J ↔ i ∈ I) :
    conjugatedCoordinateProjectionMatrix I (permutationOrthogonal σ) =
      coordinateProjectionMatrix J := by
  classical
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  change ((σ.permMatrix ℝ).transpose * coordinateProjectionMatrix I * σ.permMatrix ℝ) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  ext i
  have hi : σ.symm i ∈ I ↔ i ∈ J := by simpa using (h (σ.symm i)).symm
  simp [coordinateProjectionMatrix, Matrix.mulVec_diagonal, Function.comp_def, hi]

lemma haarProjectionLaw_eq_of_card_eq {n : ℕ} (I J : Finset (Fin n))
    (h : I.card = J.card) : haarProjectionLaw I = haarProjectionLaw J := by
  obtain ⟨σ,hσ⟩ := exists_perm_mem_iff I J h
  have hRep := perm_conjugate_coordinate I J σ hσ
  have hLaw := haarProjectionLaw_change_basis I (permutationOrthogonal σ)
  rw [← conjugatedCoordinateProjectionMatrix, hRep] at hLaw
  exact hLaw.symm

lemma projection_orbit_law_eq {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hSym : P.transpose = P) (hIdem : P * P = P)
    (J : Finset (Fin n)) (hRank : P.rank = J.card) :
    Measure.map (fun U : RealOrthogonalGroup n =>
      (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U)
      (NumStability.normalizedOrthogonalHaar n) = haarProjectionLaw J := by
  obtain ⟨I,V,hRep,hI⟩ := exists_coordinate_projection_representation P hSym hIdem
  have hLaw := haarProjectionLaw_change_basis I V
  rw [← conjugatedCoordinateProjectionMatrix, ← hRep] at hLaw
  exact hLaw.trans (haarProjectionLaw_eq_of_card_eq I J (hI.trans hRank))


/-- Orthogonal invariance and exact projector rank characterize the full Haar
projection law, in every finite dimension including zero. -/
theorem invariant_projectionLaw_eq_haar {n : ℕ} (J : Finset (Fin n))
    (ν : Measure (Matrix (Fin n) (Fin n) ℝ)) [IsProbabilityMeasure ν]
    (hInv : ∀ U : RealOrthogonalGroup n, Measure.map
      (fun P : Matrix (Fin n) (Fin n) ℝ =>
        (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U) ν = ν)
    (hSupport : ∀ᵐ P ∂ν, P.transpose = P ∧ P * P = P ∧ P.rank = J.card) :
    ν = haarProjectionLaw J := by
  classical
  apply Measure.ext
  intro S hS
  let f : RealOrthogonalGroup n → Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞ :=
    fun U P => S.indicator (fun _ => 1)
      ((U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U)
  have hJoint : Measurable (fun w : RealOrthogonalGroup n × Matrix (Fin n) (Fin n) ℝ =>
      (w.1 : Matrix (Fin n) (Fin n) ℝ).transpose * w.2 * w.1) := by fun_prop
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hS).comp hJoint
  have hInner (U : RealOrthogonalGroup n) : (∫⁻ P, f U P ∂ν) = ν S := by
    have hConj : Measurable (fun P : Matrix (Fin n) (Fin n) ℝ =>
        (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U) := by fun_prop
    have hB : MeasurableSet {P : Matrix (Fin n) (Fin n) ℝ |
        (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U ∈ S} := hS.preimage hConj
    calc
      _ = ν {P | (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U ∈ S} := by
        change (∫⁻ P, ({P : Matrix (Fin n) (Fin n) ℝ |
          (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U ∈ S}.indicator (fun _ => 1)) P ∂ν) = _
        exact lintegral_indicator_one hB
      _ = ν S := (Measure.map_apply hConj hS).symm.trans
        (congrArg (fun η : Measure (Matrix (Fin n) (Fin n) ℝ) => η S) (hInv U))
  have hOuter : ∀ᵐ P ∂ν,
      (∫⁻ U, f U P ∂NumStability.normalizedOrthogonalHaar n) = (haarProjectionLaw J) S := by
    filter_upwards [hSupport] with P hP
    have hOrbit : Measurable (fun U : RealOrthogonalGroup n =>
        (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U) := by fun_prop
    have hB : MeasurableSet {U : RealOrthogonalGroup n |
        (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U ∈ S} := hS.preimage hOrbit
    calc
      _ = (NumStability.normalizedOrthogonalHaar n)
          {U | (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U ∈ S} := by
        change (∫⁻ U, ({U : RealOrthogonalGroup n |
          (U : Matrix (Fin n) (Fin n) ℝ).transpose * P * U ∈ S}.indicator (fun _ => 1)) U
          ∂NumStability.normalizedOrthogonalHaar n) = _
        exact lintegral_indicator_one hB
      _ = (haarProjectionLaw J) S := (Measure.map_apply hOrbit hS).symm.trans
        (congrArg (fun η : Measure (Matrix (Fin n) (Fin n) ℝ) => η S)
          (projection_orbit_law_eq P hP.1 hP.2.1 J hP.2.2))
  calc
    ν S = ∫⁻ _U : RealOrthogonalGroup n, ν S ∂NumStability.normalizedOrthogonalHaar n := by simp
    _ = ∫⁻ U, ∫⁻ P, f U P ∂ν ∂NumStability.normalizedOrthogonalHaar n := by
      apply lintegral_congr
      intro U
      exact (hInner U).symm
    _ = ∫⁻ P, ∫⁻ U, f U P ∂NumStability.normalizedOrthogonalHaar n ∂ν :=
      lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ _P, (haarProjectionLaw J) S ∂ν := lintegral_congr_ae hOuter
    _ = (haarProjectionLaw J) S := by simp


end NumStability.HDP.Matrix.Projection
