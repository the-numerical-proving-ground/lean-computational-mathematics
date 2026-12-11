import ComputationalMathematics.Source.RandomVectors.RandomProjections.NonadaptiveProjectionLaw.Signature
import ComputationalMathematics.Source.RandomVectors.RandomProjections.NonadaptiveProjectionFailureProbability.Contract

/-! # Proof for the scaled projection matrix

The Grassmannian of projection matrices and the Grassmannian of subspaces are identified by
mutually inverse measurable maps that carry one canonical law to the other. Under the
continuous linear equivalence between matrices and operators, the scaled projection matrix
corresponds to the scaled projection operator and coordinate lengths correspond to norms. Hence
the statement is equivalent to `NonadaptiveProjectionFailureProbability.Statement`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NumStability.HDP.Contract.NonadaptiveProjectionLaw

open NumStability.HDP.Geometry.Grassmannian.Coordinates
open NumStability.HDP.RealSubspace (matrixOperatorContinuousLinearEquiv)
open NonadaptiveProjectionOperatorLaw (reductionMap Operator)
attribute [local instance] NonadaptiveProjectionOperatorLaw.grassmannMeasurableSpace
  NonadaptiveProjectionOperatorLaw.operatorMeasurableSpace

/-- Operators on `ℝⁿ` with the operator-norm Borel σ-algebra form a Borel space. -/
local instance (n : ℕ) : BorelSpace (Operator n) := ⟨rfl⟩

theorem law_map_toOld (n m : ℕ) (hmn : m ≤ n) :
    (Canonical.law n m hmn).map (toOld n m) =
      NumStability.HDP.RealSubspace.CanonicalLaw.intrinsicLaw n m hmn := by
  exact ((invariant_iff_hasLaw n m hmn (Canonical.law n m hmn) id measurable_id).mp
    (Canonical.law_invariant n m hmn)).map_eq

theorem law_map_fromOld (n m : ℕ) (hmn : m ≤ n) :
    (NumStability.HDP.RealSubspace.CanonicalLaw.intrinsicLaw n m hmn).map (fromOld n m) =
      Canonical.law n m hmn := by
  rw [← law_map_toOld n m hmn,
    Measure.map_map (measurable_fromOld n m) (measurable_toOld n m)]
  simp only [Function.comp_def, from_toOld]
  exact Measure.map_id

theorem reductionMatrix_measurable (n m : ℕ) : Measurable (reductionMatrix n m) :=
  (show Measurable (fun E : Grassmannian n m => E.val) from
    Canonical.measurable_val n m).const_smul (Real.sqrt ((n : ℝ) / (m : ℝ)))

theorem operator_reductionMatrix (n m : ℕ) (E : Grassmannian n m) :
    matrixOperatorContinuousLinearEquiv n (reductionMatrix n m E) =
      reductionMap n m (toOld n m E) := by
  let c := Real.sqrt ((n : ℝ) / (m : ℝ))
  let T := matrixOperatorContinuousLinearEquiv n
  change T (c • E.val) = c • NumStability.HDP.RealSubspace.projectionOperator n (toOld n m E).val
  calc
    T (c • E.val) = c • T E.val := T.map_smul c E.val
    _ = _ := by
      rw [← NumStability.HDP.RealSubspace.matrixOperatorContinuousLinearEquiv_projection]
      rw [show NumStability.RealProjection.subspaceProjectionMatrix n (toOld n m E).val = E.val from
        NumStability.HDP.ProjectorMatrixEquivalence.projection_toOld n m _]

theorem outputLength_eq (n : ℕ) (A : Mat n) (x : Ambient n) :
    outputLength n A x = ‖matrixOperatorContinuousLinearEquiv n A x‖ := by
  change _ = ‖WithLp.toLp 2 (Matrix.mulVec A (WithLp.ofLp x))‖
  rw [EuclideanSpace.norm_eq]
  simp only [outputLength, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]

theorem good_iff (n m : ℕ) (X : Finset (Ambient n)) (ε : ℝ) (E : Grassmannian n m) :
    Good n m X ε E ↔ NonadaptiveProjectionOperatorLaw.Good n m X ε (toOld n m E) := by
  simp only [Good, NonadaptiveProjectionOperatorLaw.Good, outputLength_eq, operator_reductionMatrix, map_sub]

theorem statement_equivalence : Statement.{u} ↔ NonadaptiveProjectionFailureProbability.Statement.{u} := by
  constructor
  · rintro ⟨C, c, hC, hc, h⟩
    refine ⟨C, c, hC, hc, ?_⟩
    intro n m hm hmn
    obtain ⟨μQ, heq, hp, hQ, hData⟩ := h n m hm hmn
    let := hp
    let T := matrixOperatorContinuousLinearEquiv n
    have hT : Measurable T := T.continuous.measurable
    have hfun : reductionMap n m = T ∘ reductionMatrix n m ∘ fromOld n m := by
      funext E
      simp only [Function.comp_apply, T, operator_reductionMatrix, to_fromOld]
    have hred : Measurable (reductionMap n m) := hfun ▸
      hT.comp (hQ.comp (measurable_fromOld n m))
    have hμ : μQ.map T = (NumStability.HDP.RealSubspace.CanonicalLaw.intrinsicLaw n m hmn).map
        (reductionMap n m) := by
      rw [heq, hfun]
      calc
        _ = (Canonical.law n m hmn).map (T ∘ reductionMatrix n m) := Measure.map_map hT hQ
        _ = ((NumStability.HDP.RealSubspace.CanonicalLaw.intrinsicLaw n m hmn).map
            (fromOld n m)).map (T ∘ reductionMatrix n m) := by rw [law_map_fromOld]
        _ = _ := Measure.map_map (hT.comp hQ) (measurable_fromOld n m)
    refine ⟨μQ.map T, hμ, inferInstance, hred, ?_⟩
    intro Ω _ P _ E hE hEMap
    have hR : Measurable (fromOld n m ∘ E) := (measurable_fromOld n m).comp hE
    have hRMap : P.map (fromOld n m ∘ E) = Canonical.law n m hmn := by
      rw [← Measure.map_map (measurable_fromOld n m) hE, hEMap, law_map_fromOld]
    obtain ⟨hReal, hRealMap, hBounds⟩ := hData Ω P (fromOld n m ∘ E) hR hRMap
    refine ⟨hred.comp hE, ?_, ?_⟩
    · change P.map (reductionMap n m ∘ E) = _
      rw [hfun, ← hRealMap]
      exact (Measure.map_map hT hReal).symm
    · intro N hN X hX ε hε hdim
      simpa only [Function.comp_apply, good_iff, to_fromOld] using hBounds N hN X hX ε hε hdim
  · rintro ⟨C, c, hC, hc, h⟩
    refine ⟨C, c, hC, hc, ?_⟩
    intro n m hm hmn
    obtain ⟨μQ, heq, hp, hQ, hData⟩ := h n m hm hmn
    let := hp
    let T := matrixOperatorContinuousLinearEquiv n
    have hT : Measurable T.symm := T.symm.continuous.measurable
    have hfun : reductionMatrix n m = T.symm ∘ reductionMap n m ∘ toOld n m := by
      funext E
      simp only [Function.comp_apply, T, ← operator_reductionMatrix,
        ContinuousLinearEquiv.symm_apply_apply]
    have hred : Measurable (reductionMatrix n m) := reductionMatrix_measurable n m
    have hμ : μQ.map T.symm = (Canonical.law n m hmn).map (reductionMatrix n m) := by
      rw [heq, hfun]
      calc
        _ = (NumStability.HDP.RealSubspace.CanonicalLaw.intrinsicLaw n m hmn).map
            (T.symm ∘ reductionMap n m) := Measure.map_map hT hQ
        _ = ((Canonical.law n m hmn).map (toOld n m)).map
            (T.symm ∘ reductionMap n m) := by rw [law_map_toOld]
        _ = _ := Measure.map_map (hT.comp hQ) (measurable_toOld n m)
    refine ⟨μQ.map T.symm, hμ, inferInstance, hred, ?_⟩
    intro Ω _ P _ E hE hEMap
    have hR : Measurable (toOld n m ∘ E) := (measurable_toOld n m).comp hE
    have hRMap : P.map (toOld n m ∘ E) =
        NumStability.HDP.RealSubspace.CanonicalLaw.intrinsicLaw n m hmn := by
      rw [← Measure.map_map (measurable_toOld n m) hE, hEMap, law_map_toOld]
    obtain ⟨hReal, hRealMap, hBounds⟩ := hData Ω P (toOld n m ∘ E) hR hRMap
    refine ⟨hred.comp hE, ?_, ?_⟩
    · change P.map (reductionMatrix n m ∘ E) = _
      rw [hfun, ← hRealMap]
      exact (Measure.map_map hT hReal).symm
    · intro N hN X hX ε hε hdim
      simpa only [Function.comp_apply, good_iff] using hBounds N hN X hX ε hε hdim

theorem contract : Statement.{u} :=
  statement_equivalence.mpr NonadaptiveProjectionFailureProbability.contract

end NumStability.HDP.Contract.NonadaptiveProjectionLaw
