import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalChartTransition
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Actual orthogonal charts from analytic ambient charts

A supplied ambient constraint chart restricts to an actual orthogonal subtype
chart with explicit formulas. These formulas identify actual overlap maps with
the ambient fixed-skew transition formula and establish their smoothness.
All natural dimensions, including zero, remain included.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology ContDiff
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalChartSlicing
open OrthogonalLinearization SymmetricConstraintCalculus OrthogonalLocalFiber
  OrthogonalFixedSkew OrthogonalLocalChart OrthogonalChartTransition

/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  Matrix.finiteDimensional

/-- Slice a supplied actual ambient constraint chart, retaining its formulas. -/
theorem exists_local_chart_of_ambient {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (χ : OpenPartialHomeomorph (Mat n) (Sym n × (derivative (A : Mat n)).ker))
    (hfst : ∀ B, (χ B).1 = symmetricConstraint B)
    (hχA : χ (A : Mat n) = (symmetricConstraint (A : Mat n), 0))
    (hA : (A : Mat n) ∈ χ.source) :
    ∃ c : OpenPartialHomeomorph (Matrix.orthogonalGroup (Fin n) ℝ) (Skew n),
      c.source = {B : Matrix.orthogonalGroup (Fin n) ℝ | (B : Mat n) ∈ χ.source} ∧
      c.target = {K | (symmetricConstraint (A : Mat n),
        skewKernelContinuousEquiv (A : Mat n) A.property K) ∈ χ.target} ∧
      (∀ B, c B = (skewKernelContinuousEquiv (A : Mat n) A.property).symm
        (χ (B : Mat n)).2) ∧
      (∀ K ∈ c.target, (c.symm K : Mat n) = χ.symm
        (symmetricConstraint (A : Mat n),
          skewKernelContinuousEquiv (A : Mat n) A.property K)) ∧
      A ∈ c.source ∧ c A = 0 := by
  classical
  let e := skewKernelContinuousEquiv (A : Mat n) A.property
  let fA := symmetricConstraint (A : Mat n)
  let U : Set (Matrix.orthogonalGroup (Fin n) ℝ) := {B | (B : Mat n) ∈ χ.source}
  let V : Set (Skew n) := {K | (fA, e K) ∈ χ.target}
  let slice : Skew n → Sym n × (derivative (A : Mat n)).ker := fun K => (fA, e K)
  have hs : Continuous slice := continuous_const.prodMk e.continuous
  have hlevel (K : Skew n) (hK : K ∈ V) :
      χ.symm (slice K) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    have hr := congrArg Prod.fst (χ.right_inv hK)
    rw [hfst] at hr
    apply (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr
    have hh := congrArg Subtype.val hr
    have hh' : (χ.symm (slice K)).transpose * χ.symm (slice K) =
        (A : Mat n).transpose * (A : Mat n) := by
      simpa only [slice, fA, symmetricConstraint_val] using hh
    exact hh'.trans ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp A.property)
  let inv : Skew n → Matrix.orthogonalGroup (Fin n) ℝ := fun K =>
    if hK : K ∈ V then ⟨χ.symm (slice K), hlevel K hK⟩ else A
  have hinv (K : Skew n) (hK : K ∈ V) :
      (inv K : Mat n) = χ.symm (slice K) := by simp only [inv, dite_eq_left hK]
  have hpair (B : Matrix.orthogonalGroup (Fin n) ℝ) :
      slice (e.symm (χ (B : Mat n)).2) = χ (B : Mat n) := by
    apply Prod.ext
    · exact (constraint_eq A B).symm.trans (hfst (B : Mat n)).symm
    · exact e.apply_symm_apply _
  let c : OpenPartialHomeomorph (Matrix.orthogonalGroup (Fin n) ℝ) (Skew n) :=
    { toFun := fun B => e.symm (χ (B : Mat n)).2
      invFun := inv
      source := U
      target := V
      map_source' := by
        intro B hB
        change slice (e.symm (χ (B : Mat n)).2) ∈ χ.target
        rw [hpair]
        exact χ.map_source hB
      map_target' := by
        intro K hK
        change (inv K : Mat n) ∈ χ.source
        rw [hinv K hK]
        exact χ.map_target hK
      left_inv' := by
        intro B hB
        apply Subtype.ext
        have hv : e.symm (χ (B : Mat n)).2 ∈ V := by
          change slice (e.symm (χ (B : Mat n)).2) ∈ χ.target
          rw [hpair]
          exact χ.map_source hB
        rw [hinv _ hv, hpair]
        exact χ.left_inv hB
      right_inv' := by
        intro K hK
        rw [hinv K hK, χ.right_inv hK]
        exact e.symm_apply_apply K
      open_source := χ.open_source.preimage continuous_subtype_val
      open_target := χ.open_target.preimage hs
      continuousOn_toFun := e.symm.continuous.comp_continuousOn
        ((χ.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).snd)
      continuousOn_invFun := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        apply Continuous.subtype_mk
        have hc : ContinuousOn (fun K => χ.symm (slice K)) V :=
          χ.continuousOn_symm.comp hs.continuousOn (fun _ h => h)
        have hc' := continuousOn_iff_continuous_domRestrict.mp hc
        exact hc'.congr (fun K => (hinv K.val K.property).symm) }
  refine ⟨c, rfl, rfl, (fun _ => rfl), ?_, hA, ?_⟩
  · intro K hK
    exact hinv K hK
  · change e.symm (χ (A : Mat n)).2 = 0
    rw [hχA]
    exact e.symm.map_zero

/-- Every actual orthogonal point admits a chart carried together with the
analytic ambient chart and the formulas that define it. -/
theorem exists_analytic_chart_data {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ (χ : OpenPartialHomeomorph (Mat n) (Sym n × (derivative (A : Mat n)).ker))
      (c : OpenPartialHomeomorph (Matrix.orthogonalGroup (Fin n) ℝ) (Skew n)),
      (∀ B, (χ B).1 = symmetricConstraint B) ∧
      χ (A : Mat n) = (symmetricConstraint (A : Mat n), 0) ∧
      c.source = {B : Matrix.orthogonalGroup (Fin n) ℝ | (B : Mat n) ∈ χ.source} ∧
      c.target = {K | (symmetricConstraint (A : Mat n),
        skewKernelContinuousEquiv (A : Mat n) A.property K) ∈ χ.target} ∧
      (∀ B, c B = (skewKernelContinuousEquiv (A : Mat n) A.property).symm
        (χ (B : Mat n)).2) ∧
      (∀ K ∈ c.target, (c.symm K : Mat n) = χ.symm
        (symmetricConstraint (A : Mat n),
          skewKernelContinuousEquiv (A : Mat n) A.property K)) ∧
      A ∈ c.source ∧ c A = 0 ∧
      ContDiff ℝ ω (χ : Mat n → Sym n × (derivative (A : Mat n)).ker) ∧
      ContDiffOn ℝ ω χ.symm χ.target := by
  obtain ⟨χ, hfst, hpoint, hsource, hf, hi⟩ :=
    exists_analytic_ambient_chart (A : Mat n) A.property
  obtain ⟨c, hcsource, hctarget, hcforward, hcinverse, hcA, hc0⟩ :=
    exists_local_chart_of_ambient A χ hfst hpoint hsource
  exact ⟨χ, c, hfst, hpoint, hcsource, hctarget, hcforward, hcinverse, hcA, hc0, hf, hi⟩

/-- The actual overlap map agrees with the ambient fixed-skew formula on the
whole target of its first chart. This explicitly binds the supplied charts. -/
theorem chart_transition_eq {n : ℕ}
    (A B : Matrix.orthogonalGroup (Fin n) ℝ)
    (χA : OpenPartialHomeomorph (Mat n) (Sym n × (derivative (A : Mat n)).ker))
    (χB : OpenPartialHomeomorph (Mat n) (Sym n × (derivative (B : Mat n)).ker))
    (cA cB : OpenPartialHomeomorph (Matrix.orthogonalGroup (Fin n) ℝ) (Skew n))
    (hforwardB : ∀ C, cB C = (skewKernelContinuousEquiv (B : Mat n) B.property).symm
      (χB (C : Mat n)).2)
    (hinverseA : ∀ K ∈ cA.target, (cA.symm K : Mat n) = χA.symm
      (symmetricConstraint (A : Mat n),
        skewKernelContinuousEquiv (A : Mat n) A.property K))
    (K : Skew n) (hK : K ∈ cA.target) :
    (cA.symm.trans cB) K =
      (skewKernelContinuousEquiv (B : Mat n) B.property).symm
        (χB (χA.symm (symmetricConstraint (A : Mat n),
          skewKernelContinuousEquiv (A : Mat n) A.property K))).2 := by
  change cB (cA.symm K) = _
  rw [hforwardB, hinverseA K hK]

/-- The actual chart transition is smooth on its actual overlap source. The
hypotheses retain the ambient/subtype formulas of those very charts. -/
theorem contDiffOn_chart_transition {n : ℕ}
    (A B : Matrix.orthogonalGroup (Fin n) ℝ)
    (χA : OpenPartialHomeomorph (Mat n) (Sym n × (derivative (A : Mat n)).ker))
    (χB : OpenPartialHomeomorph (Mat n) (Sym n × (derivative (B : Mat n)).ker))
    (cA cB : OpenPartialHomeomorph (Matrix.orthogonalGroup (Fin n) ℝ) (Skew n))
    (htargetA : cA.target = {K | (symmetricConstraint (A : Mat n),
      skewKernelContinuousEquiv (A : Mat n) A.property K) ∈ χA.target})
    (hforwardB : ∀ C, cB C = (skewKernelContinuousEquiv (B : Mat n) B.property).symm
      (χB (C : Mat n)).2)
    (hinverseA : ∀ K ∈ cA.target, (cA.symm K : Mat n) = χA.symm
      (symmetricConstraint (A : Mat n),
        skewKernelContinuousEquiv (A : Mat n) A.property K))
    (hA : ContDiffOn ℝ ∞ χA.symm χA.target)
    (hB : ContDiff ℝ ∞ (χB : Mat n → Sym n × (derivative (B : Mat n)).ker)) :
    ContDiffOn ℝ ∞ (cA.symm.trans cB : Skew n → Skew n)
      (cA.symm.trans cB).source := by
  have hsmooth := contDiffOn_fixedSkew_transition A B χA χB hA hB
  have hsub : (cA.symm.trans cB).source ⊆
      {K | (symmetricConstraint (A : Mat n),
        skewKernelContinuousEquiv (A : Mat n) A.property K) ∈ χA.target} := by
    intro K hK
    have ht : K ∈ cA.target := hK.1
    rwa [htargetA] at ht
  apply (hsmooth.mono hsub).congr
  intro K hK
  exact chart_transition_eq A B χA χB cA cB hforwardB hinverseA K hK.1

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalChartSlicing
