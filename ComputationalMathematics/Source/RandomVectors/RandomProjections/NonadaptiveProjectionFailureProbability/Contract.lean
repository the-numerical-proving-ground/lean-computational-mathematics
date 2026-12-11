import ComputationalMathematics.Source.RandomVectors.RandomProjections.NonadaptiveProjectionFailureProbability.Signature
import ComputationalMathematics.Source.RandomVectors.RandomProjections.NonadaptiveProjectionOperatorLaw.Contract

/-! # Proof of the failure probability bound for nonadaptive projections

The event that all pairwise distances are preserved is a finite intersection of measurable
sets, because the random operator is measurable and evaluation and norm are continuous. The
failure event is its complement, whose probability is one minus the success probability.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract.NonadaptiveProjectionFailureProbability

open NonadaptiveProjectionOperatorLaw
open NumStability.HDP.RealSubspace
attribute [local instance] grassmannMeasurableSpace operatorMeasurableSpace

private theorem measurable_good {n m : ℕ} (X : Finset (Ambient n)) (ε : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {E : Ω → Grassmannian n m}
    (hQ : Measurable (fun ω => reductionMap n m (E ω))) :
    MeasurableSet {ω | Good n m X ε (E ω)} := by
  let : BorelSpace (Operator n) := ⟨rfl⟩
  have hEval (x : Ambient n) : Measurable (fun ω => reductionMap n m (E ω) x) :=
    (ContinuousLinearMap.apply ℝ (Ambient n) x).continuous.measurable.comp hQ
  simp only [Good, Set.ofPred_forall]
  apply X.measurableSet_biInter
  intro x hx
  apply X.measurableSet_biInter
  intro y hy
  have hNorm := ((hEval x).sub (hEval y)).norm
  exact (measurableSet_le measurable_const hNorm).inter (measurableSet_le hNorm measurable_const)

theorem contract : Statement.{u} := by
  obtain ⟨C, c, hC, hc, h⟩ := NonadaptiveProjectionOperatorLaw.contract.{u}
  refine ⟨C, c, hC, hc, ?_⟩
  intro n m hm hmn
  obtain ⟨μQ, hμ, hprob, hred, hJL⟩ := h n m hm hmn
  refine ⟨μQ, hμ, hprob, hred, ?_⟩
  intro Ω _ P _ E hE hmap
  obtain ⟨hQ, hQlaw, hdist⟩ := hJL Ω P E hE ⟨hE.aemeasurable, hmap⟩
  refine ⟨hQ, hQlaw.map_eq, ?_⟩
  intro N hN X hX ε hε hdim
  have hGood := measurable_good X ε hQ
  have hold := hdist N hN X hX ε hε hdim
  refine ⟨hGood.compl, ?_⟩
  change P {ω | Good n m X ε (E ω)}ᶜ ≤ _
  have hfail := measureReal_compl (μ := P) hGood
  rw [probReal_univ] at hfail
  have hbound : P.real {ω | Good n m X ε (E ω)}ᶜ ≤ 2 * Real.exp (-(c * ε ^ 2 * (m : ℝ))) := by
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hbound

end NumStability.HDP.Contract.NonadaptiveProjectionFailureProbability
