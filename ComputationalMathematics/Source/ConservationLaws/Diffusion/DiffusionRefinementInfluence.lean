/- SPDX-License-Identifier: MIT -/
import ComputationalMathematics.Source.ConservationLaws.Diffusion.DiffusionRefinementObservations
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.PositiveThreePointInfluence
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.EssentialIntervalLocality
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.CellAveragePositivity
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.ExpandingGridDomains
import Mathlib.Tactic

/-!
# Influence of explicit diffusion steps

Positive stencil weights give responses to localized data; locality bounds the numerical dependence domains.
-/

open Set Metric Filter
open scoped Topology
namespace NumStability

/-- The actual conservative flux update, with its spatially varying weights. -/
theorem diffusionStep_eq_weighted (dt h : ℝ) (a : ℤ → ℝ) (hh : 0 < h) :
    explicitDiffusionStep dt h a =
      weightedThreePointStep (fun i => dt / h ^ 2 * a i)
        (fun i => 1 - dt / h ^ 2 * (a i + a (i + 1)))
        (fun i => dt / h ^ 2 * a (i + 1)) := by
  funext u i
  rw [explicitDiffusionStep_eq_weighted_difference dt h a u i hh]
  dsimp [weightedThreePointStep]
  ring

theorem diffusionIterate_zero (dt h : ℝ) (a : ℤ → ℝ) (hh : 0 < h) (n : ℕ) :
    (explicitDiffusionStep dt h a)^[n] (fun _ => 0) = (fun _ => 0) := by
  rw [diffusionStep_eq_weighted dt h a hh, ← centeredStencilEvolution_const]
  exact weightedThreePointEvolution_zero _ _ _ n

/-- Strict positive path response of the actual update, without a uniform lower
bound on its face coefficients. -/
theorem diffusionIterate_pos
    (dt h : ℝ) (a : ℤ → ℝ) (hdt : 0 < dt) (hh : 0 < h)
    (ha : ∀ i, 0 < a i)
    (hc : ∀ i, 0 < 1 - dt / h ^ 2 * (a i + a (i + 1)))
    (u : ℤ → ℝ) (hu : ∀ i, 0 ≤ u i) (j : ℤ) (hj : 0 < u j)
    (n : ℕ) (hjn : j ∈ Icc (-(n : ℤ)) (n : ℤ)) :
    0 < ((explicitDiffusionStep dt h a)^[n] u) 0 := by
  rw [diffusionStep_eq_weighted dt h a hh, ← centeredStencilEvolution_const]
  apply weightedThreePointEvolution_pos_of_mem_interval _ _ _
    (fun i => mul_pos (div_pos hdt (sq_pos_of_pos hh)) (ha i)) hc
    (fun i => mul_pos (div_pos hdt (sq_pos_of_pos hh)) (ha (i + 1))) u hu j hj n 0
  simpa using hjn

/-- Bounded continuous, nonnegative localized data, with exact unit value. -/
theorem diffusionRefinement_localProfile (x ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, diffusionRefinementData f ∧
      (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ (∀ y, y ∉ ball x ε → f y = 0) := by
  let bump : ContDiffBump x := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨bump, ⟨(bump.contDiff (n := 1)).continuous, ⟨1, ?_⟩⟩,
    (fun y => bump.nonneg), ?_, ?_⟩
  · intro y
    rw [abs_of_nonneg bump.nonneg]
    exact bump.le_one
  · exact bump.one_of_mem_closedBall (mem_closedBall_self bump.rIn_pos.le)
  · intro y hy
    apply Function.notMem_support.mp
    simpa only [bump.support_eq, bump] using hy

theorem diffusion_gridSite_pointEssential
    (X dt h : ℝ) (a : ℤ → ℝ) (hdt : 0 < dt) (hh : 0 < h)
    (ha : ∀ i, 0 < a i)
    (hc : ∀ i, 0 < 1 - dt / h ^ 2 * (a i + a (i + 1)))
    (n : ℕ) (j : ℤ) (hjn : j ∈ Icc (-(n : ℤ)) (n : ℤ)) :
    diffusionRefinementSite X h j ∈
      diffusionPointNumericalDomain X dt h a n := by
  intro ε hε
  obtain ⟨f, hf, hnonneg, hone, hout⟩ := diffusionRefinement_localProfile
    (diffusionRefinementSite X h j) ε hε
  refine ⟨(fun _ => 0), f, ⟨continuous_const, ⟨0, by simp⟩⟩, hf, ?_, ?_⟩
  · intro y hy
    exact (hout y hy).symm
  · have hp := diffusionIterate_pos dt h a hdt hh ha hc
      (diffusionPointInitial X h f) (fun i => hnonneg _) j
      (by simpa only [diffusionPointInitial, hone] using zero_lt_one) n hjn
    have hz : diffusionPointInitial X h (fun _ => 0) = (fun _ => 0) := rfl
    simpa only [diffusionPointObservation, hz,
      diffusionIterate_zero dt h a hh n, Pi.zero_apply] using ne_of_lt hp

theorem diffusion_gridSite_cellEssential
    (X dt h : ℝ) (a : ℤ → ℝ) (hdt : 0 < dt) (hh : 0 < h)
    (ha : ∀ i, 0 < a i)
    (hc : ∀ i, 0 < 1 - dt / h ^ 2 * (a i + a (i + 1)))
    (n : ℕ) (j : ℤ) (hjn : j ∈ Icc (-(n : ℤ)) (n : ℤ)) :
    diffusionRefinementSite X h j ∈
      diffusionCellAverageNumericalDomain X dt h a n := by
  intro ε hε
  obtain ⟨f, hf, hnonneg, hone, hout⟩ := diffusionRefinement_localProfile
    (diffusionRefinementSite X h j) ε hε
  refine ⟨(fun _ => 0), f, ⟨continuous_const, ⟨0, by simp⟩⟩, hf, ?_, ?_⟩
  · intro y hy
    exact (hout y hy).symm
  · have hn : ∀ i, 0 ≤ diffusionCellAverageInitial X h f i := by
      intro i
      apply oneDimensionalCellAverage_nonneg _ _ _ (by linarith)
      exact fun y _ => hnonneg y
    have hj : 0 < diffusionCellAverageInitial X h f j := by
      apply oneDimensionalCellAverage_pos_of_continuous_of_pos _ _ _
        (diffusionRefinementSite X h j) (by linarith) hf.1.continuousOn
        (fun y _ => hnonneg y) (by constructor <;> linarith)
      rw [hone]; norm_num
    have hp := diffusionIterate_pos dt h a hdt hh ha hc
      (diffusionCellAverageInitial X h f) hn j hj n hjn
    have hz : diffusionCellAverageInitial X h (fun _ => 0) = (fun _ => 0) := by
      funext i
      simp [diffusionCellAverageInitial, oneDimensionalCellAverage]
    simpa only [diffusionCellAverageObservation, hz,
      diffusionIterate_zero dt h a hh n, Pi.zero_apply] using ne_of_lt hp

theorem diffusionStep_local (dt h : ℝ) (a : ℤ → ℝ) (hh : 0 < h)
    (u v : ℤ → ℝ) (i : ℤ)
    (heq : ∀ j ∈ Icc (i - (1 : ℤ)) (i + (1 : ℤ)), u j = v j) :
    explicitDiffusionStep dt h a u i = explicitDiffusionStep dt h a v i := by
  rw [explicitDiffusionStep_eq_weighted_difference dt h a u i hh, explicitDiffusionStep_eq_weighted_difference dt h a v i hh,
    heq (i - 1) (by constructor <;> omega), heq i (by constructor <;> omega),
    heq (i + 1) (by constructor <;> omega)]

theorem diffusionPointDomain_subset (X dt h : ℝ) (a : ℤ → ℝ)
    (hh : 0 < h) (n : ℕ) :
    diffusionPointNumericalDomain X dt h a n ⊆
      Icc (X - (n : ℝ) * h) (X + (n : ℝ) * h) := by
  apply essentialPointOnClass_subset_interval _ _ _ _
  intro f g _ _ heq
  apply iterate_eq_of_centeredStencil_locality _ 1
    (diffusionStep_local dt h a hh) _ _ n 0
  intro j hj
  apply heq
  simp only [Nat.cast_one, mul_one, zero_sub, zero_add, mem_Icc] at hj
  have hl : -(n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have hr : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.2
  change X + (j : ℝ) * h ∈ _
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl hh.le,
    mul_le_mul_of_nonneg_right hr hh.le]

theorem diffusionCellDomain_subset (X dt h : ℝ) (a : ℤ → ℝ)
    (hh : 0 < h) (n : ℕ) :
    diffusionCellAverageNumericalDomain X dt h a n ⊆
      Icc (X - ((n : ℝ) * h + h / 2)) (X + ((n : ℝ) * h + h / 2)) := by
  apply essentialPointOnClass_subset_interval _ _ _ _
  intro f g _ _ heq
  apply iterate_eq_of_centeredStencil_locality _ 1
    (diffusionStep_local dt h a hh) _ _ n 0
  intro j hj
  simp only [Nat.cast_one, mul_one, zero_sub, zero_add, mem_Icc] at hj
  have hl : -(n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have hr : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.2
  unfold diffusionCellAverageInitial oneDimensionalCellAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (by linarith : diffusionRefinementSite X h j - h / 2 ≤
    diffusionRefinementSite X h j + h / 2)] at hy
  apply heq
  dsimp [diffusionRefinementSite] at hy
  constructor <;> nlinarith [hy.1, hy.2, mul_le_mul_of_nonneg_right hl hh.le,
    mul_le_mul_of_nonneg_right hr hh.le]

end NumStability
