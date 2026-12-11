import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Genuine smooth local endpoint extensions of actual C1 ODE arcs

An actual smooth field on an actual open domain supplies
a genuine Picard orbit through the endpoint of a given C1 arc. Actual local
Lipschitz regularity and actual continuity confine both curves to the same
Lipschitz neighborhood. Pinned one-sided Gronwall uniqueness identifies the
Picard orbit with the original arc on a smaller closed half-interval. Thus
the smooth orbit extends genuinely to BOTH sides of the endpoint; an
extension or uniqueness profile is never an assumption. The ODE and C1
hypotheses are ordinary explicit analytic hypotheses for this generic lemma.
The actual geometric application must derive and discharge them. Original
normed-space data stay fixed; no new norm or instance is introduced.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff NNReal
namespace NumStability.Analysis.ODE.EndpointExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

private theorem exists_confined_smooth_orbit
    (F : Z → Z) (S : Set Z) (hS : IsOpen S) (hF : ContDiffOn ℝ ∞ F S)
    (α : ℝ → Z) (t₀ c : ℝ) (hc : 0 < c) (hα : ContinuousAt α t₀) (hαS : α t₀ ∈ S) :
    ∃ (K : ℝ≥0) (T : Set Z) (β : ℝ → Z) (δ : ℝ),
      0 < δ ∧ δ < c ∧ LipschitzOnWith K F T ∧ β t₀ = α t₀ ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), α t ∈ T ∧ β t ∈ T ∧ β t ∈ S) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt β (F (β t)) t) ∧
      ContDiffOn ℝ ∞ β (Icc (t₀ - δ) (t₀ + δ)) := by
  have hF0 : ContDiffAt ℝ 1 F (α t₀) :=
    (hF.contDiffAt (hS.mem_nhds hαS)).of_le (by simp)
  obtain ⟨β, hβ0, ε, hε, hβD⟩ :=
    hF0.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  obtain ⟨K, T, hT, hLip⟩ := hF0.exists_lipschitzOnWith
  have hβc : ContinuousAt β t₀ :=
    (hβD t₀ (by constructor <;> linarith)).continuousAt
  have hαT : ∀ᶠ t in 𝓝 t₀, α t ∈ T := hα.preimage_mem_nhds hT
  have hβT : ∀ᶠ t in 𝓝 t₀, β t ∈ T :=
    hβc.preimage_mem_nhds (by rw [hβ0]; exact hT)
  have hβS : ∀ᶠ t in 𝓝 t₀, β t ∈ S :=
    hβc.preimage_mem_nhds (by rw [hβ0]; exact hS.mem_nhds hαS)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hαT.and (hβT.and hβS))
  let δ : ℝ := min c (min ε η) / 2
  have hm : 0 < min c (min ε η) := lt_min hc (lt_min hε hη)
  have hδ : 0 < δ := half_pos hm
  have hδc : δ < c := by
    have := min_le_left c (min ε η)
    dsimp [δ]
    linarith
  have hδε : δ < ε := by
    have := (min_le_right c (min ε η)).trans (min_le_left ε η)
    dsimp [δ]
    linarith
  have hδη : δ < η := by
    have := (min_le_right c (min ε η)).trans (min_le_right ε η)
    dsimp [δ]
    linarith
  have hnear (t : ℝ) (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) :
      α t ∈ T ∧ β t ∈ T ∧ β t ∈ S := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    apply abs_lt.mpr
    constructor <;> linarith [ht.1, ht.2]
  have hd (t : ℝ) (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) : HasDerivAt β (F (β t)) t :=
    hβD t (by constructor <;> linarith [ht.1, ht.2])
  have htime : ContDiffOn ℝ ∞ (Function.uncurry (fun (_ : ℝ) z => F z))
      (Icc (t₀ - δ) (t₀ + δ) ×ˢ S) :=
    hF.comp contDiffOn_snd (fun _ hz => hz.2)
  have hsmooth : ContDiffOn ℝ ∞ β (Icc (t₀ - δ) (t₀ + δ)) :=
    _root_.ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := (⊤ : ℕ∞)) htime
      (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht => (hnear t ht).2.2)
  exact ⟨K, T, β, δ, hδ, hδc, hLip, hβ0, hnear, hd, hsmooth⟩

/-- A genuine smooth orbit extends an actual C1 ODE arc past its left
endpoint and agrees with it on a nondegenerate closed right half-interval. -/
theorem exists_smooth_extension_at_left_endpoint
    (F : Z → Z) (S : Set Z) (hS : IsOpen S) (hF : ContDiffOn ℝ ∞ F S)
    (α : ℝ → Z) (hα : ContDiff ℝ 1 α) (a b : ℝ) (hab : a < b) (haS : α a ∈ S)
    (hODE : ∀ t ∈ Icc a b, HasDerivAt α (F (α t)) t) :
    ∃ (β : ℝ → Z) (δ : ℝ), 0 < δ ∧ δ < b - a ∧ β a = α a ∧
      (∀ t ∈ Icc (a - δ) (a + δ), β t ∈ S) ∧
      (∀ t ∈ Icc (a - δ) (a + δ), HasDerivAt β (F (β t)) t) ∧
      ContDiffOn ℝ ∞ β (Icc (a - δ) (a + δ)) ∧ EqOn β α (Icc a (a + δ)) := by
  obtain ⟨K, T, β, δ, hδ, hδb, hLip, hβ0, hnear, hd, hsmooth⟩ :=
    exists_confined_smooth_orbit F S hS hF α a (b - a) (sub_pos.mpr hab)
      hα.continuous.continuousAt haS
  have hsub : Icc a (a + δ) ⊆ Icc (a - δ) (a + δ) := fun t ht =>
    ⟨by linarith [ht.1], ht.2⟩
  have heq : EqOn α β (Icc a (a + δ)) :=
    _root_.ODE_solution_unique_of_mem_Icc_right (v := fun (_ : ℝ) z => F z) (s := fun _ => T)
      (fun _ _ => hLip) hα.continuous.continuousOn
      (fun t ht => (hODE t ⟨ht.1, by linarith [ht.2]⟩).hasDerivWithinAt)
      (fun t ht => (hnear t (hsub ⟨ht.1, ht.2.le⟩)).1)
      (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hsub ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt)
      (fun t ht => (hnear t (hsub ⟨ht.1, ht.2.le⟩)).2.1) hβ0.symm
  exact ⟨β, δ, hδ, hδb, hβ0, fun t ht => (hnear t ht).2.2,
    hd, hsmooth, fun _ ht => (heq ht).symm⟩

/-- The corresponding genuine left half-interval agreement at the right
endpoint uses pinned left-sided uniqueness, without reversing a chosen
metric segment or postulating symmetry of its construction. -/
theorem exists_smooth_extension_at_right_endpoint
    (F : Z → Z) (S : Set Z) (hS : IsOpen S) (hF : ContDiffOn ℝ ∞ F S)
    (α : ℝ → Z) (hα : ContDiff ℝ 1 α) (a b : ℝ) (hab : a < b) (hbS : α b ∈ S)
    (hODE : ∀ t ∈ Icc a b, HasDerivAt α (F (α t)) t) :
    ∃ (β : ℝ → Z) (δ : ℝ), 0 < δ ∧ δ < b - a ∧ β b = α b ∧
      (∀ t ∈ Icc (b - δ) (b + δ), β t ∈ S) ∧
      (∀ t ∈ Icc (b - δ) (b + δ), HasDerivAt β (F (β t)) t) ∧
      ContDiffOn ℝ ∞ β (Icc (b - δ) (b + δ)) ∧ EqOn β α (Icc (b - δ) b) := by
  obtain ⟨K, T, β, δ, hδ, hδa, hLip, hβ0, hnear, hd, hsmooth⟩ :=
    exists_confined_smooth_orbit F S hS hF α b (b - a) (sub_pos.mpr hab)
      hα.continuous.continuousAt hbS
  have hsub : Icc (b - δ) b ⊆ Icc (b - δ) (b + δ) := fun t ht =>
    ⟨ht.1, by linarith [ht.2]⟩
  have heq : EqOn α β (Icc (b - δ) b) :=
    _root_.ODE_solution_unique_of_mem_Icc_left (v := fun (_ : ℝ) z => F z) (s := fun _ => T)
      (fun _ _ => hLip) hα.continuous.continuousOn
      (fun t ht => (hODE t ⟨by linarith [ht.1], ht.2⟩).hasDerivWithinAt)
      (fun t ht => (hnear t (hsub ⟨ht.1.le, ht.2⟩)).1)
      (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hsub ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt)
      (fun t ht => (hnear t (hsub ⟨ht.1.le, ht.2⟩)).2.1) hβ0.symm
  exact ⟨β, δ, hδ, hδa, hβ0, fun t ht => (hnear t ht).2.2,
    hd, hsmooth, fun _ ht => (heq ht).symm⟩

end NumStability.Analysis.ODE.EndpointExtension
