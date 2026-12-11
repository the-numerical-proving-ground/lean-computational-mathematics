import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.Sequences

/-!
# Jensen's inequality on a possibly nonclosed domain

A continuous concave function satisfies Bochner Jensen whenever its integrable
argument and actual mean belong to the domain and the scalar composite is
integrable. The proof integrates into the closure of the hypograph and uses continuity only
within the original domain at the mean.
-/
open Set Filter MeasureTheory
open scoped Topology
namespace NumStability

section GeneralJensen

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Continuity on the actual domain identifies the hypograph closure at a
point whose first coordinate remains in that domain. -/
theorem le_of_mem_closure_hypograph {s : Set E} {g : E → ℝ}
    (hgc : ContinuousOn g s) {z : E × ℝ}
    (hz : z ∈ closure {p : E × ℝ | p.1 ∈ s ∧ p.2 ≤ g p.1})
    (hzs : z.1 ∈ s) : z.2 ≤ g z.1 := by
  rcases mem_closure_iff_seq_limit.mp hz with ⟨u, hu, hlim⟩
  have hfst : Tendsto (fun n => (u n).1) atTop (𝓝 z.1) :=
    (continuous_fst.tendsto z).comp hlim
  have hsnd : Tendsto (fun n => (u n).2) atTop (𝓝 z.2) :=
    (continuous_snd.tendsto z).comp hlim
  have hwithin : Tendsto (fun n => (u n).1) atTop (𝓝[s] z.1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hfst
      (Eventually.of_forall fun n => (hu n).1)
  have hg : Tendsto (fun n => g (u n).1) atTop (𝓝 (g z.1)) :=
    Filter.Tendsto.comp (hgc z.1 hzs) hwithin
  exact le_of_tendsto_of_tendsto hsnd hg (Eventually.of_forall fun n => (hu n).2)

/-- Bochner Jensen on a possibly nonclosed convex domain. Expected-domain
membership is a separate mathematical hypothesis, not a Jensen assumption. -/
theorem concaveOn_le_map_integral_of_integral_mem {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set E} {g : E → ℝ} {Y : Ω → E}
    (hg : ConcaveOn ℝ s g) (hgc : ContinuousOn g s)
    (hYs : ∀ᵐ ω ∂μ, Y ω ∈ s) (hYi : Integrable Y μ)
    (hgi : Integrable (fun ω => g (Y ω)) μ)
    (hmean : (∫ ω, Y ω ∂μ) ∈ s) :
    (∫ ω, g (Y ω) ∂μ) ≤ g (∫ ω, Y ω ∂μ) := by
  let T : Set (E × ℝ) := {p | p.1 ∈ s ∧ p.2 ≤ g p.1}
  have hT : Convex ℝ T := hg.convex_hypograph
  have hpair : ∀ᵐ ω ∂μ, (Y ω, g (Y ω)) ∈ closure T := by
    filter_upwards [hYs] with ω hω
    exact subset_closure ⟨hω, le_rfl⟩
  have hmeanPair := hT.closure.integral_mem isClosed_closure hpair (hYi.prodMk hgi)
  rw [integral_pair hYi hgi] at hmeanPair
  exact le_of_mem_closure_hypograph hgc hmeanPair hmean

end GeneralJensen

end NumStability
