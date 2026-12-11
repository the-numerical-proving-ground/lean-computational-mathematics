import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Scalar entropy-dissipation comparison

This scalar calculus theorem proves a scalar implication from genuine
derivatives and a genuine entropy limit. If E'=-I and I'=J≤-cI with c>0, then
E-I/c is monotone. When I≥0, it stays below E, and E→0 bounds its initial
value by zero. Concrete geometric uses must prove all derivative, sign and
limit hypotheses from their actual functions; this theorem supplies no heat,
entropy, curvature, or convergence profile.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace NumStability.Probability.EntropyDissipationComparison

/-- A direct differential comparison; no asymptotic or sign premise for E
is needed to prove this monotonicity. -/
theorem entropy_sub_fisher_div_monotoneOn
    (E I J : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (-I t) t)
    (hI : ∀ t, 0 ≤ t → HasDerivAt I (J t) t)
    (hJ : ∀ t, 0 ≤ t → J t ≤ -c * I t) :
    MonotoneOn (fun t => E t - I t / c) (Ici 0) := by
  let F : ℝ → ℝ := fun t => E t - I t / c
  let F' : ℝ → ℝ := fun t => -I t - J t / c
  have hF (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (F' t) t :=
    (hE t ht).sub ((hI t ht).div_const c)
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F' t := by
    have hdiv : J t / c ≤ -I t := (div_le_iff₀ hc).mpr (by
      simpa only [neg_mul, mul_comm c] using hJ t ht)
    exact sub_nonneg.mpr hdiv
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hF t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hpos t (interior_subset ht))

/-- The entropy bound is derived from true derivatives, actual dissipation
nonnegativity, and the actual entropy limit. No Fisher decay profile is assumed. -/
theorem entropy_le_fisher_div
    (E I J : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (-I t) t)
    (hI : ∀ t, 0 ≤ t → HasDerivAt I (J t) t)
    (hJ : ∀ t, 0 ≤ t → J t ≤ -c * I t)
    (hInonneg : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hlimit : Tendsto E atTop (𝓝 0)) :
    E 0 ≤ I 0 / c := by
  have hmono := entropy_sub_fisher_div_monotoneOn E I J c hc hE hI hJ
  have hbound : ∀ᶠ t in atTop, E 0 - I 0 / c ≤ E t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hmono (show (0 : ℝ) ∈ Ici (0 : ℝ) from by change (0 : ℝ) ≤ 0; exact le_rfl) ht ht).trans
      (sub_le_self (E t) (div_nonneg (hInonneg t ht) hc.le))
  have hz : E 0 - I 0 / c ≤ 0 := ge_of_tendsto hlimit hbound
  exact sub_nonpos.mp hz

end NumStability.Probability.EntropyDissipationComparison
