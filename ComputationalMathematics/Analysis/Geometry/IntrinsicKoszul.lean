import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Linarith

/-!
# Intrinsic Koszul identity and local uniqueness

The field index need not be a vector space, nor a family
of globally defined fields. The actual point values, actual brackets and
directional derivatives of metric pairings enter explicitly. Metric
compatibility and torsion give the Koszul identity; strict positivity and
pointwise evaluation probes then force equality. No norm or inner product
structure is installed to state this algebraic local uniqueness argument.
The actual chartwise operators must still discharge these hypotheses.
-/
noncomputable section
set_option autoImplicit false
namespace NumStability.Analysis.Geometry.IntrinsicKoszul

variable {S V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Intrinsic Koszul expression at one point, with explicit actual point
values, bracket values and scalar metric-pairing derivatives. -/
def koszulExpression (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : S → V)
    (bracket : S → S → V) (directionalPairing : S → S → S → ℝ)
    (s t u : S) : ℝ :=
  directionalPairing s t u + directionalPairing t u s - directionalPairing u s t -
    g (e s) (bracket t u) + g (e t) (bracket u s) + g (e u) (bracket s t)

/-- Pointwise metric compatibility and actual torsion imply the intrinsic
Koszul formula, without a desired formula supplied as a hypothesis. -/
theorem koszul_formula (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v)
    (e : S → V) (C bracket : S → S → V)
    (directionalPairing : S → S → S → ℝ)
    (hmetric : ∀ s t u, directionalPairing s t u =
      g (C s t) (e u) + g (e t) (C s u))
    (htorsion : ∀ s t, C s t - C t s = bracket s t)
    (s t u : S) :
    2 * g (C s t) (e u) = koszulExpression g e bracket directionalPairing s t u := by
  have h1 := hmetric s t u
  have h2 := hmetric t u s
  have h3 := hmetric u s t
  have ht1 := congrArg (fun v => g (e s) v) (htorsion t u)
  have ht2 := congrArg (fun v => g (e t) v) (htorsion u s)
  have ht3 := congrArg (fun v => g (e u) v) (htorsion s t)
  simp only [map_sub] at ht1 ht2 ht3
  rw [hsym (C t u) (e s)] at h2
  rw [hsym (C u s) (e t)] at h3
  rw [hsym (e u) (C s t)] at ht3
  dsimp only [koszulExpression]
  linarith

/-- Equality follows from the same actual Koszul expression and genuine
positive metric, using only pointwise probes for actual output differences. -/
theorem eq_of_same_koszul (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (e : S → V) (C D : S → S → V) (K : S → S → S → ℝ)
    (hC : ∀ s t u, 2 * g (C s t) (e u) = K s t u)
    (hD : ∀ s t u, 2 * g (D s t) (e u) = K s t u)
    (hprobe : ∀ s t, ∃ u, e u = C s t - D s t) : C = D := by
  funext s t
  obtain ⟨u, hu⟩ := hprobe s t
  have h1 := hC s t u
  have h2 := hD s t u
  have hz : g (C s t - D s t) (C s t - D s t) = 0 := by
    calc
      _ = g (C s t - D s t) (e u) := by rw [hu]
      _ = g (C s t) (e u) - g (D s t) (e u) := by
        exact congrArg (fun ℓ : V →ₗ[ℝ] ℝ => ℓ (e u)) (g.map_sub (C s t) (D s t))
      _ = 0 := by linarith
  apply sub_eq_zero.mp
  by_contra hne
  have hp := hpos (C s t - D s t) hne
  linarith

/-- Local metric-compatible torsion-free operations agree whenever their
local field family probes the actual output differences. No global frame or
global extension theorem is presumed. -/
theorem eq_of_metric_compatible_torsion (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v) (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (e : S → V) (C D bracket : S → S → V)
    (directionalPairing : S → S → S → ℝ)
    (hCmetric : ∀ s t u, directionalPairing s t u =
      g (C s t) (e u) + g (e t) (C s u))
    (hDmetric : ∀ s t u, directionalPairing s t u =
      g (D s t) (e u) + g (e t) (D s u))
    (hCtorsion : ∀ s t, C s t - C t s = bracket s t)
    (hDtorsion : ∀ s t, D s t - D t s = bracket s t)
    (hprobe : ∀ s t, ∃ u, e u = C s t - D s t) : C = D :=
  eq_of_same_koszul g hpos e C D (koszulExpression g e bracket directionalPairing)
    (koszul_formula g hsym e C bracket directionalPairing hCmetric hCtorsion)
    (koszul_formula g hsym e D bracket directionalPairing hDmetric hDtorsion) hprobe

end NumStability.Analysis.Geometry.IntrinsicKoszul
