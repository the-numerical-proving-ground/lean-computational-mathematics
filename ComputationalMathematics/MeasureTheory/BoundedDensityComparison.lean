import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measure and integral comparisons for bounded densities

Almost-everywhere upper density bounds give measure domination by a scalar
multiple of the original measure. The product-density identity gives a
two-copy integral comparison with the square of the upper bound. A lower
density bound gives the complementary energy comparison; weighted
integrability follows from upper domination.

These results use the actual withDensity measures and product measures.
Measurability is required for the product-density identity; nonnegativity
and integrability hypotheses for the compared integrands are explicit.
-/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped ENNReal
namespace NumStability.MeasureTheory.BoundedDensityComparison

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- A genuine a.e. scalar density bound gives the actual measure domination. -/
theorem withDensity_ofReal_le (ρ : X → ℝ) (D : ℝ) (_hD : 0 ≤ D)
    (hbound : ∀ᵐ x ∂ν, ρ x ≤ D) :
    ν.withDensity (fun x => ENNReal.ofReal (ρ x)) ≤ ENNReal.ofReal D • ν := by
  have h := withDensity_mono (μ := ν)
    (hbound.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
  exact h.trans_eq (withDensity_const (ENNReal.ofReal D))

/-- Actual product-density transport and domination give the two-copy
oscillation comparison, with the genuine square of the density bound. -/
theorem integral_twoCopies_le [SFinite ν] (ρ : X → ℝ) (hρ : AEMeasurable ρ ν)
    (D : ℝ) (hD : 0 ≤ D) (hbound : ∀ᵐ x ∂ν, ρ x ≤ D)
    (H : X × X → ℝ) (hH : Integrable H (ν.prod ν)) (hnon : ∀ z, 0 ≤ H z) :
    (∫ z, H z ∂(ν.withDensity (fun x => ENNReal.ofReal (ρ x))).prod
      (ν.withDensity (fun x => ENNReal.ofReal (ρ x)))) ≤
        D ^ 2 * ∫ z, H z ∂ν.prod ν := by
  have hfst : ∀ᵐ z ∂ν.prod ν, ρ z.1 ≤ D :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hbound
  have hsnd : ∀ᵐ z ∂ν.prod ν, ρ z.2 ≤ D :=
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hbound
  have hprod : (ν.withDensity (fun x => ENNReal.ofReal (ρ x))).prod
      (ν.withDensity (fun x => ENNReal.ofReal (ρ x))) ≤
      ENNReal.ofReal (D ^ 2) • ν.prod ν := by
    rw [prod_withDensity₀ hρ.ennreal_ofReal hρ.ennreal_ofReal]
    have hb : ∀ᵐ z ∂ν.prod ν,
        ENNReal.ofReal (ρ z.1) * ENNReal.ofReal (ρ z.2) ≤ ENNReal.ofReal (D ^ 2) := by
      filter_upwards [hfst, hsnd] with z hz₁ hz₂
      calc
        _ ≤ ENNReal.ofReal D * ENNReal.ofReal D :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hz₁) (ENNReal.ofReal_le_ofReal hz₂)
        _ = _ := by rw [← ENNReal.ofReal_mul hD, pow_two]
    exact (withDensity_mono hb).trans_eq (withDensity_const (ENNReal.ofReal (D ^ 2)))
  have h := integral_mono_measure hprod (Eventually.of_forall hnon)
    (hH.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg D), smul_eq_mul] at h
  exact h

/-- A genuine nonnegative lower density bound controls the unweighted energy
by the actual weighted one. Weighted integrability is DERIVED using the upper
bound; no weighted-energy/integration profile is assumed. -/
theorem integral_energy_lower (ρ : X → ℝ) (m D : ℝ) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hlower : ∀ᵐ x ∂ν, m ≤ ρ x) (hupper : ∀ᵐ x ∂ν, ρ x ≤ D)
    (E : X → ℝ) (hE : Integrable E ν) (hnon : ∀ x, 0 ≤ E x) :
    m * ∫ x, E x ∂ν ≤ ∫ x, E x ∂ν.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  have hup := withDensity_ofReal_le ν ρ D hD hupper
  have hi : Integrable E (ν.withDensity (fun x => ENNReal.ofReal (ρ x))) :=
    (hE.smul_measure ENNReal.ofReal_ne_top).mono_measure hup
  have hlo : ENNReal.ofReal m • ν ≤ ν.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
    rw [← withDensity_const]
    exact withDensity_mono (hlower.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
  have h := integral_mono_measure hlo (Eventually.of_forall hnon) hi
  rw [integral_smul_measure, ENNReal.toReal_ofReal hm, smul_eq_mul] at h
  exact h

end NumStability.MeasureTheory.BoundedDensityComparison
