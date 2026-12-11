import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianLineAntipodalQuotient.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.RankOneConcentrationTransfer

/-!
# Lines in `ℝⁿ` as the sphere modulo antipodes, for arbitrary random variables: proof

The geometric facts are those of `NumStability.HDP.RealSubspace.RankOneProjective`. For the
concentration transfer, an even function descends to a function on `G(n,1)` with at most
twice its optimal Lipschitz constant, and the line spanned by a uniform random point of the
sphere has the canonical law, so the assumed bound on `G(n,1)` applies with factor `2`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace NumStability.HDP.Contract.GrassmannianLineAntipodalQuotient
open NumStability.HDP.RealSubspace
open NumStability.HDP.RealSubspace.RankOneProjective
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
/-- The projection metric on the Grassmannian of lines. -/
local instance lineGrassMetric (n : ℕ) : MetricSpace (Grassmannian n 1) := ProjectionMetric.grassmannMetric n 1
/-- The Borel σ-algebra of the projection metric on the Grassmannian of lines. -/
local instance lineGrassMeasurable (n : ℕ) : MeasurableSpace (Grassmannian n 1) := grassmannBorel n 1

private theorem unique_factor_iff_even (n : ℕ) (f : UnitSphere n → ℝ) :
    (∃! F : Grassmannian n 1 → ℝ, ∀ v, F (toLine n v) = f v) ↔
      ∀ v, f (antipode v) = f v := by
  constructor
  · rintro ⟨F, hF, _⟩
    exact (factorsThroughLine_iff_even n f).mp ⟨F, hF⟩
  · intro heven
    obtain ⟨F, hF⟩ := (factorsThroughLine_iff_even n f).mpr heven
    refine ⟨F, hF, ?_⟩
    intro G hG
    funext E
    obtain ⟨v, rfl⟩ := toLine_surjective n E
    exact (hG v).trans (hF v).symm

private theorem pullback_optimal (n : ℕ) (F : Grassmannian n 1 → ℝ)
    (hne : (nonnegativeAdmissible F).Nonempty) :
    (nonnegativeAdmissible (fun v => F (toLine n v))).Nonempty ∧
      sInf (nonnegativeAdmissible (fun v => F (toLine n v))) ≤
        2*sInf (nonnegativeAdmissible F) := by
  let L : ℝ≥0 := ⟨sInf (nonnegativeAdmissible F), sInf_nonnegativeAdmissible_nonneg F hne⟩
  have hF : LipschitzWith L F := lipschitzWith_sInf_nonnegativeAdmissible F hne
  have hPull := lipschitz_pullback_toLine n L F hF
  have hadm : 2*sInf (nonnegativeAdmissible F) ∈
      nonnegativeAdmissible (fun v => F (toLine n v)) :=
    ⟨mul_nonneg (by norm_num) (sInf_nonnegativeAdmissible_nonneg F hne), hPull.dist_le_mul⟩
  exact ⟨⟨2*sInf (nonnegativeAdmissible F), hadm⟩, sInf_nonnegativeAdmissible_le hadm⟩

private theorem full_law_profile_transfer (C : ℝ) (hC : 0 < C)
    (hProfile : GrassmannProfile.{u} C) : EvenSphereProfile.{u} (2*C) := by
  intro n hn Ω _ P _ X hX hLaw f hne heven
  obtain ⟨F, hFactor, hFne, hOpt⟩ := even_descends_optimal n f hne heven
  have hY : Measurable (fun o => toLine n (X o)) := (measurable_toLine n).comp hX
  have hYlaw : HasLaw (fun o => toLine n (X o))
      (CanonicalLaw.intrinsicLaw n 1 (Nat.succ_le_of_lt hn)) P := by
    refine ⟨hY.aemeasurable, ?_⟩
    calc
      P.map (fun o => toLine n (X o)) = (P.map X).map (toLine n) :=
        (Measure.map_map (measurable_toLine n) hX).symm
      _ = _ := by rw [hLaw.map_eq, map_unitArea_toLine_intrinsic n hn]
  have hRaw := hProfile n hn Ω P (fun o => toLine n (X o)) hY hYlaw F hFne
  have hInt : Integrable (fun o => f (X o)) P := by
    simpa only [hFactor] using hRaw.1
  have hBound : PsiTwoNorm P (fun o => f (X o) - ∫ z, f (X z) ∂P) ≤
      ENNReal.ofReal (C*sInf (nonnegativeAdmissible F)/Real.sqrt n) := by
    simpa only [hFactor] using hRaw.2
  refine ⟨hInt, hBound.trans ?_⟩
  apply ENNReal.ofReal_mono
  have h := mul_le_mul_of_nonneg_left hOpt hC.le
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg (n : ℝ))
  nlinarith

theorem contract : Statement.{u} := by
  refine ⟨?_, fun C hC hProfile => full_law_profile_transfer C hC hProfile⟩
  intro n hn
  refine ⟨toLine_val_eq_span n, toLine_surjective n, toLine_eq_iff_antipodal n,
    measurable_toLine n, map_unitArea_toLine_intrinsic n hn, unique_factor_iff_even n,
    ?_, ?_, pullback_optimal n, ?_⟩
  · intro L F hF
    refine ⟨lipschitz_pullback_toLine n L F hF, ?_⟩
    intro v
    rw [toLine_antipode]
  · intro L f hf heven
    exact even_lipschitz_descends n L f hf heven
  · intro f hne heven
    exact even_descends_optimal n f hne heven

end NumStability.HDP.Contract.GrassmannianLineAntipodalQuotient
