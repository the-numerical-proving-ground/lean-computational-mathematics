import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianLineCanonicalProfile.Signature
import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianLineAntipodalQuotient.Contract
import ComputationalMathematics.HDP.Metric.Sphere.PolarizationLaw

/-!
# Lines in `ℝⁿ` as the sphere modulo antipodes, on the canonical probability spaces: proof

The statement is equivalent to `GrassmannianLineAntipodalQuotient.Statement`, in which the
concentration bounds are required for every random variable with the canonical law. A bound
on the canonical space transfers to every such random variable; conversely, the bound on the
canonical space is the case of the identity variable, lifted to the required universe.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NumStability.HDP.Contract.GrassmannianLineCanonicalProfile

open NumStability.HDP.RealSubspace
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- The projection metric on the Grassmannian of lines. -/
local instance (n : ℕ) : MetricSpace (Grassmannian n 1) :=
  ProjectionMetric.grassmannMetric n 1

/-- The Borel σ-algebra of the projection metric on the Grassmannian of lines. -/
local instance (n : ℕ) : MeasurableSpace (Grassmannian n 1) :=
  grassmannBorel n 1

/-- The projection metric generates the σ-algebra of the Grassmannian of lines. -/
local instance (n : ℕ) : BorelSpace (Grassmannian n 1) :=
  ⟨(ProjectionMetric.grassmannMetric_borel n 1).symm⟩

theorem lineOf_eq (n : ℕ) : lineOf n = RankOneProjective.toLine n := by
  funext v
  exact Subtype.ext (RankOneProjective.toLine_val_eq_span n v).symm

private theorem opposite_eq (n : ℕ) :
    (opposite : UnitSphere n → UnitSphere n) = RankOneProjective.antipode := rfl

private theorem transport_centered {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (μ : Measure α) (P : Measure Ω) {X : Ω → α} (hX : Measurable X)
    (hLaw : HasLaw X μ P) {f : α → ℝ} (hf : Measurable f) {b : ℝ≥0∞}
    (h : Integrable f μ ∧ PsiTwoNorm μ (fun x => f x - ∫ y, f y ∂μ) ≤ b) :
    Integrable (fun ω => f (X ω)) P ∧
      PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤ b := by
  refine ⟨(hLaw.measurePreserving hX).integrable_comp_of_integrable h.1, ?_⟩
  have hmean : (∫ z, f (X z) ∂P) = ∫ y, f y ∂μ :=
    hLaw.integral_comp hf.aestronglyMeasurable
  rw [hmean]
  exact (psiTwoNorm_comp_hasLaw hX hLaw (hf.sub measurable_const)).le.trans h.2

/-- A bound on the canonical probability space of `G(n,1)` gives the same bound for every
random line with the canonical law. -/
theorem grassmannProfile_allRealizations (C : ℝ) (h : GrassmannProfile C) :
    GrassmannianLineAntipodalQuotient.GrassmannProfile.{u} C := by
  intro n hn Ω _ P _ X hX hLaw F hF
  exact transport_centered _ _ hX hLaw
    (lipschitzWith_sInf_nonnegativeAdmissible F hF).continuous.measurable
    (h n hn F hF)

/-- A bound for even functions on the sphere with its uniform law gives the same bound for
every random point with the uniform law. -/
theorem evenSphereProfile_allRealizations (C : ℝ) (h : EvenSphereProfile C) :
    GrassmannianLineAntipodalQuotient.EvenSphereProfile.{u} C := by
  intro n hn Ω _ P _ X hX hLaw f hf heven
  exact transport_centered _ _ hX hLaw
    (lipschitzWith_sInf_nonnegativeAdmissible f hf).continuous.measurable
    (h n hn f hf (by simpa only [opposite_eq n] using heven))

private theorem hasLaw_down_lifted {α : Type} [MeasurableSpace α] (μ : Measure α) :
    HasLaw (ULift.down : ULift.{u} α → α) μ (μ.map ULift.up) := by
  refine ⟨measurable_down.aemeasurable, ?_⟩
  rw [Measure.map_map measurable_down measurable_up]
  exact Measure.map_id

/-- A bound for all random lines with the canonical law, on probability spaces in any fixed
universe, gives the bound on the canonical space of `G(n,1)`. -/
theorem grassmannProfile_of_allRealizations (C : ℝ)
    (h : GrassmannianLineAntipodalQuotient.GrassmannProfile.{u} C) : GrassmannProfile C := by
  intro n hn F hF
  let μ := CanonicalLaw.intrinsicLaw n 1 (Nat.succ_le_of_lt hn)
  let P := μ.map (ULift.up : Grassmannian n 1 → ULift.{u} (Grassmannian n 1))
  let : IsProbabilityMeasure P := inferInstance
  have hLift := h n hn (ULift.{u} (Grassmannian n 1)) P ULift.down measurable_down
    (hasLaw_down_lifted μ) F hF
  have hFMeas := (lipschitzWith_sInf_nonnegativeAdmissible F hF).continuous.measurable
  exact transport_centered P μ measurable_up
    ⟨measurable_up.aemeasurable, rfl⟩ (hFMeas.comp measurable_down) hLift

/-- A bound for even functions of all uniform random points of the sphere, on probability
spaces in any fixed universe, gives the bound on the sphere itself. -/
theorem evenSphereProfile_of_allRealizations (C : ℝ)
    (h : GrassmannianLineAntipodalQuotient.EvenSphereProfile.{u} C) : EvenSphereProfile C := by
  intro n hn f hf heven
  let μ := NumStability.HDP.Metric.Sphere.unitArea n
  let : IsProbabilityMeasure μ := NumStability.HDP.Metric.Sphere.CanonicalLaw.unitArea_probability hn
  let P := μ.map (ULift.up : UnitSphere n → ULift.{u} (UnitSphere n))
  let : IsProbabilityMeasure P := inferInstance
  have hLift := h n hn (ULift.{u} (UnitSphere n)) P ULift.down measurable_down
    (hasLaw_down_lifted μ) f hf (by simpa only [opposite_eq n] using heven)
  have hfMeas := (lipschitzWith_sInf_nonnegativeAdmissible f hf).continuous.measurable
  exact transport_centered P μ measurable_up
    ⟨measurable_up.aemeasurable, rfl⟩ (hfMeas.comp measurable_down) hLift

theorem contract : Statement := by
  obtain ⟨hGeometry, hProfile⟩ := GrassmannianLineAntipodalQuotient.contract.{0}
  refine ⟨?_, ?_, fun C hC h =>
    evenSphereProfile_of_allRealizations.{0} (2*C)
      (hProfile C hC (grassmannProfile_allRealizations.{0} C h))⟩
  · intro n hn
    obtain ⟨hSpan, hOnto, hFibers, hMeas, hPush, hEven, hPull, hDesc, hPO, hDO⟩ := hGeometry n hn
    have hSurj : Function.Surjective (lineOf n) := by simpa only [lineOf_eq n] using hOnto
    refine ⟨fun _ => rfl, hSurj,
      ⟨Setoid.quotientKerEquivOfSurjective (lineOf n) hSurj, fun _ => rfl⟩, ?_⟩
    simpa only [lineOf_eq n, opposite_eq n] using
      And.intro hFibers (And.intro hMeas (And.intro hPush
        (And.intro hEven (And.intro hPull (And.intro hDesc (And.intro hPO hDO))))))
  · intro E F
    exact Subtype.ext ((CanonicalLaw.rank_full_eq_top 1 E).trans
      (CanonicalLaw.rank_full_eq_top 1 F).symm)

/-- The formulation on canonical probability spaces implies the formulation for arbitrary
random variables, in any universe. -/
theorem allRealizations_of_canonical (h : Statement) :
    GrassmannianLineAntipodalQuotient.Statement.{u} := by
  obtain ⟨hGeometry, _, hProfile⟩ := h
  refine ⟨?_, fun C hC h =>
    evenSphereProfile_allRealizations (2*C)
      (hProfile C hC (grassmannProfile_of_allRealizations C h))⟩
  intro n hn
  obtain ⟨hSpan, hOnto, _, hFibers, hMeas, hPush, hEven, hPull, hDesc, hPO, hDO⟩ := hGeometry n hn
  simpa only [lineOf_eq n, opposite_eq n] using
    And.intro hSpan (And.intro hOnto (And.intro hFibers (And.intro hMeas (And.intro hPush
      (And.intro hEven (And.intro hPull (And.intro hDesc (And.intro hPO hDO))))))))

end NumStability.HDP.Contract.GrassmannianLineCanonicalProfile
