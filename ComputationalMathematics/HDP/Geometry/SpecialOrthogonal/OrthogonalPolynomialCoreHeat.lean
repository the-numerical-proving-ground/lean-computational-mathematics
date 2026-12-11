import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialDensity
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialHeatCompatibility
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatProperties
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Contractive action on the actual polynomial core

The carrier is the actual polynomial image submodule in C(SO,Real), with its
inherited sup norm. Choosing a finite-degree representative and applying the
actual polynomial exponential defines an output independent of every
representative and degree choice, by proved finite-flow compatibility.

Common-degree lifting proves real linearity, and actual finite sup-norm
contraction gives a bounded linear core action of norm at most one. The output
remains in the polynomial core. Canonical inclusion also gives the same
contractive bounded linear map from the core into continuous functions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold NNReal
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialCoreHeat
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalFrameScalarCalculus
  OrthogonalPolynomialFunctions OrthogonalPolynomialDensity OrthogonalPolynomialHeatCompatibility
  OrthogonalFiniteSmoothHeat OrthogonalFiniteHeatProperties
/-- The Frobenius-norm normed ring structure on real square matrices `Mat n`. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius-norm normed `ℝ`-algebra structure on real square matrices `Mat n`. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The smooth atlas of the special orthogonal group, with charts valued in `Skew n`. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n
local instance polynomialFinite (n d : ℕ) : FiniteDimensional ℝ (polynomialSpace n d) :=
  polynomialSpace_finiteDimensional n d

/-- Exactly the actual dense polynomial submodule of actual continuous functions. -/
abbrev Core (n : ℕ) := (polynomialAlgebra n).toSubmodule

/-- Actual finite-degree smooth polynomial functions include into the same core. -/
theorem continuousInclusion_mem_core {n d : ℕ} (g : polynomialSpace n d) :
    continuousInclusion (polynomialSpace n d) g ∈ Core n := by
  rcases Submodule.mem_map.mp g.property with ⟨p, hp, hpg⟩
  change ∃ p, polynomialContinuousEval n p = continuousInclusion (polynomialSpace n d) g
  refine ⟨p, ?_⟩
  apply ContinuousMap.ext
  intro A
  exact congrArg (fun f : SmoothFunctions n => f A) hpg

/-- Each actual core element has an actual bounded-degree smooth representative. -/
theorem exists_representative {n : ℕ} (f : Core n) :
    ∃ r : (Σ d : ℕ, polynomialSpace n d),
      continuousInclusion (polynomialSpace n r.1) r.2 = f.val := by
  obtain ⟨p, hp⟩ := f.property
  refine ⟨⟨p.totalDegree, ⟨polynomialEval n p, polynomialEval_mem n p⟩⟩, ?_⟩
  exact hp

/-- An ordinary choice of actual polynomial representative, with no flow-law data. -/
def representative {n : ℕ} (f : Core n) : Σ d : ℕ, polynomialSpace n d :=
  Classical.choose (exists_representative f)

theorem representative_spec {n : ℕ} (f : Core n) :
    continuousInclusion (polynomialSpace n (representative f).1) (representative f).2 = f.val :=
  Classical.choose_spec (exists_representative f)

/-- The actual finite flow chosen through the actual representative. -/
def rawFlow {n : ℕ} (t : ℝ≥0) (f : Core n) : C(SpecialOrthogonal n, ℝ) :=
  let r := representative f
  continuousInclusion (polynomialSpace n r.1) (polynomialFlow n r.1 (t : ℝ) r.2)

/-- Proved finite-flow compatibility removes all representative and degree choices. -/
theorem rawFlow_eq_of_representative {n : ℕ} (t : ℝ≥0) (f : Core n)
    (d : ℕ) (g : polynomialSpace n d)
    (hg : continuousInclusion (polynomialSpace n d) g = f.val) :
    rawFlow t f = continuousInclusion (polynomialSpace n d) (polynomialFlow n d (t : ℝ) g) := by
  have heq : (representative f).2.val = g.val := by
    apply ContMDiffMap.ext
    intro A
    exact congrArg (fun q : C(SpecialOrthogonal n, ℝ) => q A)
      ((representative_spec f).trans hg.symm)
  exact continuousInclusion_polynomialFlow_eq n (representative f).1 d
    (representative f).2 g heq (t : ℝ) t.property

/-- The output remains in the actual polynomial core. -/
def coreFlow {n : ℕ} (t : ℝ≥0) (f : Core n) : Core n :=
  ⟨rawFlow t f, continuousInclusion_mem_core
    (polynomialFlow n (representative f).1 (t : ℝ) (representative f).2)⟩

theorem polynomialFlow_add (n d : ℕ) (t : ℝ) (f g : polynomialSpace n d) :
    polynomialFlow n d t (f + g) = polynomialFlow n d t f + polynomialFlow n d t g := by
  simp only [polynomialFlow, exponentialFlow, map_add]

theorem polynomialFlow_smul (n d : ℕ) (t c : ℝ) (f : polynomialSpace n d) :
    polynomialFlow n d t (c • f) = c • polynomialFlow n d t f := by
  simp only [polynomialFlow, exponentialFlow, map_smul]

/-- Common-degree representatives prove actual core additivity. -/
theorem rawFlow_add {n : ℕ} (t : ℝ≥0) (f g : Core n) :
    rawFlow t (f + g) = rawFlow t f + rawFlow t g := by
  let r := representative f
  let s := representative g
  let d := max r.1 s.1
  let ef : polynomialSpace n d := Submodule.inclusion (polynomialSpace_mono (le_max_left _ _)) r.2
  let eg : polynomialSpace n d := Submodule.inclusion (polynomialSpace_mono (le_max_right _ _)) s.2
  have hfe : continuousInclusion (polynomialSpace n d) ef = f.val := representative_spec f
  have hge : continuousInclusion (polynomialSpace n d) eg = g.val := representative_spec g
  have hsum : continuousInclusion (polynomialSpace n d) (ef + eg) = (f + g).val := by
    rw [map_add, hfe, hge]
    rfl
  rw [rawFlow_eq_of_representative t (f + g) d (ef + eg) hsum,
    rawFlow_eq_of_representative t f d ef hfe,
    rawFlow_eq_of_representative t g d eg hge,
    polynomialFlow_add, map_add]

/-- Actual scalar multiplication is preserved independently of representative choice. -/
theorem rawFlow_smul {n : ℕ} (t : ℝ≥0) (c : ℝ) (f : Core n) :
    rawFlow t (c • f) = c • rawFlow t f := by
  let r := representative f
  have hcf : continuousInclusion (polynomialSpace n r.1) (c • r.2) = (c • f).val := by
    rw [map_smul, representative_spec f]
    rfl
  rw [rawFlow_eq_of_representative t (c • f) r.1 (c • r.2) hcf,
    rawFlow_eq_of_representative t f r.1 r.2 (representative_spec f),
    polynomialFlow_smul, map_smul]

/-- A real linear action on the actual core; no desired law is supplied as a field. -/
def coreAction (n : ℕ) (t : ℝ≥0) : Core n →ₗ[ℝ] Core n where
  toFun := coreFlow t
  map_add' f g := by apply Subtype.ext; exact rawFlow_add t f g
  map_smul' c f := by apply Subtype.ext; exact rawFlow_smul t c f

/-- Finite contraction is measured with the original finite-space sup-norm witness. -/
theorem polynomialFlow_continuous_norm_le (n d : ℕ) (t : ℝ≥0) (g : polynomialSpace n d) :
    ‖continuousInclusion (polynomialSpace n d) (polynomialFlow n d (t : ℝ) g)‖ ≤
      ‖continuousInclusion (polynomialSpace n d) g‖ := by
  have h := exponentialFlow_norm_le (polynomialSpace n d) (polynomialStable n d) g (t : ℝ) t.property
  change ‖continuousInclusion (polynomialSpace n d) (polynomialFlow n d (t : ℝ) g)‖ ≤
    ‖continuousInclusion (polynomialSpace n d) g‖ at h
  exact h

/-- The core inherits its canonical continuous-function norm and the flow is contractive. -/
theorem norm_coreFlow_le {n : ℕ} (t : ℝ≥0) (f : Core n) : ‖coreFlow t f‖ ≤ ‖f‖ := by
  change ‖rawFlow t f‖ ≤ ‖f.val‖
  calc
    _ ≤ ‖continuousInclusion (polynomialSpace n (representative f).1) (representative f).2‖ :=
      polynomialFlow_continuous_norm_le n (representative f).1 t (representative f).2
    _ = ‖f.val‖ := congrArg norm (representative_spec f)

/-- The actual bounded linear core action for nonnegative time. -/
def coreActionCLM (n : ℕ) (t : ℝ≥0) : Core n →L[ℝ] Core n :=
  (coreAction n t).mkContinuous 1 (by intro f; simpa only [one_mul] using! norm_coreFlow_le t f)

theorem coreActionCLM_apply (n : ℕ) (t : ℝ≥0) (f : Core n) : coreActionCLM n t f = coreFlow t f := rfl

theorem norm_coreActionCLM_le_one (n : ℕ) (t : ℝ≥0) : ‖coreActionCLM n t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖coreFlow t f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using norm_coreFlow_le t f

/-- The same actual core action, included in the complete continuous-function space. -/
def coreActionToContinuous (n : ℕ) (t : ℝ≥0) : Core n →L[ℝ] C(SpecialOrthogonal n, ℝ) :=
  (Core n).subtypeL.comp (coreActionCLM n t)

theorem coreActionToContinuous_apply (n : ℕ) (t : ℝ≥0) (f : Core n) :
    coreActionToContinuous n t f = rawFlow t f := rfl

theorem norm_coreActionToContinuous_le_one (n : ℕ) (t : ℝ≥0) :
    ‖coreActionToContinuous n t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖(coreFlow t f).val‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using! norm_coreFlow_le t f

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialCoreHeat
