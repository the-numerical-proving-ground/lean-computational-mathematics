import ComputationalMathematics.Analysis.Geometry.CompactMetricEllipsoids
import ComputationalMathematics.Geometry.Manifold.BasisChartCoordinates
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Actual sharp local comparison with a frozen positive Gram matrix

The frozen positive matrix has a genuinely compact actual
quadratic unit ellipsoid by the checked compact-ellipsoid producer. Joint
continuity of the literal square-root quadratic form becomes uniform on that
compact set; true quadratic normalization and homogeneity give the (1+-epsilon)
comparison for EVERY vector near the actual base point. No norm on the model
or tangent carrier is installed. The estimate holds for every epsilon>0, in
particular the relevant 0<epsilon<1 range. Zero vectors and empty finite index
types are included. An actual supplied smooth manifold metric is specialized
through its existing finite-basis chart Gram, not a normal-coordinate oracle.

This is a local frozen metric comparison, NOT yet the sharp canonical distance
asymptotic, a minimizing metric segment speed theorem, or weak Euler--Lagrange
regularity. Those genuine subsequent obligations remain separate.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle
open scoped Topology Manifold ContDiff Matrix BigOperators Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FrozenMetricGramComparison

open NumStability.Analysis.Geometry.CompactMetricEllipsoids
open BasisChartCoordinates

variable {ι : Type*} [Fintype ι]

/-- Literal frozen-matrix quadratic unit set, not a replacement norm sphere. -/
def frozenUnit (A : Matrix ι ι ℝ) : Set (ι → ℝ) :=
  {v | v ⬝ᵥ (A *ᵥ v) = 1}

/-- Actual compactness of the frozen unit ellipsoid, including empty indices. -/
theorem frozenUnit_isCompact (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    IsCompact (frozenUnit A) := by
  have h := isCompact_unitEllipsoids (X := Unit) (fun _ => A) univ
    isCompact_univ continuousOn_const (fun _ _ => hA)
  have hi := h.image continuous_snd
  have heq : Prod.snd '' unitEllipsoids (fun _ : Unit => A) univ = frozenUnit A := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hv
      exact ⟨((), v), ⟨mem_univ (), hv⟩, rfl⟩
  rw [heq] at hi
  exact hi

variable {X : Type*} [TopologicalSpace X]

/-- Literal square root of the actual matrix quadratic expression. -/
def gramNorm (G : X → Matrix ι ι ℝ) (x : X) (v : ι → ℝ) : ℝ :=
  Real.sqrt (quadratic G x v)

omit [TopologicalSpace X] in
/-- Actual quadratic homogeneity yields exact absolute scalar homogeneity,
without constructing or changing any model norm. -/
theorem gramNorm_smul (G : X → Matrix ι ι ℝ) (x : X) (r : ℝ) (v : ι → ℝ) :
    gramNorm G x (r • v) = |r| * gramNorm G x v := by
  simp only [gramNorm, quadratic_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

omit [TopologicalSpace X] in
private theorem gramNorm_zero (G : X → Matrix ι ι ℝ) (x : X) :
    gramNorm G x 0 = 0 := by
  simp only [gramNorm, quadratic, Matrix.mulVec_zero, dotProduct_zero, Real.sqrt_zero]

private theorem quadratic_joint_continuousAt (G : X → Matrix ι ι ℝ) (x : X)
    (hG : ContinuousAt G x) (v : ι → ℝ) :
    ContinuousAt (fun z : X × (ι → ℝ) => quadratic G z.1 z.2) (x, v) := by
  have hmat : ContinuousAt (fun z : X × (ι → ℝ) => G z.1) (x, v) :=
    hG.comp continuous_fst.continuousAt
  have hv (i : ι) : ContinuousAt (fun z : X × (ι → ℝ) => z.2 i) (x, v) :=
    (continuous_apply i).continuousAt.comp continuous_snd.continuousAt
  have he (i j : ι) : ContinuousAt (fun z : X × (ι → ℝ) => G z.1 i j) (x, v) :=
    (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hmat)
  have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun j _ => ((hv i).mul (he i j)).mul (hv j)))
  simpa only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using! hsum

/-- Continuity of the actual metric becomes uniform over the genuine compact
frozen unit ellipsoid. No uniform comparison profile is assumed. -/
theorem eventually_unit_gramNorm_close (G : X → Matrix ι ι ℝ) (x : X)
    (hG : ContinuousAt G x) (hpos : (G x).PosDef) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 x, ∀ v ∈ frozenUnit (G x), |gramNorm G q v - 1| < ε := by
  apply (frozenUnit_isCompact (G x) hpos).eventually_forall_of_forall_eventually
  intro v hv
  have hcenter : gramNorm G x v = 1 := by
    change Real.sqrt (v ⬝ᵥ (G x *ᵥ v)) = 1
    rw [show v ⬝ᵥ (G x *ᵥ v) = 1 from hv, Real.sqrt_one]
  have hc : ContinuousAt (fun z : X × (ι → ℝ) => gramNorm G z.1 z.2) (x, v) :=
    (quadratic_joint_continuousAt G x hG v).sqrt
  have he := hc.eventually (Metric.ball_mem_nhds (gramNorm G x v) hε)
  simpa only [Metric.mem_ball, Real.dist_eq, hcenter] using he

/-- Actual uniform unit control and actual metric normalization give the sharp
relative frozen-Gram estimate for all vectors. The zero-vector branch avoids
division, hence empty finite index types are handled honestly. -/
theorem eventually_gramNorm_comparison (G : X → Matrix ι ι ℝ) (x : X)
    (hG : ContinuousAt G x) (hpos : (G x).PosDef) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 x, ∀ v : ι → ℝ,
      (1 - ε) * gramNorm G x v ≤ gramNorm G q v ∧
        gramNorm G q v ≤ (1 + ε) * gramNorm G x v := by
  filter_upwards [eventually_unit_gramNorm_close G x hG hpos ε hε] with q hq
  intro v
  by_cases hv : v = 0
  · subst v
    simp only [gramNorm_zero, mul_zero, le_refl, and_self]
  let s := gramNorm G x v
  have hs : 0 < s := Real.sqrt_pos.2 (by
    simpa only [quadratic, star_trivial] using hpos.dotProduct_mulVec_pos hv)
  let w := s⁻¹ • v
  have hw : w ∈ frozenUnit (G x) := quadratic_normalize G x hpos v hv
  have hclose := abs_lt.mp (hq w hw)
  have hl : 1 - ε ≤ gramNorm G q w := by linarith [hclose.1]
  have hu : gramNorm G q w ≤ 1 + ε := by linarith [hclose.2]
  have hscale : s * gramNorm G q w = gramNorm G q v := by
    dsimp only [w]
    rw [gramNorm_smul, abs_of_pos (inv_pos.mpr hs), ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul]
  have hscaler : gramNorm G q w * s = gramNorm G q v :=
    (mul_comm _ _).trans hscale
  constructor
  · exact (mul_le_mul_of_nonneg_right hl hs.le).trans_eq hscaler
  · exact hscaler.symm.trans_le (mul_le_mul_of_nonneg_right hu hs.le)

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth positive Gram data on an actual open domain produce a true
open comparison neighborhood contained in that domain, for every epsilon>0. -/
theorem exists_open_gramNorm_comparison
    (G : (ι → ℝ) → Matrix ι ι ℝ) (S : Set (ι → ℝ)) (hS : IsOpen S)
    (hG : ContDiffOn ℝ ∞ G S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (x : ι → ℝ) (hx : x ∈ S) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set (ι → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧
      ∀ q ∈ U, ∀ v : ι → ℝ,
        (1 - ε) * gramNorm G x v ≤ gramNorm G q v ∧
          gramNorm G q v ≤ (1 + ε) * gramNorm G x v := by
  have he := eventually_gramNorm_comparison G x
    ((hG.contDiffAt (hS.mem_nhds hx)).continuousAt) (hpos x hx) ε hε
  have hboth : {q | q ∈ S ∧ ∀ v : ι → ℝ,
      (1 - ε) * gramNorm G x v ≤ gramNorm G q v ∧
        gramNorm G q v ≤ (1 + ε) * gramNorm G x v} ∈ 𝓝 x :=
    Filter.inter_mem (hS.mem_nhds hx) he
  obtain ⟨U, hsub, hU, hxU⟩ := mem_nhds_iff.mp hboth
  exact ⟨U, hU, hxU, fun q hq => (hsub hq).1, fun q hq => (hsub hq).2⟩

section ActualMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- The supplied actual manifold metric, EXISTING chart and genuine finite
basis supply the sharp frozen comparison with no normal-coordinate premise,
including empty bases. The matrix expression is the actual metric chart Gram. -/
theorem exists_basisMetric_open_comparison (e : Module.Basis ι ℝ E) (a : M)
    (x : ι → ℝ) (hx : x ∈ basisChartTarget e a) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set (ι → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ basisChartTarget e a ∧
      ∀ q ∈ U, ∀ v : ι → ℝ,
        (1 - ε) * Real.sqrt (v ⬝ᵥ (basisCoordinateMetric g e a x *ᵥ v)) ≤
          Real.sqrt (v ⬝ᵥ (basisCoordinateMetric g e a q *ᵥ v)) ∧
        Real.sqrt (v ⬝ᵥ (basisCoordinateMetric g e a q *ᵥ v)) ≤
          (1 + ε) * Real.sqrt (v ⬝ᵥ (basisCoordinateMetric g e a x *ᵥ v)) := by
  simpa only [gramNorm, quadratic] using
    exists_open_gramNorm_comparison (basisCoordinateMetric g e a) (basisChartTarget e a)
      (basisChartTarget_isOpen e a) (basisCoordinateMetric_contDiffOn g e a)
      (basisCoordinateMetric_posDef g e a) x hx ε hε

end ActualMetric
end NumStability.Geometry.Manifold.FrozenMetricGramComparison
