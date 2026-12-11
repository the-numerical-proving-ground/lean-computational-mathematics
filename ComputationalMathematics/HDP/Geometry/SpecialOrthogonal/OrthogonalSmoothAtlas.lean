import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalChartSlicing
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Smooth atlas on the actual orthogonal group

At each orthogonal point, one selected ambient/subtype chart pair retains its
explicit formulas and analytic regularity. These pairs define a charted-space
structure on the inherited topology and a smooth atlas in the fixed skew model,
including dimension zero. The manifold results use this structure explicitly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothAtlas
open OrthogonalLinearization SymmetricConstraintCalculus OrthogonalLocalFiber
  OrthogonalFixedSkew OrthogonalChartSlicing

/-- The Frobenius normed ring structure on real square matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real square matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  Matrix.finiteDimensional

/-- One ambient/subtype chart pair with its actual formulas and regularity. -/
structure AnalyticChartData {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) where
  /-- An open partial homeomorphism from real square matrices to symmetric matrices times the
  kernel of `derivative A`. -/
  ambient : OpenPartialHomeomorph (Mat n) (Sym n × (derivative (A : Mat n)).ker)
  /-- A chart of the orthogonal group with values in skew-symmetric matrices. -/
  chart : OpenPartialHomeomorph (Matrix.orthogonalGroup (Fin n) ℝ) (Skew n)
  ambient_first : ∀ B, (ambient B).1 = symmetricConstraint B
  ambient_base : ambient (A : Mat n) = (symmetricConstraint (A : Mat n), 0)
  source_eq : chart.source =
    {B : Matrix.orthogonalGroup (Fin n) ℝ | (B : Mat n) ∈ ambient.source}
  target_eq : chart.target = {K | (symmetricConstraint (A : Mat n),
    skewKernelContinuousEquiv (A : Mat n) A.property K) ∈ ambient.target}
  forward_eq : ∀ B, chart B = (skewKernelContinuousEquiv (A : Mat n) A.property).symm
    (ambient (B : Mat n)).2
  inverse_eq : ∀ K ∈ chart.target, (chart.symm K : Mat n) = ambient.symm
    (symmetricConstraint (A : Mat n), skewKernelContinuousEquiv (A : Mat n) A.property K)
  base_mem : A ∈ chart.source
  base_zero : chart A = 0
  smooth_ambient : ContDiff ℝ ω (ambient : Mat n → Sym n × (derivative (A : Mat n)).ker)
  smooth_inverse : ContDiffOn ℝ ω ambient.symm ambient.target

/-- Select each ambient/subtype pair once, retaining its complete binding. -/
def selectedData {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) : AnalyticChartData A :=
  Classical.choice (by
    obtain ⟨χ, c, hfst, hpoint, hsource, htarget, hforward, hinverse, hA, hzero, hf, hi⟩ :=
      exists_analytic_chart_data A
    exact ⟨{ ambient := χ
             chart := c
             ambient_first := hfst
             ambient_base := hpoint
             source_eq := hsource
             target_eq := htarget
             forward_eq := hforward
             inverse_eq := hinverse
             base_mem := hA
             base_zero := hzero
             smooth_ambient := hf
             smooth_inverse := hi }⟩)

/-- The actual selected overlap is smooth, with both sides using their retained
ambient/subtype chart formulas. -/
theorem selected_transition_contDiffOn {n : ℕ}
    (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    ContDiffOn ℝ ∞
      ((selectedData A).chart.symm.trans (selectedData B).chart : Skew n → Skew n)
      ((selectedData A).chart.symm.trans (selectedData B).chart).source := by
  exact contDiffOn_chart_transition A B (selectedData A).ambient (selectedData B).ambient
    (selectedData A).chart (selectedData B).chart
    (selectedData A).target_eq (selectedData B).forward_eq (selectedData A).inverse_eq
    ((selectedData A).smooth_inverse.of_le le_top)
    ((selectedData B).smooth_ambient.of_le le_top)

/-- A charted-space structure on the actual orthogonal subtype and its inherited
topology. The selected chart at each point contains that point in its source. -/
@[instance_reducible]
def chosenChartedSpace (n : ℕ) :
    ChartedSpace (Skew n) (Matrix.orthogonalGroup (Fin n) ℝ) where
  atlas := Set.range (fun A : Matrix.orthogonalGroup (Fin n) ℝ => (selectedData A).chart)
  chartAt A := (selectedData A).chart
  mem_chart_source A := (selectedData A).base_mem
  chart_mem_atlas A := ⟨A, rfl⟩

/-- Smoothness for this explicitly supplied charted-space structure, in every
natural dimension. This theorem does not register a global instance. -/
theorem isManifold (n : ℕ) :
    letI := chosenChartedSpace n
    IsManifold (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ) := by
  let := chosenChartedSpace n
  apply isManifold_of_contDiffOn (𝓘(ℝ, Skew n)) ∞ (Matrix.orthogonalGroup (Fin n) ℝ)
  rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.preimage_id_eq, Set.range_id, Set.inter_univ] using!
      selected_transition_contDiffOn A B

/-- The same explicitly supplied atlas is compatible with the smooth groupoid. -/
theorem hasGroupoid (n : ℕ) :
    letI := chosenChartedSpace n
    HasGroupoid (Matrix.orthogonalGroup (Fin n) ℝ) (contDiffGroupoid ∞ (𝓘(ℝ, Skew n))) := by
  let := chosenChartedSpace n
  let := isManifold n
  infer_instance

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalSmoothAtlas
