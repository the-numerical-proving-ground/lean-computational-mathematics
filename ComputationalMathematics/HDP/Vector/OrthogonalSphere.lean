import ComputationalMathematics.HDP.Vector.Spherical
import ComputationalMathematics.HDP.Vector.GaussianPolar
import ComputationalMathematics.Analysis.TestMatrices.Orthogonal.OrthogonalCoordinates
import Mathlib.Tactic

/-!
# Orthogonal Haar orbits and spherical coordinate moments

Uniform partial-coordinate energy and genuine Haar row/arbitrary-vector sphere orbit laws/moments.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace NumStability.HDP.Vector.Spherical

/-- The exact partial-coordinate second moment used by the source's random
projection calculation, under the actual uniform unit-sphere law. -/
lemma uniformSphere_partial_coordinate_energy {n : ℕ} (hn : 0 < n)
    (I : Finset (Fin n)) :
    (∫ x, ∑ i ∈ I, unitSphereCoordinate i x ^ 2
      ∂(@uniformUnitSphereMeasure n)) = (I.card : ℝ) / n := by
  rw [integral_finsetSum I]
  · simp_rw [integral_sq_unitSphereCoordinate hn]
    simp [div_eq_mul_inv]
  · intro i hi
    exact (integrable_unitSphereCoordinate_mul i i).congr
      (Filter.Eventually.of_forall (fun x => by simp [pow_two]))

/-- A genuine Haar first row has the canonical uniform unit-sphere law. -/
lemma haar_firstRow_hasLaw (d : ℕ) :
    HasLaw (orthogonalFirstRow d)
      (@uniformUnitSphereMeasure (d+1)) (normalizedOrthogonalHaar (d+1)) := by
  refine ⟨(continuous_orthogonalFirstRow d).measurable.aemeasurable, ?_⟩
  rw [orthogonalHaarFirstRowMeasure_eq_standardGaussianDirection,
    NumStability.HDP.Vector.Gaussian.standardGaussianDirectionMeasure_eq_uniformUnitSphereMeasure]

/-- Exact energy of any fixed coordinate block of the genuine Haar first row.
This identifies the scalar second moment without postulating a random-subspace
or approximate-isometry law. -/
lemma haar_firstRow_partial_coordinate_energy (d : ℕ) (I : Finset (Fin (d+1))) :
    (∫ U, ∑ i ∈ I, unitSphereCoordinate i (orthogonalFirstRow d U) ^ 2
      ∂(normalizedOrthogonalHaar (d+1))) = (I.card : ℝ) / (d+1) := by
  have hF : Integrable (fun x => ∑ i ∈ I, unitSphereCoordinate i x ^ 2)
      (@uniformUnitSphereMeasure (d+1)) := by
    apply integrable_finsetSum
    intro i hi
    exact (integrable_unitSphereCoordinate_mul i i).congr
      (Filter.Eventually.of_forall (fun x => by simp [pow_two]))
  have h := (haar_firstRow_hasLaw d).integral_comp hF.aestronglyMeasurable
  calc
    _ = ∫ x, ∑ i ∈ I, unitSphereCoordinate i x ^ 2
        ∂(@uniformUnitSphereMeasure (d+1)) := by
      simpa only [Function.comp_def] using h
    _ = _ := by simpa using uniformSphere_partial_coordinate_energy (by omega) I

/-- Every fixed unit vector rotated by actual orthogonal Haar probability has
exactly the uniform sphere law, independently of the chosen vector. -/
lemma haar_unitOrbit_hasLaw (d : ℕ) (x : OrthogonalSphere (d+1)) :
    HasLaw (fun U : RealOrthogonalGroup (d+1) => U • x)
      (@uniformUnitSphereMeasure (d+1)) (normalizedOrthogonalHaar (d+1)) := by
  obtain ⟨V,hV⟩ := orthogonalGroup_action_pretransitive (d+1) (orthogonalFirstColumn d 1) x
  have hx : x=orthogonalFirstColumn d V := by
    calc
      x = V • orthogonalFirstColumn d 1 := hV
      _ = orthogonalFirstColumn d (V*1) := (orthogonalFirstColumn_mul d V 1).symm
      _ = orthogonalFirstColumn d V := by rw [mul_one]
  refine ⟨(show Measurable (fun U : RealOrthogonalGroup (d+1) => U • x) by fun_prop).aemeasurable, ?_⟩
  have hcomp : (fun U : RealOrthogonalGroup (d+1) => U • x) =
      orthogonalFirstColumn d ∘ (fun U => U*V) := by
    funext U
    rw [hx]
    exact (orthogonalFirstColumn_mul d U V).symm
  have hR : Measurable (fun U : RealOrthogonalGroup (d+1)=>U*V) := by fun_prop
  rw [hcomp, ← Measure.map_map (continuous_orthogonalFirstColumn d).measurable hR,
    MeasureTheory.map_mul_right_eq_self]
  change orthogonalHaarFirstColumnMeasure d = @uniformUnitSphereMeasure (d+1)
  rw [orthogonalHaarFirstColumnMeasure_eq_standardGaussianDirection,
    NumStability.HDP.Vector.Gaussian.standardGaussianDirectionMeasure_eq_uniformUnitSphereMeasure]

/-- The exact partial-coordinate moment holds for every deterministic unit
vector under genuine Haar rotation, not merely for the first row or column. -/
lemma haar_unitOrbit_partial_coordinate_energy (d : ℕ)
    (x : OrthogonalSphere (d+1)) (I : Finset (Fin (d+1))) :
    (∫ U, ∑ i ∈ I, unitSphereCoordinate i (U • x) ^ 2
      ∂(normalizedOrthogonalHaar (d+1))) = (I.card : ℝ) / (d+1) := by
  have hF : Integrable (fun y => ∑ i ∈ I, unitSphereCoordinate i y ^ 2)
      (@uniformUnitSphereMeasure (d+1)) := by
    apply integrable_finsetSum
    intro i hi
    exact (integrable_unitSphereCoordinate_mul i i).congr
      (Filter.Eventually.of_forall (fun y => by simp [pow_two]))
  have h := (haar_unitOrbit_hasLaw d x).integral_comp hF.aestronglyMeasurable
  calc
    _ = ∫ y, ∑ i ∈ I, unitSphereCoordinate i y ^ 2
        ∂(@uniformUnitSphereMeasure (d+1)) := by
      simpa only [Function.comp_def] using h
    _ = _ := by simpa using uniformSphere_partial_coordinate_energy (by omega) I

end NumStability.HDP.Vector.Spherical

end
