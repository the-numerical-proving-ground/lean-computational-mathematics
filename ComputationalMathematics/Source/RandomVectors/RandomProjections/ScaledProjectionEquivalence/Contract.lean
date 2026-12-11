import ComputationalMathematics.Source.RandomVectors.RandomProjections.ScaledProjectionEquivalence.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionCalculus
import ComputationalMathematics.HDP.Matrix.Projection.HaarNorm
import ComputationalMathematics.HDP.Matrix.Projection.JohnsonLindenstrauss
import ComputationalMathematics.HDP.Probability.FiniteUnion
import Mathlib.Tactic

/-!
# Proof of the scaled projection equivalences and probability bounds

The deterministic equivalences follow from rescaling by `√(n/m)` and linearity of the
projection. The fixed-vector tail bound for a Haar-random projection transfers to every random
projection with the canonical law. A union bound over the finite difference set, together with
the condition `m ≥ C ε⁻² log N` for `C = 4/c₀`, gives the final bound with exponent constant
`c₀/2`.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Contract.ScaledProjectionEquivalence
open NumStability.HDP.ProjectorMatrixGrassmannian
open NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.ProjectorMatrixGrassmannian.ProjectionCalculus
open NumStability.HDP.Matrix.Projection

/-- The Borel σ-algebra on rank-`m` projection matrices, from the matrix entries. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

private theorem deterministic_equivalences : deterministicEquivalences := by
  classical
  intro n m hn hm _hmn P ε _hε
  refine ⟨fun z => scaledProjection_band_iff n m hn hm P ε z, fun X => ⟨?_, ?_⟩⟩
  · constructor
    · intro h z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      simpa only [scaledBand, scaledProjection_sub] using h x hx y hy
    · intro h x hx y hy
      have hz : x - y ∈ differenceSet X :=
        Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
      simpa only [scaledBand, scaledProjection_sub] using h (x - y) hz
  · constructor
    · intro h z hz
      exact (scaledProjection_band_iff n m hn hm P ε z).mp (h z hz)
    · intro h z hz
      exact (scaledProjection_band_iff n m hn hm P ε z).mpr (h z hz)

private theorem continuous_projectedNorm (n : ℕ) (z : Euclidean n) :
    Continuous (fun P : RealMatrix n => ‖projectedVector n P z‖) := by
  change Continuous (fun P : RealMatrix n =>
    ‖WithLp.toLp 2 (P.mulVec (WithLp.ofLp z))‖)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (continuous_id.matrix_mulVec continuous_const)).norm

private theorem projectionBand_measurable {n m : ℕ} {Ω : Type u}
    [MeasurableSpace Ω] (E : Ω → Grassmannian n m) (hE : Measurable E)
    (ε : ℝ) (z : Euclidean n) : MeasurableSet {ω | projectionBand n m (E ω) ε z} := by
  have hObs : Measurable (fun ω => (E ω).val) := by
    change @Measurable Ω (Grassmannian n m) inferInstance (grassmannBorel n m) E at hE
    rw [grassmannBorel, matrixBorel, ← BorelSpace.measurable_eq] at hE
    exact measurable_comap_iff.mp hE
  have hNorm : Measurable (fun ω => ‖projectedVector n (E ω).val z‖) :=
    (continuous_projectedNorm n z).measurable.comp hObs
  exact (measurableSet_le measurable_const hNorm).inter
    (measurableSet_le hNorm measurable_const)

private theorem exists_projection_failure_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ), 0 < n → ∀ hmn : m ≤ n,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (E : Ω → Grassmannian n m),
        Measurable E → HasLaw (fun ω => (E ω).val) (canonicalProjectionLaw n m hmn) μ →
        ∀ (z : Euclidean n) (ε : ℝ), 0 < ε →
          μ.real {ω | ¬ projectionBand n m (E ω) ε z} ≤
            2 * Real.exp (-(c * ε ^ 2 * (m : ℝ))) := by
  obtain ⟨c, hc, htail⟩ := exists_haarProjection_fixedVector_tail
  refine ⟨c, hc, ?_⟩
  intro n m hn hmn Ω _ μ _ E hE hLaw z ε hε
  cases n with
  | zero => omega
  | succ d =>
    let I := firstCoordinates (d + 1) m hmn
    let B : Set (RealMatrix (d + 1)) := {A |
      ‖projectedVector (d + 1) A z‖ <
          (1 - ε) * Real.sqrt ((m : ℝ) / (d + 1 : ℝ)) * ‖z‖ ∨
        (1 + ε) * Real.sqrt ((m : ℝ) / (d + 1 : ℝ)) * ‖z‖ <
          ‖projectedVector (d + 1) A z‖}
    have hNorm := (continuous_projectedNorm (d + 1) z).measurable
    have hB : MeasurableSet B :=
      (measurableSet_lt hNorm measurable_const).union
        (measurableSet_lt measurable_const hNorm)
    have hObs : Measurable (fun ω => (E ω).val) := by
      change @Measurable Ω (Grassmannian (d + 1) m) inferInstance
        (grassmannBorel (d + 1) m) E at hE
      rw [grassmannBorel, matrixBorel, ← BorelSpace.measurable_eq] at hE
      exact measurable_comap_iff.mp hE
    have hfail : {ω | ¬ projectionBand (d + 1) m (E ω) ε z} =
        (fun ω => (E ω).val) ⁻¹' B := by
      ext ω
      simp only [projectionBand, B, Set.mem_ofPred_eq, Set.mem_preimage,
        not_and_or, not_le, Nat.cast_add, Nat.cast_one]
    have htransport : μ.real {ω | ¬ projectionBand (d + 1) m (E ω) ε z} =
        (normalizedOrthogonalHaar (d + 1)).real
          ((conjugatedCoordinateProjectionMatrix I) ⁻¹' B) := by
      rw [hfail, ← map_measureReal_apply hObs hB, hLaw.map_eq]
      change (Measure.map (conjugatedCoordinateProjectionMatrix I)
        (normalizedOrthogonalHaar (d + 1))).real B = _
      exact map_measureReal_apply
        (continuous_conjugatedCoordinateProjectionMatrix I).measurable hB
    rw [htransport]
    have hcard : I.card = m := firstCoordinates_card _ _ _
    have ht := htail d I z ε hε
    change (normalizedOrthogonalHaar (d + 1)).real
      {U | ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖ <
          (1 - ε) * Real.sqrt ((m : ℝ) / (d + 1 : ℝ)) * ‖z‖ ∨
        (1 + ε) * Real.sqrt ((m : ℝ) / (d + 1 : ℝ)) * ‖z‖ <
          ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) z‖} ≤ _
    simpa only [hcard, Nat.cast_add, Nat.cast_one] using ht

private theorem probabilistic_consequences : probabilisticConsequences.{u} := by
  classical
  obtain ⟨c, hc, htail⟩ := exists_projection_failure_bound.{u}
  refine ⟨c, 4 / c, hc, div_pos (by norm_num) hc, le_rfl, ?_⟩
  intro n m hn hm hmn N hN X hX ε hε Ω _ μ _ E hE hLaw
  let D := differenceSet X
  let p : ℝ := 2 * Real.exp (-(c * ε ^ 2 * (m : ℝ)))
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hcard : (differenceSet X).card ≤ N ^ 2 := by
    calc
      _ ≤ (X.product X).card := Finset.card_image_le
      _ = N ^ 2 := by rw [Finset.product_eq_sprod, Finset.card_product, hX, pow_two]
  have hcardR : ((differenceSet X).card : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast hcard
  have hmeas (z : Euclidean n) :
      MeasurableSet {ω | projectionBand n m (E ω) ε z} :=
    projectionBand_measurable E hE ε z
  have hfail (z : Euclidean n) : μ.real {ω | ¬ projectionBand n m (E ω) ε z} ≤ p :=
    htail n m hn hmn Ω μ E hE hLaw z ε hε
  have hsingle (z : Euclidean n) :
      1 - p ≤ μ.real {ω | projectionBand n m (E ω) ε z} := by
    have hcomp : μ.real {ω | ¬ projectionBand n m (E ω) ε z} =
        1 - μ.real {ω | projectionBand n m (E ω) ε z} :=
      probReal_compl_eq_one_sub (hmeas z)
    linarith only [hfail z, hcomp]
  have hevent : ({ω | allScaledPairs n m (E ω) ε X} : Set Ω) =
      {ω | allProjectionDifferences n m (E ω) ε X} := by
    ext ω
    exact ((deterministic_equivalences n m hn hm hmn (E ω) ε hε).2 X).1.trans
      (((deterministic_equivalences n m hn hm hmn (E ω) ε hε).2 X).2)
  let bad : Set Ω := ⋃ z ∈ D, {ω | ¬ projectionBand n m (E ω) ε z}
  have hbad : μ.real bad ≤ D.card * p :=
    NumStability.HDP.Probability.measureReal_biUnion_le D
      (fun z => {ω | ¬ projectionBand n m (E ω) ε z}) p hp (fun z _ => hfail z)
  have hbadMeas : MeasurableSet bad :=
    D.measurableSet_biUnion (fun z _ => (hmeas z).compl)
  have hgood : badᶜ = {ω | allProjectionDifferences n m (E ω) ε X} := by
    ext ω
    simp only [bad, D, allProjectionDifferences, Set.mem_compl_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not]
  have hraw : 1 - (D.card : ℝ) * p ≤
      μ.real {ω | allProjectionDifferences n m (E ω) ε X} := by
    rw [← hgood, probReal_compl_eq_one_sub hbadMeas]
    linarith only [hbad]
  have hNraw : 1 - (N : ℝ) ^ 2 * p ≤ 1 - (D.card : ℝ) * p := by
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hcardR hp) 1
  refine ⟨hcard, hsingle, hevent, hNraw, hraw, ?_⟩
  intro hdim
  have habsorb := log_union_absorption hc hε hN hdim
  have hexponent : (c / 2) * ε ^ 2 * (m : ℝ) = c * ε ^ 2 * (m : ℝ) / 2 := by ring
  rw [hexponent] at habsorb
  have hfinal : 1 - 2 * Real.exp (-(c * ε ^ 2 * (m : ℝ) / 2)) ≤
      μ.real {ω | allProjectionDifferences n m (E ω) ε X} := by
    have hchain := hNraw.trans hraw
    change (N : ℝ) ^ 2 * p ≤ _ at habsorb
    linarith only [hchain, habsorb]
  exact ⟨hfinal, by simpa only [hevent] using hfinal⟩

/-- The deterministic equivalences for scaled projections and all probability bounds for a
random projection with the canonical law. -/
theorem scaled_projection_equivalence :
    scaledProjectionEquivalenceStatement.{u} :=
  ⟨deterministic_equivalences, probabilistic_consequences⟩

end NumStability.HDP.Contract.ScaledProjectionEquivalence
