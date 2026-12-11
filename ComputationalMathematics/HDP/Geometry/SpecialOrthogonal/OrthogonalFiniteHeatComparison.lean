import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameMaximumPrinciple
import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFrameSumSquares
import Mathlib.Topology.Order.Compact

/-!
# Maximum comparison for the canonical frame evolution equation

For a jointly continuous family of smooth SO functions whose actual time
derivative equals the existing frame sum of squares, a strict time barrier
and an attained compact space-time maximum give comparison with an initial
uniform upper bound. The proof uses the actual spatial maximum principle and
the temporal positive tangent cone, then lets the barrier slope tend to zero.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology ContDiff Manifold BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatComparison
open OrthogonalLinearization OrthogonalFixedSkew Frobenius
  OrthogonalFrameScalarCalculus OrthogonalFrameMaximumPrinciple
/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The charted-space structure on the special orthogonal group, modelled on skew-symmetric
matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- Smooth real-valued functions on the special orthogonal group. -/
abbrev Smooth (n : ℕ) :=
  ContMDiffMap (𝓘(ℝ, Skew n)) 𝓘(ℝ) (SpecialOrthogonal n) ℝ ∞

/-- Strict positive time barriers dominate genuine solutions of the actual equation. -/
theorem solution_le_initial_add_barrier {n : ℕ} (u : ℝ → Smooth n)
    (hu : Continuous (fun p : ℝ × SpecialOrthogonal n => u p.1 p.2))
    (T : ℝ) (hT : 0 ≤ T)
    (hsol : ∀ t ∈ Icc 0 T, ∀ A, HasDerivAt (fun r => u r A)
      (specialFrameSumSquares (u t) A) t)
    (M : ℝ) (hinit : ∀ A, u 0 A ≤ M) (ε : ℝ) (hε : 0 < ε)
    (A : SpecialOrthogonal n) : u T A ≤ M + ε * T := by
  by_contra hb
  have hbad : M + ε * T < u T A := lt_of_not_ge hb
  let v : ℝ × SpecialOrthogonal n → ℝ := fun p => u p.1 p.2 - ε * p.1
  have hv : Continuous v := hu.sub (continuous_const.mul continuous_fst)
  obtain ⟨⟨s, B⟩, hsB, hbest⟩ :=
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).prod
      (isCompact_univ : IsCompact (univ : Set (SpecialOrthogonal n)))).exists_isMaxOn
      ⟨((0 : ℝ), (1 : SpecialOrthogonal n)), ⟨⟨le_rfl, hT⟩, mem_univ _⟩⟩ hv.continuousOn
  have hpM : M < v (s, B) := by
    have hbestA : v (T, A) ≤ v (s, B) := hbest ⟨⟨hT, le_rfl⟩, mem_univ _⟩
    dsimp only [v] at hbestA ⊢
    linarith
  have hspos : 0 < s := by
    by_contra hs
    have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) hsB.1.1
    have hi := hinit B
    dsimp only [v] at hpM
    rw [hs0] at hpM
    linarith
  have hsp : ∀ C, u s C ≤ u s B := by
    intro C
    have hh : v (s, C) ≤ v (s, B) := hbest ⟨hsB.1, mem_univ _⟩
    change u s C - ε * s ≤ u s B - ε * s at hh
    linarith
  have hL : specialFrameSumSquares (u s) B ≤ 0 :=
    specialFrameSumSquares_nonpos_of_globalMax (u s) B hsp
  have htmax : IsMaxOn (fun r => u r B - ε * r) (Icc 0 T) s := by
    intro r hr
    have hh : v (r, B) ≤ v (s, B) := hbest ⟨hr, mem_univ _⟩
    exact hh
  have hcone : 0 - s ∈ posTangentConeAt (Icc (0 : ℝ) T) s := by
    apply sub_mem_posTangentConeAt_of_segment_subset
    rw [segment_symm, segment_eq_Icc hsB.1.1]
    exact Icc_subset_Icc le_rfl hsB.1.2
  have hd : HasDerivAt (fun r => u r B - ε * r)
      (specialFrameSumSquares (u s) B - ε) s := by
    simpa only [mul_one] using!
      (hsol s hsB.1 B).sub ((hasDerivAt_id s).const_mul ε)
  have hsign := htmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hd.hasFDerivAt.hasFDerivWithinAt hcone
  change (0 - s) * (specialFrameSumSquares (u s) B - ε) ≤ 0 at hsign
  have hprod : 0 < (0 - s) * (specialFrameSumSquares (u s) B - ε) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  exact (not_lt_of_ge hsign) hprod

/-- Genuine solutions remain below every initial uniform upper bound. -/
theorem solution_le_initial {n : ℕ} (u : ℝ → Smooth n)
    (hu : Continuous (fun p : ℝ × SpecialOrthogonal n => u p.1 p.2))
    (T : ℝ) (hT : 0 ≤ T)
    (hsol : ∀ t ∈ Icc 0 T, ∀ A, HasDerivAt (fun r => u r A)
      (specialFrameSumSquares (u t) A) t)
    (M : ℝ) (hinit : ∀ A, u 0 A ≤ M) (A : SpecialOrthogonal n) : u T A ≤ M := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hden : 0 < T + 1 := by linarith
  have hdpos : 0 < δ / (T + 1) := div_pos hδ hden
  have hb := solution_le_initial_add_barrier u hu T hT hsol M hinit
    (δ / (T + 1)) hdpos A
  have hmul : (δ / (T + 1)) * (T + 1) = δ :=
    div_mul_cancel₀ δ (ne_of_gt hden)
  have hfac : (δ / (T + 1)) * T ≤ δ := by nlinarith
  linarith

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalFiniteHeatComparison
