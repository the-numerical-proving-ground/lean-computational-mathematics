import ComputationalMathematics.Source.RandomVectors.RandomProjections.JohnsonLindenstraussUnionBound.Signature
import ComputationalMathematics.HDP.Matrix.Projection.JohnsonLindenstrauss
import Mathlib.Tactic

/-!
# Proof of the Johnson–Lindenstrauss lemma by a union bound

The tail bound for a fixed vector under a Haar-random projection transfers to every random
projection with the canonical law, and a union bound over the difference set follows. Rescaling
by `√(n/m)` identifies the bound for differences with the pairwise distance bound, and the
condition `m ≥ C ε⁻² log N` with `C = 4/c₀` absorbs the factor `N²`.
-/
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open NumStability.HDP.ProjectorMatrixGrassmannian
open NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Matrix.Projection
open NumStability.HDP.Contract.JohnsonLindenstraussUnionBound

namespace NumStability.HDP.Contract.JohnsonLindenstraussUnionBound.ProofSupport
/-- The Borel σ-algebra on rank-`m` projection matrices, from the matrix entries. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

private lemma projectedVector_eq_linear (n : ℕ) (P : RealMatrix n) (x : Euclidean n) :
    projectedVector n P x = Matrix.toEuclideanLin P x := rfl

private lemma scaledProjection_eq_smul (n m : ℕ) (P : Grassmannian n m) (x : Euclidean n) :
    scaledProjection n m P x = Real.sqrt ((n : ℝ) / (m : ℝ)) •
      Matrix.toEuclideanLin P.val x := rfl

private lemma scaledProjection_sub (n m : ℕ) (P : Grassmannian n m) (x y : Euclidean n) :
    scaledProjection n m P (x-y) =
      scaledProjection n m P x - scaledProjection n m P y := by
  simp only [scaledProjection_eq_smul, map_sub, smul_sub]

private lemma norm_scaledProjection (n m : ℕ) (P : Grassmannian n m) (x : Euclidean n) :
    ‖scaledProjection n m P x‖ =
      Real.sqrt ((n : ℝ) / (m : ℝ)) * ‖projectedVector n P.val x‖ := by
  rw [scaledProjection_eq_smul, projectedVector_eq_linear, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma projectionBand_iff_scaledBand (n m : ℕ) (hn : 0<n) (hm : 0<m)
    (P : Grassmannian n m) (ε : ℝ) (z : Euclidean n) :
    projectionBand n m P ε z ↔ scaledBand n m P ε z := by
  have hn' : 0<(n : ℝ) := by exact_mod_cast hn
  have hm' : 0<(m : ℝ) := by exact_mod_cast hm
  let q := Real.sqrt ((n : ℝ)/(m : ℝ))
  let a := Real.sqrt ((m : ℝ)/(n : ℝ))
  have hq : 0<q := by dsimp [q]; positivity
  have ha : 0<a := by dsimp [a]; positivity
  have hqa : q*a=1 := by
    dsimp [q,a]
    rw [Real.sqrt_div hn'.le, Real.sqrt_div hm'.le]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn'),
      ne_of_gt (Real.sqrt_pos.mpr hm')]
  have haq : a*q=1 := by nlinarith
  have hcancel (b : ℝ) : q*(b*a*‖z‖)=b*‖z‖ := by
    calc
      _ = (q*a)*(b*‖z‖) := by ring
      _ = _ := by rw [hqa]; ring
  rw [projectionBand, scaledBand, norm_scaledProjection]
  change ((1-ε)*a*‖z‖ ≤ ‖projectedVector n P.val z‖ ∧
      ‖projectedVector n P.val z‖ ≤ (1+ε)*a*‖z‖) ↔
    ((1-ε)*‖z‖ ≤ q*‖projectedVector n P.val z‖ ∧
      q*‖projectedVector n P.val z‖ ≤ (1+ε)*‖z‖)
  constructor
  · rintro ⟨hlo,hhi⟩
    constructor
    · calc
        _ = q*((1-ε)*a*‖z‖) := (hcancel (1-ε)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo hq.le
    · calc
        _ ≤ q*((1+ε)*a*‖z‖) := mul_le_mul_of_nonneg_left hhi hq.le
        _ = _ := hcancel (1+ε)
  · rintro ⟨hlo,hhi⟩
    constructor
    · calc
        _ = a*((1-ε)*‖z‖) := by ring
        _ ≤ a*(q*‖projectedVector n P.val z‖) := mul_le_mul_of_nonneg_left hlo ha.le
        _ = _ := by rw [← mul_assoc,haq,one_mul]
    · calc
        _ = a*(q*‖projectedVector n P.val z‖) := by rw [← mul_assoc,haq,one_mul]
        _ ≤ a*((1+ε)*‖z‖) := mul_le_mul_of_nonneg_left hhi ha.le
        _ = _ := by ring

private lemma allScaledPairs_iff_allProjectionDifferences (n m : ℕ) (hn : 0<n) (hm : 0<m)
    (P : Grassmannian n m) (ε : ℝ) (X : Finset (Euclidean n)) :
    allScaledPairs n m P ε X ↔ allProjectionDifferences n m P ε X := by
  classical
  constructor
  · intro h z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hz
    have hxy' := Finset.mem_product.mp hxy
    apply (projectionBand_iff_scaledBand n m hn hm P ε (x-y)).mpr
    simpa only [scaledBand, scaledProjection_sub] using h x hxy'.1 y hxy'.2
  · intro h x hx y hy
    have hz : x-y ∈ differenceSet X :=
      Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
    have hband := (projectionBand_iff_scaledBand n m hn hm P ε (x-y)).mp (h _ hz)
    simpa only [scaledBand, scaledProjection_sub] using hband

private lemma measurable_projectorObservation {Ω : Type*} [MeasurableSpace Ω]
    {n m : ℕ} (E : Ω → Grassmannian n m) (hE : Measurable E) :
    Measurable (fun ω => (E ω).val) := by
  change @Measurable Ω (Grassmannian n m) inferInstance (grassmannBorel n m) E at hE
  rw [grassmannBorel, matrixBorel, ← BorelSpace.measurable_eq] at hE
  exact measurable_comap_iff.mp hE

private lemma continuous_projectedNorm (n : ℕ) (z : Euclidean n) :
    Continuous (fun P : RealMatrix n => ‖projectedVector n P z‖) := by
  change Continuous (fun P : RealMatrix n =>
    ‖WithLp.toLp 2 (P.mulVec (WithLp.ofLp z))‖)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (continuous_id.matrix_mulVec continuous_const)).norm

/-- All conclusions, with the constant `c₀` of the fixed-vector tail bound and `C = 4/c₀`. -/
private theorem johnson_lindenstrauss_union_bound : johnsonLindenstraussUnionBoundStatement.{u} := by
  classical
  obtain ⟨c,hc,htail⟩ := exists_haarProjection_fixedVector_tail
  refine ⟨c,4/c,hc,div_pos (by norm_num) hc,le_rfl,?_⟩
  intro n m hn hm hmn N hN X hX ε hε Ω _ μ _ E hE hLaw
  let p := 2*Real.exp (-(c*ε^2*(m : ℝ)))
  have hp : 0≤p := by dsimp [p]; positivity
  let G : Ω → RealMatrix n := fun ω => (E ω).val
  have hG : Measurable G := measurable_projectorObservation E hE
  let B : Euclidean n → Set (RealMatrix n) := fun z =>
    {P | ‖projectedVector n P z‖ < (1-ε)*Real.sqrt ((m : ℝ)/(n : ℝ))*‖z‖ ∨
      (1+ε)*Real.sqrt ((m : ℝ)/(n : ℝ))*‖z‖ < ‖projectedVector n P z‖}
  let bad : Euclidean n → Set Ω := fun z => G ⁻¹' B z
  have hBmeas (z : Euclidean n) : MeasurableSet (B z) := by
    exact (measurableSet_lt (continuous_projectedNorm n z).measurable measurable_const).union
      (measurableSet_lt measurable_const (continuous_projectedNorm n z).measurable)
  have hbadmeas (z : Euclidean n) : MeasurableSet (bad z) := (hBmeas z).preimage hG
  have hsingleBad (z : Euclidean n) : μ.real (bad z) ≤ p := by
    have hcanonical : (canonicalProjectionLaw n m hmn).real (B z) ≤ p := by
      cases n with
      | zero => omega
      | succ d =>
        rw [canonicalProjectionLaw, haarProjectionLaw,
          map_measureReal_apply (continuous_conjugatedCoordinateProjectionMatrix _).measurable
            (hBmeas z)]
        have h := htail d (firstCoordinates (d+1) m hmn) z ε hε
        simpa only [B, Set.preimage_ofPred_eq, projectedVector_eq_linear,
          firstCoordinates_card, Nat.cast_add, Nat.cast_one, p] using h
    have htransfer : (canonicalProjectionLaw n m hmn).real (B z) = μ.real (bad z) := by
      rw [← hLaw.map_eq, map_measureReal_apply hG (hBmeas z)]
    rw [htransfer] at hcanonical
    exact hcanonical
  have hgood (z : Euclidean n) : (bad z)ᶜ = {ω | projectionBand n m (E ω) ε z} := by
    ext ω
    simp only [bad, B, G, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      projectionBand, not_or, not_lt]
  have hsingle : ∀ z : Euclidean n, 1-p ≤ μ.real {ω | projectionBand n m (E ω) ε z} := by
    intro z
    rw [← hgood z, probReal_compl_eq_one_sub (hbadmeas z)]
    linarith [hsingleBad z]
  have hcard : (differenceSet X).card ≤ N^2 := by
    calc
      _ ≤ (X.product X).card := Finset.card_image_le
      _ = X.card*X.card := Finset.card_product X X
      _ = N^2 := by rw [hX,pow_two]
  have hevent : ({ω | allScaledPairs n m (E ω) ε X} : Set Ω) =
      {ω | allProjectionDifferences n m (E ω) ε X} := by
    ext ω
    exact allScaledPairs_iff_allProjectionDifferences n m hn hm (E ω) ε X
  let badAll : Set Ω := ⋃ z ∈ differenceSet X, bad z
  have hbadAllMeas : MeasurableSet badAll :=
    (differenceSet X).measurableSet_biUnion (fun z _ => hbadmeas z)
  have hbadAll : μ.real badAll ≤ ((differenceSet X).card : ℝ)*p :=
    NumStability.HDP.Probability.measureReal_biUnion_le (differenceSet X) bad p hp
      (fun z _ => hsingleBad z)
  have hgoodAll : badAllᶜ = {ω | allProjectionDifferences n m (E ω) ε X} := by
    ext ω
    simp only [badAll, Set.mem_compl_iff, Set.mem_iUnion, not_exists,
      Set.mem_ofPred_eq, allProjectionDifferences]
    constructor
    · intro h z hz
      have : ω ∈ (bad z)ᶜ := h z hz
      simpa only [hgood z, Set.mem_ofPred_eq] using this
    · intro h z hz
      have : ω ∈ (bad z)ᶜ := by
        simpa only [hgood z, Set.mem_ofPred_eq] using h z hz
      exact this
  have hsharp : 1-((differenceSet X).card : ℝ)*p ≤
      μ.real {ω | allProjectionDifferences n m (E ω) ε X} := by
    rw [← hgoodAll, probReal_compl_eq_one_sub hbadAllMeas]
    linarith
  have hcardreal : ((differenceSet X).card : ℝ) ≤ (N : ℝ)^2 := by exact_mod_cast hcard
  have hweaken : 1-(N : ℝ)^2*p ≤ 1-((differenceSet X).card : ℝ)*p := by
    nlinarith [mul_le_mul_of_nonneg_right hcardreal hp]
  refine ⟨hcard,hsingle,hevent,hweaken,hsharp,?_⟩
  intro hdim
  have habsorb : (N : ℝ)^2*p ≤ 2*Real.exp (-(c*ε^2*(m : ℝ)/2)) := by
    have h := log_union_absorption hc hε hN hdim
    simpa only [p, show (c/2)*ε^2*(m : ℝ)=c*ε^2*(m : ℝ)/2 by ring] using h
  have hfinal : 1-2*Real.exp (-(c*ε^2*(m : ℝ)/2)) ≤
      μ.real {ω | allProjectionDifferences n m (E ω) ε X} := by
    linarith [hweaken.trans hsharp]
  exact ⟨hfinal,by rw [hevent]; exact hfinal⟩

end NumStability.HDP.Contract.JohnsonLindenstraussUnionBound.ProofSupport

namespace NumStability.HDP.Contract.JohnsonLindenstraussUnionBound

/-- Johnson–Lindenstrauss lemma by a union bound over differences, with absolute constants. -/
theorem contract : johnsonLindenstraussUnionBoundStatement.{u} :=
  ProofSupport.johnson_lindenstrauss_union_bound

end NumStability.HDP.Contract.JohnsonLindenstraussUnionBound
