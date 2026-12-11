import ComputationalMathematics.HDP.Probability.FiniteGaussianDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import ComputationalMathematics.Analysis.TestMatrices.Gaussian.GaussianOrthogonal
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Rectangular standard Gaussian matrix laws

The full joint law is the finite row-by-column product of genuine N(0,1)
probabilities. Flattening, transposition and fixed orthogonal left multiplication
preserve that law, including empty row and column index sets. The full-law
identity also applies to arbitrary measurable realizations.

Independent Gaussian columns have full column rank almost surely whenever
m ≤ n. The proof uses the existing finite Gaussian density and the nullity of
proper linear subspaces. Matrix images are literal Euclidean linear-map ranges;
orthogonal covariance and dimension preservation hold at every matrix.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace NumStability.HDP.Matrix.Gaussian

/-- Real `n × m` matrices. -/
abbrev RealMatrix (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ

/-- The product σ-algebra on real matrices, viewed as functions of their entries. -/
local instance matrixMeasurableSpace (n m : ℕ) : MeasurableSpace (RealMatrix n m) :=
  MeasurableSpace.pi

/-- The full joint iid N(0,1) law of an n-by-m real matrix. -/
def law (n m : ℕ) : Measure (RealMatrix n m) :=
  Measure.pi (fun _ : Fin n => NumStability.standardGaussianVectorMeasure m)

instance law_isProbabilityMeasure (n m : ℕ) : IsProbabilityMeasure (law n m) := by
  change IsProbabilityMeasure
    (Measure.pi (fun _ : Fin n => NumStability.standardGaussianVectorMeasure m))
  infer_instance

/-- Flattening the nested matrix law gives the full entrywise product measure. -/
lemma map_uncurry (n m : ℕ) :
    (law n m).map (MeasurableEquiv.curry (Fin n) (Fin m) ℝ).symm =
      Measure.pi (fun _ : Fin n × Fin m => gaussianReal 0 1) := by
  simpa only [Measure.infinitePi_eq_pi, law,
    NumStability.standardGaussianVectorMeasure] using
    (Measure.infinitePi_map_curry_symm (fun _ : Fin n =>
      fun _ : Fin m => gaussianReal 0 1))

/-- Literal finite-coordinate measurability of matrix transpose. -/
lemma measurable_transpose (n m : ℕ) :
    Measurable (Matrix.transpose : RealMatrix n m → RealMatrix m n) :=
  Measurable.of_eval fun j => Measurable.of_eval fun i =>
    (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Transposition preserves the complete iid matrix law with the dimensions swapped. -/
lemma map_transpose (n m : ℕ) :
    (law n m).map Matrix.transpose = law m n := by
  let c := MeasurableEquiv.curry (Fin n) (Fin m) ℝ
  let d := MeasurableEquiv.curry (Fin m) (Fin n) ℝ
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin n => ℝ)
    (Equiv.prodComm (Fin n) (Fin m))
  apply d.symm.measurableEmbedding.map_injective
  have hd : (law m n).map d.symm =
      Measure.pi (fun _ : Fin m × Fin n => gaussianReal 0 1) := map_uncurry m n
  rw [Measure.map_map d.symm.measurable (measurable_transpose n m), hd]
  have hcomp : d.symm ∘ Matrix.transpose = e ∘ c.symm := by
    funext A p
    rfl
  rw [hcomp, ← Measure.map_map e.measurable c.symm.measurable, map_uncurry]
  exact Measure.pi_map_piCongrLeft (Equiv.prodComm (Fin n) (Fin m))
    (fun _ : Fin m × Fin n => gaussianReal 0 1)

/-- Applying one fixed orthogonal transformation independently to each row. -/
lemma map_row_action (n m : ℕ) (U : Matrix.orthogonalGroup (Fin m) ℝ) :
    (law n m).map (fun A i => Matrix.mulVec
      (U : Matrix (Fin m) (Fin m) ℝ) (A i)) = law n m := by
  have hm : ∀ _ : Fin n, AEMeasurable
      (fun x : Fin m → ℝ => Matrix.mulVec (U : Matrix (Fin m) (Fin m) ℝ) x)
      (NumStability.standardGaussianVectorMeasure m) := fun _ => (by fun_prop)
  have hmap := Measure.pi_map_pi
    (μ := fun _ : Fin n => NumStability.standardGaussianVectorMeasure m)
    (f := fun _ : Fin n => fun x : Fin m → ℝ =>
      Matrix.mulVec (U : Matrix (Fin m) (Fin m) ℝ) x) hm
  unfold law
  simpa only [NumStability.standardGaussianVectorMeasure_map_orthogonalGroup] using! hmap

/-- Fixed O(n) left multiplication preserves the full n-by-m iid Gaussian law. -/
theorem map_left_orthogonal (n m : ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (law n m).map (fun A => (U : Matrix (Fin n) (Fin n) ℝ) * A) = law n m := by
  let f : RealMatrix m n → RealMatrix m n :=
    fun A j => Matrix.mulVec (U : Matrix (Fin n) (Fin n) ℝ) (A j)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have heq : (fun A : RealMatrix n m => (U : Matrix (Fin n) (Fin n) ℝ) * A) =
      Matrix.transpose ∘ f ∘ Matrix.transpose := by
    funext A
    ext i j
    rfl
  calc
    _ = (((law n m).map Matrix.transpose).map f).map Matrix.transpose := by
      rw [Measure.map_map (measurable_transpose m n) hf,
        Measure.map_map ((measurable_transpose m n).comp hf) (measurable_transpose n m), heq]
      rfl
    _ = law n m := by
      have hrow : (law m n).map f = law m n := map_row_action m n U
      rw [map_transpose, hrow, map_transpose]

/-- The same full-law invariance for every realization on an arbitrary probability space. -/
theorem hasLaw_left_orthogonal {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {n m : ℕ} {G : Ω → RealMatrix n m}
    (hG : HasLaw G (law n m) P) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    HasLaw (fun ω => (U : Matrix (Fin n) (Fin n) ℝ) * G ω) (law n m) P := by
  have hMeas : Measurable (fun A : RealMatrix n m =>
      (U : Matrix (Fin n) (Fin n) ℝ) * A) := by
    change Measurable (fun A : RealMatrix n m => fun i j =>
      ∑ k : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i k * A k j)
    exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      Finset.measurable_sum _ fun k _ =>
        measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply k))
  have hfixed : HasLaw (fun A : RealMatrix n m =>
      (U : Matrix (Fin n) (Fin n) ℝ) * A) (law n m) (law n m) :=
    ⟨hMeas.aemeasurable, map_left_orthogonal n m U⟩
  exact hfixed.fun_comp hG

/-- Pointwise orthogonal covariance of the actual matrix image, even at deficient rank. -/
theorem image_left (n m : ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : RealMatrix n m) :
    LinearMap.range (Matrix.toEuclideanLin ((U : Matrix (Fin n) (Fin n) ℝ) * A)) =
      (LinearMap.range (Matrix.toEuclideanLin A)).map (Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [Matrix.toLpLin_mul_same, LinearMap.range_comp]

/-- Orthogonal multiplication preserves actual image dimension at every outcome. -/
theorem finrank_image_left (n m : ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : RealMatrix n m) :
    Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin ((U : Matrix (Fin n) (Fin n) ℝ) * A))) =
      Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) := by
  rw [image_left]
  exact (NumStability.orthogonalGroupEuclideanLinearIsometryEquiv n U).toLinearEquiv.finrank_map_eq _

/-- Existing finite Gaussian density supplies genuine absolute continuity. -/
lemma vector_absolutelyContinuous (n : ℕ) :
    NumStability.standardGaussianVectorMeasure n ≪ (volume : Measure (Fin n → ℝ)) := by
  have h := NumStability.HDP.Probability.pi_gaussianReal_eq_withDensity
    (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (1 : ℝ≥0)) (by simp)
  unfold NumStability.standardGaussianVectorMeasure
  rw [h]
  exact withDensity_absolutelyContinuous _ _

/-- A fixed proper coordinate subspace has zero standard Gaussian mass. -/
lemma vector_submodule_null (n : ℕ) (S : Submodule ℝ (Fin n → ℝ)) (hS : S ≠ ⊤) :
    NumStability.standardGaussianVectorMeasure n S = 0 := by
  apply vector_absolutelyContinuous n
  exact Measure.addHaar_submodule volume S hS

/-- A full independent Gaussian vector family is almost surely linearly independent. -/
theorem ae_linearIndependent_vectors (n : ℕ) :
    ∀ (m : ℕ), m ≤ n →
      ∀ᵐ V ∂law m n, LinearIndependent ℝ V := by
  intro m
  induction m with
  | zero =>
    intro _
    filter_upwards [] with V
    exact linearIndependent_empty_type
  | succ m ih =>
    intro hmn
    let μ := NumStability.standardGaussianVectorMeasure n
    let ν := law m n
    let : IsProbabilityMeasure μ :=
      NumStability.standardGaussianVectorMeasure_isProbabilityMeasure n
    let : IsProbabilityMeasure ν := law_isProbabilityMeasure m n
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (m + 1) => Fin n → ℝ) (0 : Fin (m + 1))
    have hcons : Measurable (fun p : (Fin n → ℝ) × (Fin m → Fin n → ℝ) =>
        (Fin.cons p.1 p.2 : Fin (m + 1) → Fin n → ℝ)) := by
      apply Measurable.of_eval
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using measurable_fst
      · simpa using! (measurable_pi_apply j).comp measurable_snd
    have hmeas : MeasurableSet {p : (Fin n → ℝ) × (Fin m → Fin n → ℝ) |
        LinearIndependent ℝ (Fin.cons p.1 p.2)} :=
      isOpen_setOfPred_linearIndependent.measurableSet.preimage hcons
    have hgood : ∀ᵐ V ∂ν, ∀ᵐ x ∂μ, LinearIndependent ℝ (Fin.cons x V) := by
      filter_upwards [ih (Nat.le_of_succ_le hmn)] with V hV
      have hS : Submodule.span ℝ (Set.range V) ≠ ⊤ := by
        intro htop
        have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range V)) ≤ m := by
          simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℝ) V
        rw [htop, finrank_top, Module.finrank_fin_fun] at hdim
        omega
      have hnull := vector_submodule_null n (Submodule.span ℝ (Set.range V)) hS
      have hnot : ∀ᵐ x ∂μ, x ∉ Submodule.span ℝ (Set.range V) :=
        (ae_iff.mpr (by simpa using hnull))
      filter_upwards [hnot] with x hx
      exact hV.finCons hx
    have hprod : ∀ᵐ p ∂μ.prod ν, LinearIndependent ℝ (Fin.cons p.1 p.2) :=
      (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr hgood)
    have hsplit := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => μ) (0 : Fin (m + 1))
    have hprod' : ∀ᵐ V ∂(law (m + 1) n).map e,
        LinearIndependent ℝ (Fin.cons V.1 V.2) := by
      change ∀ᵐ V ∂(Measure.pi (fun _ : Fin (m + 1) => μ)).map e, _
      rw [hsplit.map_eq]
      exact hprod
    have hback := (ae_map_iff e.measurable.aemeasurable hmeas).mp hprod'
    simpa [e, MeasurableEquiv.piFinSuccAbove, Fin.cons_self_tail] using hback

/-- Full column rank of the actual Gaussian matrix, with no rank assumption. -/
theorem ae_finrank_image (n m : ℕ) (hmn : m ≤ n) :
    ∀ᵐ A ∂law n m, Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) = m := by
  have hLI := ae_linearIndependent_vectors n m hmn
  rw [← map_transpose n m] at hLI
  have hcols := (ae_map_iff (measurable_transpose n m).aemeasurable
    isOpen_setOfPred_linearIndependent.measurableSet).mp hLI
  filter_upwards [hcols] with A hA
  have hRank : A.rank = m := by
    change Module.finrank ℝ (LinearMap.range A.mulVecLin) = m
    rw [Matrix.range_mulVecLin]
    simpa using! finrank_span_eq_card hA
  have hEuclidean := A.rank_eq_finrank_range_toLin
    (PiLp.basisFun 2 ℝ (Fin n)) (PiLp.basisFun 2 ℝ (Fin m))
  exact hEuclidean.symm.trans hRank

end NumStability.HDP.Matrix.Gaussian
