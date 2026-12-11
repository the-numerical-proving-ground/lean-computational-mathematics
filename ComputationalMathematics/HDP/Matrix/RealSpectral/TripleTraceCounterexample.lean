import ComputationalMathematics.HDP.Matrix.RealSpectral.GoldenThompson
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# A real symmetric triple violating the naive trace-exponential inequality

Rational orthogonal eigenbases yield three strictly positive spectral
exponentials whose ordered product has negative trace. The exponential of
the sum is diagonal with positive trace.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix.Norms.L2Operator
namespace NumStability.HDP.Matrix.RealSpectral.TripleTraceCounterexample

/-- The constant `Real.log 17`. -/
def ell : ℝ := Real.log 17
/-- The eigenvalues `ell` and `0` shared by `A`, `B` and `C`. -/
def lam : Fin 2 → ℝ := ![ell, 0]
/-- The diagonal matrix with entries `ell` and `0`. -/
def A : RealMatrix 2 := !![ell,0;0,0]
/-- The matrix `ell` times the orthogonal projection onto the line spanned by `(3, 4)`. -/
def B : RealMatrix 2 := !![9*ell/25,12*ell/25;12*ell/25,16*ell/25]
/-- The matrix `ell` times the orthogonal projection onto the line spanned by `(3, -4)`. -/
def C : RealMatrix 2 := !![9*ell/25,-12*ell/25;-12*ell/25,16*ell/25]
/-- The identity matrix, an orthogonal eigenbasis of `A`. -/
def UA : RealMatrix 2 := !![1,0;0,1]
/-- The rotation with first column `(3/5, 4/5)`, an orthogonal eigenbasis of `B`. -/
def UB : RealMatrix 2 := !![(3/5:ℝ),-4/5;4/5,3/5]
/-- The rotation with first column `(-3/5, 4/5)`, an orthogonal eigenbasis of `C`. -/
def UC : RealMatrix 2 := !![(-3/5:ℝ),-4/5;4/5,-3/5]
/-- The matrix exponential of `A`, written explicitly. -/
def EA : RealMatrix 2 := !![17,0;0,1]
/-- The matrix exponential of `B`, written explicitly. -/
def EB : RealMatrix 2 := !![(169/25:ℝ),192/25;192/25,281/25]
/-- The matrix exponential of `C`, written explicitly. -/
def EC : RealMatrix 2 := !![(169/25:ℝ),-192/25;-192/25,281/25]
/-- The diagonal entries of the diagonal matrix `A + B + C`. -/
def lamSum : Fin 2 → ℝ := ![43*ell/25,32*ell/25]
/-- The matrix exponential of `A + B + C`, a diagonal matrix. -/
def ES : RealMatrix 2 := !![Real.exp (43*ell/25),0;0,Real.exp (32*ell/25)]

lemma data_A : RawSpectralData A lam UA := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro i j; fin_cases i <;> fin_cases j <;>
    norm_num [A,lam,UA,Fin.sum_univ_two]

lemma data_B : RawSpectralData B lam UB := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro i j; fin_cases i <;> fin_cases j <;>
    norm_num [B,lam,UB,Fin.sum_univ_two] <;> ring_nf

lemma data_C : RawSpectralData C lam UC := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro i j; fin_cases i <;> fin_cases j <;>
    norm_num [C,lam,UC,Fin.sum_univ_two] <;> ring_nf

lemma data_sum : RawSpectralData (A+B+C) lamSum UA := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro i j; fin_cases i <;> fin_cases j <;>
    norm_num [A,B,C,lamSum,UA,Matrix.add_apply,Fin.sum_univ_two] <;> ring_nf

lemma image_A : RawSpectralImage A Real.exp EA := by
  refine ⟨lam,UA,data_A,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [EA,RawSpectralSum,lam,UA,ell,Fin.sum_univ_two,
      Real.exp_log (by norm_num : (0:ℝ)<17)]

lemma image_B : RawSpectralImage B Real.exp EB := by
  refine ⟨lam,UB,data_B,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [EB,RawSpectralSum,lam,UB,ell,Fin.sum_univ_two,
      Real.exp_log (by norm_num : (0:ℝ)<17)]

lemma image_C : RawSpectralImage C Real.exp EC := by
  refine ⟨lam,UC,data_C,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [EC,RawSpectralSum,lam,UC,ell,Fin.sum_univ_two,
      Real.exp_log (by norm_num : (0:ℝ)<17)]

lemma image_sum : RawSpectralImage (A+B+C) Real.exp ES := by
  refine ⟨lamSum,UA,data_sum,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ES,RawSpectralSum,lamSum,UA,Fin.sum_univ_two]

lemma product_trace : Matrix.trace (EA*EB*EC) = (-99054/625:ℝ) := by
  norm_num [EA,EB,EC,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]

lemma sum_trace_positive : 0 < Matrix.trace ES := by
  simp only [ES,Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.of_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  positivity

/-- A fully explicit triple of genuine real spectral exponentials with reversed trace inequality. -/
theorem strict_reverse : Matrix.trace (EA*EB*EC) < Matrix.trace ES := by
  rw [product_trace]
  exact lt_trans (by norm_num) sum_trace_positive

/-- The counterexample uses the ordinary real matrix exponential. -/
theorem normed_exp_strict_reverse :
    Matrix.trace (NormedSpace.exp A * NormedSpace.exp B * NormedSpace.exp C) <
      Matrix.trace (NormedSpace.exp (A+B+C)) := by
  rw [← rawSpectralImage_exp_eq_exp image_A, ← rawSpectralImage_exp_eq_exp image_B,
    ← rawSpectralImage_exp_eq_exp image_C, ← rawSpectralImage_exp_eq_exp image_sum]
  exact strict_reverse

/-- Pad the fixed triple with zero matrices, preserving its ordered products. -/
def matrices (r : ℕ) : List (RealMatrix 2) := [A,B,C] ++ List.replicate r 0

lemma matrices_length (r : ℕ) : (matrices r).length = 3+r := by
  simp [matrices]
  omega

lemma matrices_symmetric (r : ℕ) : ∀ X ∈ matrices r, RawSymmetric X := by
  intro X hX
  rcases List.mem_append.mp hX with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact data_A.1
    · exact data_B.1
    · exact data_C.1
  · have hx : X = 0 := (List.mem_replicate.mp h).2
    subst X
    intro i j
    rfl

lemma matrices_sum (r : ℕ) : (matrices r).sum = A+B+C := by
  simp [matrices,List.sum_replicate,add_assoc]

lemma matrices_exp_product (r : ℕ) :
    ((matrices r).map NormedSpace.exp).prod =
      NormedSpace.exp A * NormedSpace.exp B * NormedSpace.exp C := by
  simp [matrices,List.prod_replicate,mul_assoc]

/-- Failure occurs at every number of factors at least three. -/
theorem counterexample_every_length (k : ℕ) (hk : 3 ≤ k) :
    ∃ xs : List (RealMatrix 2), xs.length = k ∧
      (∀ X ∈ xs, RawSymmetric X) ∧
      Matrix.trace ((xs.map NormedSpace.exp).prod) < Matrix.trace (NormedSpace.exp xs.sum) := by
  refine ⟨matrices (k-3), ?_, matrices_symmetric (k-3), ?_⟩
  · rw [matrices_length]
    omega
  · rw [matrices_exp_product,matrices_sum]
    exact normed_exp_strict_reverse

private lemma spectral_images_exist {n : ℕ} (xs : List (RealMatrix n))
    (hs : ∀ X ∈ xs, RawSymmetric X) :
    ∃ ys : List (RealMatrix n), List.Forall₂ (fun X E => RawSpectralImage X Real.exp E) xs ys := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons X xs ih =>
    obtain ⟨E,hE,_⟩ := existsUnique_spectralImage n X Real.exp (hs X (by simp))
    obtain ⟨ys,hys⟩ := ih (fun Y hY => hs Y (by simp [hY]))
    exact ⟨E::ys,.cons hE hys⟩

private lemma symmetric_sum {n : ℕ} (xs : List (RealMatrix n))
    (hs : ∀ X ∈ xs, RawSymmetric X) : RawSymmetric xs.sum := by
  induction xs with
  | nil => intro i j; rfl
  | cons X xs ih =>
    have hX := hs X (by simp)
    have hxs := ih (fun Y hY => hs Y (by simp [hY]))
    intro i j
    change X i j + xs.sum i j = X j i + xs.sum j i
    rw [hX i j,hxs i j]

private lemma images_eq_exp_map {n : ℕ} {xs ys : List (RealMatrix n)}
    (h : List.Forall₂ (fun X E => RawSpectralImage X Real.exp E) xs ys) :
    ys = xs.map NormedSpace.exp := by
  induction h with
  | nil => rfl
  | cons hXY _ ih =>
    simp only [List.map_cons]
    rw [rawSpectralImage_exp_eq_exp hXY,ih]

/-- All required real spectral images exist, and every realization gives strict failure. -/
theorem counterexample_every_length_spectral (k : ℕ) (hk : 3 ≤ k) :
    ∃ xs : List (RealMatrix 2), xs.length = k ∧ (∀ X ∈ xs, RawSymmetric X) ∧
      (∃ ys : List (RealMatrix 2), ∃ ES : RealMatrix 2,
        List.Forall₂ (fun X E => RawSpectralImage X Real.exp E) xs ys ∧
          RawSpectralImage xs.sum Real.exp ES) ∧
      (∀ (ys : List (RealMatrix 2)) (ES : RealMatrix 2),
        List.Forall₂ (fun X E => RawSpectralImage X Real.exp E) xs ys →
        RawSpectralImage xs.sum Real.exp ES → Matrix.trace ys.prod < Matrix.trace ES) := by
  obtain ⟨xs,hLen,hs,hStrict⟩ := counterexample_every_length k hk
  refine ⟨xs,hLen,hs,?_,?_⟩
  · obtain ⟨ys,hys⟩ := spectral_images_exist xs hs
    obtain ⟨ES,hES,_⟩ := existsUnique_spectralImage 2 xs.sum Real.exp (symmetric_sum xs hs)
    exact ⟨ys,ES,hys,hES⟩
  · intro ys ES hys hES
    rw [images_eq_exp_map hys,rawSpectralImage_exp_eq_exp hES]
    exact hStrict

end NumStability.HDP.Matrix.RealSpectral.TripleTraceCounterexample
