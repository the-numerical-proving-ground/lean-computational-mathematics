import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual finite-product laws for partial coordinate swaps

Swapping the same selected coordinates between two independent
copies preserves their ACTUAL product measure. This is proved by the pinned
arrow/product measurable equivalence and actual coordinatewise product swap,
not supplied as a distributional or concentration profile. The actual integral
identity is the Fubini/change-of-variables ingredient for a finite-box estimate.
Arbitrary finite coordinate sets, empty coordinates and arbitrary sigma-finite
coordinate measures are included; no norm or topology instance is installed.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Function
namespace NumStability.MeasureTheory.FiniteProductCoordinateSwap

/-- Exchange exactly the coordinates selected by p between the two tuples. -/
def pairSwap {ι α : Type*} (p : ι → Prop) [DecidablePred p]
    (z : (ι → α) × (ι → α)) : (ι → α) × (ι → α) :=
  (fun i => if p i then z.2 i else z.1 i,
   fun i => if p i then z.1 i else z.2 i)

/-- The literal coordinate exchange is its own inverse, including the empty tuple. -/
theorem pairSwap_involutive {ι α : Type*} (p : ι → Prop) [DecidablePred p] :
    Involutive (pairSwap (α := α) p) := by
  intro z
  apply Prod.ext <;> funext i <;> by_cases hi : p i <;> simp only [pairSwap, hi, ite_true, ite_false]

/-- The actual two-copy product measure is preserved by partial coordinate
exchange. The same coordinate law on the two copies is the only law input. -/
theorem measurePreserving_pairSwap {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (pairSwap (α := α) p) ((Measure.pi μ).prod (Measure.pi μ))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  let A := MeasurableEquiv.arrowProdEquivProdArrow α α ι
  let S : (ι → α × α) → (ι → α × α) := fun z i => if p i then (z i).swap else z i
  have hA : MeasurePreserving A (Measure.pi fun i => (μ i).prod (μ i))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    measurePreserving_arrowProdEquivProdArrow α α ι μ μ
  have hcoord (i : ι) :
      MeasurePreserving (fun z : α × α => if p i then z.swap else z)
        ((μ i).prod (μ i)) ((μ i).prod (μ i)) := by
    by_cases hi : p i
    · simpa only [hi, ite_true] using (Measure.measurePreserving_swap (μ := μ i) (ν := μ i))
    · simpa only [hi, ite_false] using! (MeasurePreserving.id ((μ i).prod (μ i)))
  have hS : MeasurePreserving S (Measure.pi fun i => (μ i).prod (μ i))
      (Measure.pi fun i => (μ i).prod (μ i)) :=
    measurePreserving_pi (fun i => (μ i).prod (μ i)) (fun i => (μ i).prod (μ i)) hcoord
  have h := hA.comp (hS.comp (MeasurePreserving.symm A hA))
  have he : pairSwap (α := α) p = A ∘ S ∘ A.symm := by
    funext z
    apply Prod.ext <;> funext i <;> by_cases hi : p i <;>
      simp only [pairSwap, A, S, Function.comp_def,
        MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hi, ite_true, ite_false] <;> rfl
  rw [he]
  exact h

/-- Genuine product-measure change of variables for every actual Bochner
integrand, without any supplied coordinate-independence callback. -/
theorem integral_pairSwap {ι α F : Type*} [Fintype ι] [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (p : ι → Prop) [DecidablePred p]
    (f : ((ι → α) × (ι → α)) → F) :
    (∫ z, f (pairSwap p z) ∂(Measure.pi μ).prod (Measure.pi μ)) =
      ∫ z, f z ∂(Measure.pi μ).prod (Measure.pi μ) := by
  have h := measurePreserving_pairSwap μ p
  let e := MeasurableEquiv.ofInvolutive (pairSwap (α := α) p)
    (pairSwap_involutive p) h.measurable
  exact h.integral_comp e.measurableEmbedding f

end NumStability.MeasureTheory.FiniteProductCoordinateSwap
