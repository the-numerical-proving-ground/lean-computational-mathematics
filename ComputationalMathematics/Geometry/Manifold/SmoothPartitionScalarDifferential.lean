import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Genuine scalar differential identities for actual finite smooth partitions

Actual finite smooth partition gluing is smooth whenever
the local scalars are smooth on the partition supports. Its actual derivative
is computed using the true product rule on those supports and literal zero germs
outside them. Centering the partition error uses the actual zero derivative sum,
without differentiating the original possibly nonsmooth scalar being approximated.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Topology Manifold ContDiff BigOperators
namespace NumStability.Geometry.Manifold.SmoothPartitionScalarDifferential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {k : ℕ}

/-- Actual scalar manifold differential in the original tangent carrier. -/
def scalarDifferential (f : M → ℝ) (p : M) (v : E) : ℝ :=
  id (α := ℝ) (mfderiv (𝓘(ℝ,E)) 𝓘(ℝ) f p v)

/-- Actual finite partition-weighted scalar sum. -/
def gluedScalar (φ : SmoothPartitionOfUnity (Fin k) (𝓘(ℝ,E)) M univ)
    (h : Fin k → M → ℝ) (p : M) : ℝ := ∑ i, φ i p*h i p

/-- Zero germs have zero true scalar differential, regardless of behavior elsewhere. -/
theorem scalarDifferential_eq_zero_of_zero_germ (f : M → ℝ) (p : M) (v : E)
    (hf : f =ᶠ[𝓝 p] (fun _ => 0)) : scalarDifferential f p v = 0 := by
  have hd := hf.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ))
  change (mfderiv (𝓘(ℝ,E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) v = 0
  rw [hd, mfderiv_const]
  rfl

/-- Actual supportwise smoothness suffices for genuinely global smooth gluing. -/
theorem gluedScalar_contMDiff (φ : SmoothPartitionOfUnity (Fin k) (𝓘(ℝ,E)) M univ)
    (h : Fin k → M → ℝ)
    (hh : ∀ i, ∀ p ∈ tsupport (φ i), ContMDiffAt (𝓘(ℝ,E)) 𝓘(ℝ) ∞ (h i) p) :
    ContMDiff (𝓘(ℝ,E)) 𝓘(ℝ) ∞ (gluedScalar φ h) := by
  simpa only [gluedScalar, finsum_eq_sum_of_fintype, smul_eq_mul] using! φ.contMDiff_finsum_smul hh

/-- Genuine product rule on the support and genuine zero germs off it give
one exact weighted differential identity at every original manifold point. -/
theorem weightedScalar_differential (φ : SmoothPartitionOfUnity (Fin k) (𝓘(ℝ,E)) M univ)
    (h : Fin k → M → ℝ)
    (hh : ∀ i, ∀ p ∈ tsupport (φ i), ContMDiffAt (𝓘(ℝ,E)) 𝓘(ℝ) ∞ (h i) p)
    (i : Fin k) (p : M) (v : E) :
    scalarDifferential (fun q => φ i q*h i q) p v =
      φ i p*scalarDifferential (h i) p v+h i p*scalarDifferential (φ i) p v := by
  by_cases hp : p ∈ tsupport (φ i)
  · have hd := (((φ i).contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt.mul
      ((hh i p hp).mdifferentiableAt (by simp)).hasMFDerivAt
    have he := congrArg (fun L : E →L[ℝ] ℝ => L v) hd.mfderiv
    simpa only [scalarDifferential, Pi.mul_apply, add_apply,
      smul_apply, smul_eq_mul] using! he
  · have hz : (φ i : M → ℝ) =ᶠ[𝓝 p] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hp
    have hv := hz.eq_of_nhds
    have hd := scalarDifferential_eq_zero_of_zero_germ (φ i) p v hz
    have hpz : (fun q => φ i q*h i q) =ᶠ[𝓝 p] (fun _ => 0) := by
      filter_upwards [hz] with q hq
      rw [hq, zero_mul]
    rw [scalarDifferential_eq_zero_of_zero_germ _ p v hpz, hv, hd]
    ring

/-- The exact finite partition differential sum vanishes. -/
theorem partition_scalarDifferential_sum_zero
    (φ : SmoothPartitionOfUnity (Fin k) (𝓘(ℝ,E)) M univ) (p : M) (v : E) :
    (∑ i, scalarDifferential (φ i) p v) = 0 := by
  have hfun : (∑ i : Fin k, (φ i : M → ℝ)) = (fun _ : M => (1 : ℝ)) := by
    funext q
    simpa only [Finset.sum_apply, finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_univ q)
  have hd := HasMFDerivAt.sum (t := Finset.univ)
    (fun i _ => ((φ i).contMDiff.mdifferentiable (by simp) p).hasMFDerivAt)
  rw [hfun] at hd
  let D : Fin k → E →L[ℝ] ℝ := fun i => mfderiv (𝓘(ℝ,E)) 𝓘(ℝ) (φ i) p
  have hm : (0 : E →L[ℝ] ℝ) = ∑ i, D i := by
    simpa only [mfderiv_const] using hd.mfderiv
  calc
    _ = ∑ i, D i v := rfl
    _ = (∑ i, D i) v := (sum_apply Finset.univ D v).symm
    _ = 0 := by rw [← hm]; rfl

/-- Exact centered-error differential identity; the centering scalar a is
arbitrary and is never differentiated. -/
theorem gluedScalar_differential_centered
    (φ : SmoothPartitionOfUnity (Fin k) (𝓘(ℝ,E)) M univ) (h : Fin k → M → ℝ)
    (hh : ∀ i, ∀ p ∈ tsupport (φ i), ContMDiffAt (𝓘(ℝ,E)) 𝓘(ℝ) ∞ (h i) p)
    (p : M) (v : E) (a : ℝ) :
    scalarDifferential (gluedScalar φ h) p v =
      ∑ i, (φ i p*scalarDifferential (h i) p v+(h i p-a)*scalarDifferential (φ i) p v) := by
  have hpiece (i : Fin k) : ContMDiff (𝓘(ℝ,E)) 𝓘(ℝ) ∞ (fun q => φ i q*h i q) := by
    simpa only [smul_eq_mul] using φ.contMDiff_smul (hh i)
  have hd := HasMFDerivAt.sum (t := Finset.univ)
    (fun i _ => ((hpiece i).mdifferentiable (by simp) p).hasMFDerivAt)
  have hfun : (∑ i : Fin k, fun q : M => φ i q*h i q) = gluedScalar φ h := by
    funext q
    simp only [gluedScalar, Finset.sum_apply]
  rw [hfun] at hd
  let D : Fin k → E →L[ℝ] ℝ := fun i => mfderiv (𝓘(ℝ,E)) 𝓘(ℝ) (fun q => φ i q*h i q) p
  have hm : (mfderiv (𝓘(ℝ,E)) 𝓘(ℝ) (gluedScalar φ h) p : E →L[ℝ] ℝ) = ∑ i, D i := hd.mfderiv
  have hsum : scalarDifferential (gluedScalar φ h) p v =
      ∑ i, scalarDifferential (fun q => φ i q*h i q) p v := by
    change (mfderiv (𝓘(ℝ,E)) 𝓘(ℝ) (gluedScalar φ h) p : E →L[ℝ] ℝ) v = ∑ i, D i v
    rw [hm]
    exact sum_apply Finset.univ D v
  rw [hsum]
  calc
    _ = ∑ i, (φ i p*scalarDifferential (h i) p v+h i p*scalarDifferential (φ i) p v) := by
      apply Finset.sum_congr rfl
      intro i _
      exact weightedScalar_differential φ h hh i p v
    _ = (∑ i, (φ i p*scalarDifferential (h i) p v+(h i p-a)*scalarDifferential (φ i) p v))+
        a*(∑ i, scalarDifferential (φ i) p v) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [partition_scalarDifferential_sum_zero, mul_zero, add_zero]

end NumStability.Geometry.Manifold.SmoothPartitionScalarDifferential
