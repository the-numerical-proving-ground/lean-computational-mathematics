import ComputationalMathematics.Geometry.Manifold.SmoothPartitionScalarDifferential
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothDifferentialBound

/-!
# Actual finite smooth gluing with a quantified metric differential error

Actual compact metric-unit tangent bounds give finite
bounds on the actual partition differentials. The exact centered-error identity
then bounds the derivative of the literal globally smooth weighted sum. The
original function being approximated is never differentiated. This is a gluing
lemma for actual finite local scalar data, not an assumed approximation family.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Topology Manifold ContDiff BigOperators
namespace NumStability.Geometry.Manifold.RiemannianSmoothPartitionGluing

open SmoothPartitionScalarDifferential RiemannianSmoothDifferentialBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ,E)) ∞ M] [CompactSpace M] [T2Space M] {k : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ,E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ,E)) p))

/-- Actual partition and metric geometry produce a finite positive H before
all local scalars. Their actual weighted sum is smooth, has value error <=δ,
and has metric differential bound R+Hδ. No derivative of f is required. -/
theorem exists_partition_gluing_bound
    (φ : SmoothPartitionOfUnity (Fin k) (𝓘(ℝ,E)) M univ) :
    ∃ H > (0 : ℝ), ∀ (f : M → ℝ) (h : Fin k → M → ℝ) (R δ : ℝ),
      0 ≤ R → 0 ≤ δ →
      (∀ i, ∀ p ∈ tsupport (φ i), ContMDiffAt (𝓘(ℝ,E)) 𝓘(ℝ) ∞ (h i) p) →
      (∀ i, ∀ p ∈ tsupport (φ i), |h i p-f p| ≤ δ) →
      (∀ i, ∀ p ∈ tsupport (φ i), ∀ v : E,
        |scalarDifferential (h i) p v| ≤ R*Real.sqrt (g.inner p v v)) →
      ContMDiff (𝓘(ℝ,E)) 𝓘(ℝ) ∞ (gluedScalar φ h) ∧
        (∀ p, |gluedScalar φ h p-f p| ≤ δ) ∧
        (∀ (p : M) (v : E), |scalarDifferential (gluedScalar φ h) p v| ≤
          (R+H*δ)*Real.sqrt (g.inner p v v)) := by
  classical
  choose C hC hCd using fun i : Fin k => exists_differential_bound g (φ i : M → ℝ) (φ i).contMDiff
  let H : ℝ := 1+∑ i, C i
  have hCs : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  have hH : 0 < H := by dsimp only [H]; linarith
  have hφD (i : Fin k) (p : M) (v : E) :
      |scalarDifferential (φ i) p v| ≤ C i*Real.sqrt (g.inner p v v) := by
    simpa only [scalarDifferential, Real.norm_eq_abs] using! hCd i p v
  have hsum (p : M) : (∑ i, φ i p) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_univ p)
  refine ⟨H,hH,?_⟩
  intro f h R δ hR hδ hh hval hD
  refine ⟨gluedScalar_contMDiff φ h hh, ?_, ?_⟩
  · intro p
    have he : (∑ i, φ i p*(h i p-f p)) = gluedScalar φ h p-f p := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, gluedScalar]
    rw [← he]
    calc
      _ ≤ ∑ i, |φ i p*(h i p-f p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, φ i p*δ := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hp : p ∈ tsupport (φ i)
        · rw [abs_mul, abs_of_nonneg (φ.nonneg i p)]
          exact mul_le_mul_of_nonneg_left (hval i p hp) (φ.nonneg i p)
        · have hz : φ i p = 0 := (notMem_tsupport_iff_eventuallyEq.mp hp).eq_of_nhds
          simp only [hz, zero_mul, abs_zero, le_refl]
      _ = δ := by rw [← Finset.sum_mul, hsum, one_mul]
  · intro p v
    let n : ℝ := Real.sqrt (g.inner p v v)
    have hn : 0 ≤ n := Real.sqrt_nonneg _
    rw [gluedScalar_differential_centered φ h hh p v (f p)]
    have hpiece (i : Fin k) :
        |φ i p*scalarDifferential (h i) p v+(h i p-f p)*scalarDifferential (φ i) p v| ≤
          φ i p*R*n+δ*C i*n := by
      by_cases hp : p ∈ tsupport (φ i)
      · calc
          _ ≤ |φ i p*scalarDifferential (h i) p v|+
              |(h i p-f p)*scalarDifferential (φ i) p v| := abs_add_le _ _
          _ ≤ φ i p*(R*n)+δ*(C i*n) := by
            apply add_le_add
            · rw [abs_mul, abs_of_nonneg (φ.nonneg i p)]
              exact mul_le_mul_of_nonneg_left (hD i p hp v) (φ.nonneg i p)
            · rw [abs_mul]
              exact mul_le_mul (hval i p hp) (hφD i p v) (abs_nonneg _) hδ
          _ = _ := by ring
      · have hz : (φ i : M → ℝ) =ᶠ[𝓝 p] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hp
        rw [hz.eq_of_nhds, scalarDifferential_eq_zero_of_zero_germ _ p v hz]
        simp only [zero_mul, mul_zero, add_zero, zero_add, abs_zero]
        exact mul_nonneg (mul_nonneg hδ (hC i).le) hn
    calc
      _ ≤ ∑ i, |φ i p*scalarDifferential (h i) p v+(h i p-f p)*scalarDifferential (φ i) p v| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (φ i p*R*n+δ*C i*n) := Finset.sum_le_sum (fun i _ => hpiece i)
      _ = (R+(∑ i, C i)*δ)*n := by
        calc
          _ = (∑ i, φ i p)*(R*n)+(∑ i, C i)*(δ*n) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
            congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
          _ = _ := by rw [hsum]; ring
      _ ≤ (R+H*δ)*n := by
        dsimp only [H]
        nlinarith [mul_nonneg hδ hn]

end NumStability.Geometry.Manifold.RiemannianSmoothPartitionGluing
