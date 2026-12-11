import ComputationalMathematics.Geometry.Manifold.Sphere.RoundMetric
import ComputationalMathematics.Geometry.Manifold.CanonicalRiemannianDistance

/-!
# Actual round-sphere path length

The actual supplied round metric's path norm is the ambient norm of the
actual derivative of the inclusion-composed curve. The actual path integral
therefore equals the Euclidean arc-length integral, and actual chordal
distance bounds below every such length and the canonical path infimum.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace ENNReal
namespace NumStability.Geometry.Sphere.RoundPathLength
open NumStability.Geometry.Manifold.CanonicalRiemannianDistance
open NumStability.Geometry.Sphere.RoundMetric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d + 1)]

/-- Chain rule for the actual sphere inclusion and actual curve velocity. -/
theorem ambient_derivative {γ : ℝ → Metric.sphere (0 : V) 1} (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 d) γ t) :
    fderiv ℝ (fun r => (γ r : V)) t (1 : ℝ) =
      tangentEmbedding (d := d) (γ t) (mfderiv 𝓘(ℝ) (𝓡 d) γ t (1 : ℝ)) := by
  have h := mfderiv_comp_apply (E := ℝ) (E' := EuclideanSpace ℝ (Fin d)) (E'' := V)
    (I := 𝓘(ℝ)) (I' := 𝓡 d) (I'' := 𝓘(ℝ, V)) t
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)) hγ (1 : ℝ)
  simpa only [mfderiv_eq_fderiv, Function.comp_apply, tangentEmbedding] using! h

/-- Only the canonical path fiber norm is scoped; the model is unchanged. -/
theorem pathNorm_eq_ambient {γ : ℝ → Metric.sphere (0 : V) 1} (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 d) γ t) :
    letI : RiemannianBundle (fun p : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 d) p) :=
      ⟨(roundMetric (V := V) (d := d)).toRiemannianMetric⟩
    ‖mfderiv 𝓘(ℝ) (𝓡 d) γ t (1 : ℝ)‖ =
      ‖fderiv ℝ (fun r => (γ r : V)) t (1 : ℝ)‖ := by
  let : RiemannianBundle (fun p : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 d) p) :=
    ⟨(roundMetric (V := V) (d := d)).toRiemannianMetric⟩
  rw [norm_eq_sqrt_real_inner]
  change Real.sqrt ((roundMetric (V := V) (d := d)).inner (γ t)
    (mfderiv 𝓘(ℝ) (𝓡 d) γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) (𝓡 d) γ t (1 : ℝ))) = _
  rw [roundMetric_inner, ← ambient_derivative t hγ, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- The literal actual path integral is the actual Euclidean arc-length integral. -/
theorem canonicalPathELength_eq_ambient {γ : ℝ → Metric.sphere (0 : V) 1} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 d) 1 γ (Icc a b)) :
    canonicalPathELength (roundMetric (V := V) (d := d)) γ a b =
      ∫⁻ t in Icc a b, ENNReal.ofReal ‖fderiv ℝ (fun r => (γ r : V)) t (1 : ℝ)‖ := by
  let : RiemannianBundle (fun p : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 d) p) :=
    ⟨(roundMetric (V := V) (d := d)).toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 d) γ a b = _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, ← restrict_Ioo_eq_restrict_Icc]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hdiff := (hγ.mdifferentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).mdifferentiableAt
    (Icc_mem_nhds ht.1 ht.2)
  dsimp only
  rw [← ofReal_norm, pathNorm_eq_ambient t hdiff]

/-- Euclidean chord distance is bounded by each actual C1 sphere path length. -/
theorem chord_edist_le_length {γ : ℝ → Metric.sphere (0 : V) 1} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 d) 1 γ (Icc a b)) (hab : a ≤ b) :
    edist (γ a : V) (γ b : V) ≤
      canonicalPathELength (roundMetric (V := V) (d := d)) γ a b := by
  have hc : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, V) 1 (fun r => (γ r : V)) (Icc a b) :=
    contMDiff_coe_sphere.comp_contMDiffOn hγ
  have h := Manifold.riemannianEDist_le_pathELength hc rfl rfl hab
  rw [← IsRiemannianManifold.out] at h
  refine h.trans_eq ?_
  rw [canonicalPathELength_eq_ambient hγ, Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [mfderiv_eq_fderiv, eNorm_tangentSpace_vectorSpace, ofReal_norm]
  rfl

/-- The actual supplied-metric path infimum dominates ambient chord distance. -/
theorem chord_edist_le_canonicalEDist (x y : Metric.sphere (0 : V) 1) :
    edist (x : V) (y : V) ≤
      canonicalEDist (roundMetric (V := V) (d := d)) x y := by
  let : RiemannianBundle (fun p : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 d) p) :=
    ⟨(roundMetric (V := V) (d := d)).toRiemannianMetric⟩
  by_contra hn
  have hlt : Manifold.riemannianEDist (𝓡 d) x y < edist (x : V) (y : V) :=
    lt_of_not_ge hn
  obtain ⟨γ, h0, h1, hγ, hL⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
  have hbound := chord_edist_le_length hγ zero_le_one
  rw [h0, h1] at hbound
  exact (not_lt_of_ge hbound) hL

end NumStability.Geometry.Sphere.RoundPathLength
