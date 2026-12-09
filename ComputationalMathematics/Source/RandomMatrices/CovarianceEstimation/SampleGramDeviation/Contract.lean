import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.SubGaussianIsotropicRowSpectrum.Contract

/-!
# Sample Gram Deviation specification
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumStability.HDP.Contract

/-- the ordered SVD coefficients lie between
its extreme coefficients, and the simultaneous endpoint failure probability
has the printed constant, scale and exponent. -/
theorem sample_gram_deviation :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {m n : ℕ}
        (_hm : 0 < m)
        (A : Ω → Matrix (Fin m) (Fin (n + 1)) ℝ) {K : ℝ},
        1 ≤ K →
        (∀ i j, Measurable (fun ω => A ω i j)) →
        (∀ i j, MemLp (fun ω => A ω i j) 2 μ) →
        (∀ i j, ∫ ω, A ω i j ∂μ = 0) →
        (∀ i, NumStability.HDP.Vector.Isotropy.IsIsotropic μ
          (fun j ω => A ω i j)) →
        (∀ i, NumStability.HDP.Vector.SubGaussian.PsiTwoNorm μ
          (fun j ω => A ω i j) ≤ ENNReal.ofReal K) →
        iIndepFun (fun i ω => fun j => A ω i j) μ →
        ∀ {t : ℝ}, 0 ≤ t →
          ∀ (r : Ω → ℕ) (s : Ω → Fin (n + 1) → ℝ)
            (u : ∀ ω, Fin (r ω) → EuclideanSpace ℝ (Fin m))
            (v : ∀ ω, Fin (r ω) → EuclideanSpace ℝ (Fin (n + 1))),
            (∀ ω, NumStability.IsRealMatrixSVD (A ω) (r ω) (s ω) (u ω) (v ω)) →
          (∀ ω i,
              s ω (Fin.last n) ≤
                s ω i ∧
              s ω i ≤
                s ω ⟨0, Nat.succ_pos n⟩) ∧
            μ.real {ω |
              Real.sqrt (m : ℝ) -
                    C * K ^ 2 * (Real.sqrt (n + 1 : ℝ) + t) >
                  s ω (Fin.last n) ∨
                s ω ⟨0, Nat.succ_pos n⟩ >
                  Real.sqrt (m : ℝ) +
                    C * K ^ 2 * (Real.sqrt (n + 1 : ℝ) + t)} ≤
              2 * Real.exp (-(t ^ 2)) := by
  rcases sub_gaussian_isotropic_row_spectrum with ⟨C, hC, htail⟩
  refine ⟨C, hC, ?_⟩
  intro Ω instΩ μ instμ m n hm A K hK hMeas hLp hMean hIso hPsi hIndep t ht
    r s u v hSVD
  refine ⟨?_, htail hm A hK hMeas hLp hMean hIso hPsi hIndep ht r s u v hSVD⟩
  intro ω i
  exact ⟨(hSVD ω).singularValues_antitone (Fin.le_last i),
    (hSVD ω).singularValues_antitone (Fin.zero_le i)⟩

/--  for exhaustive coordinate SVD data and all unit scalar
marginals, retaining the coefficient ordering and simultaneous tail bound. -/
theorem sample_gram_deviation_explicit_svd :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {m n : ℕ}
        (_hm : 0 < m)
        (A : Ω → Matrix (Fin m) (Fin (n + 1)) ℝ) {K : ℝ},
        1 ≤ K →
        (∀ i j, Measurable (fun ω => A ω i j)) →
        (∀ i j, MemLp (fun ω => A ω i j) 2 μ) →
        (∀ i j, ∫ ω, A ω i j ∂μ = 0) →
        (∀ i, NumStability.HDP.Vector.Isotropy.IsIsotropic μ
          (fun j ω => A ω i j)) →
        (∀ i (z : Fin (n + 1) → ℝ), (∑ j, z j ^ 2) = 1 →
          NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ
            (fun ω ↦ ∑ j, A ω i j * z j) ≤ ENNReal.ofReal K) →
        iIndepFun (fun i ω => fun j => A ω i j) μ →
        ∀ {t : ℝ}, 0 ≤ t →
          ∀ (r : Ω → ℕ) (s : Ω → Fin (n + 1) → ℝ)
            (u : ∀ ω, Fin (r ω) → EuclideanSpace ℝ (Fin m))
            (v : ∀ ω, Fin (r ω) → EuclideanSpace ℝ (Fin (n + 1))),
            (∀ ω, NumStability.RealMatrixSVDExplicitFields
              (A ω) (r ω) (s ω) (u ω) (v ω)) →
          (∀ ω i, s ω (Fin.last n) ≤ s ω i ∧
              s ω i ≤ s ω ⟨0, Nat.succ_pos n⟩) ∧
            μ.real {ω |
              Real.sqrt (m : ℝ) -
                    C * K ^ 2 * (Real.sqrt (n + 1 : ℝ) + t) >
                  s ω (Fin.last n) ∨
                s ω ⟨0, Nat.succ_pos n⟩ >
                  Real.sqrt (m : ℝ) +
                    C * K ^ 2 * (Real.sqrt (n + 1 : ℝ) + t)} ≤
              2 * Real.exp (-(t ^ 2)) := by
  obtain ⟨C, hC, htail⟩ := sub_gaussian_isotropic_row_spectrum_explicit_svd
  refine ⟨C, hC, ?_⟩
  intro Ω instΩ μ instμ m n hm A K hK hMeas hLp hMean hIso hMarginal hIndep t ht
    r s u v hFields
  refine ⟨?_, htail hm A hK hMeas hLp hMean hIso hMarginal hIndep ht r s u v hFields⟩
  intro ω i
  have hSVD := NumStability.isRealMatrixSVD_iff_explicit_fields.mpr (hFields ω)
  exact ⟨hSVD.singularValues_antitone (Fin.le_last i),
    hSVD.singularValues_antitone (Fin.zero_le i)⟩

end NumStability.HDP.Contract
