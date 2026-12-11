import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianStabilizerQuotient.Signature

/-!
# The Grassmannian as a quotient of `SO(n)` by a stabilizer: proof

The geometry comes from `NumStability.HDP.RealSubspace.SpecialOrthogonalQuotient` and the
related orbit, stabilizer and block modules. At the endpoint ranks every function of a
random subspace is constant. The concentration transfer is
`ProfileTransfer.conditional_full_law_mean_profile_transfer`, applied after noting that a
finite `ψ₂` bound on `SO(n)` gives sub-Gaussianity.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Geometry.SpecialOrthogonal
open NumStability.HDP.RealSubspace
open NumStability.HDP.RealSubspace.SpecialOrthogonalOrbit
open NumStability.HDP.RealSubspace.SpecialOrthogonalStabilizer
open NumStability.HDP.RealSubspace.SpecialOrthogonalBlocks
open NumStability.HDP.RealSubspace.SpecialOrthogonalQuotient
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
namespace NumStability.HDP.Contract.GrassmannianStabilizerQuotient
attribute [local instance] soMetric soMeasurable grassMetric grassMeasurable blockMeasurable

private theorem rank_zero_unique (n : ℕ) (E F : Grassmannian n 0) : E = F := by
  apply Subtype.ext
  exact (CanonicalLaw.rank_zero_eq_bot n E).trans (CanonicalLaw.rank_zero_eq_bot n F).symm

private theorem rank_full_unique (n : ℕ) (E F : Grassmannian n n) : E = F := by
  apply Subtype.ext
  exact (CanonicalLaw.rank_full_eq_top n E).trans (CanonicalLaw.rank_full_eq_top n F).symm

 theorem contract : Statement.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn m hmn
    refine ⟨coordinateEmbedding_injective n m hmn, range_coordinateEmbedding n m hmn,
      mem_coordinateStabilizer n m hmn, reference_orbit_surjective n m hn hmn, ?_, ?_,
      literal_block_quotient_full_join n m hn hmn, orbit_intrinsic_measurable n m hmn,
      map_soHaar_orbit_intrinsic n m hn hmn, ?_⟩
    · intro A B
      exact orbit_fiber_iff_block_image n m hmn A B
    · intro A B
      change _ ↔ (QuotientGroup.mk A : Frobenius.SpecialOrthogonal n ⧸
        (coordinateEmbedding n m hmn).range) = QuotientGroup.mk B
      rw [range_coordinateEmbedding]
      exact orbit_fiber_iff_coset_eq n m hmn A B
    · intro A B
      exact rotate_projectionDistance_le_two_frobenius n A B (reference n m hmn).val
  · intro n _
    exact ⟨zero_rank_stabilizer_eq_top n, full_rank_stabilizer_eq_top n,
      rank_zero_unique n, rank_full_unique n, blockHaar_zero n, blockHaar_full n⟩
  · intro n _ m hmn hend Ω _ P _ E _ _ f _
    have heq : ∀ V W : Grassmannian n m, V = W := by
      rcases hend with hm | hm
      · subst m
        exact rank_zero_unique n
      · subst m
        exact rank_full_unique n
    let a := f (reference n m hmn)
    have hY : (fun o => f (E o)) = (fun _ : Ω => a) := by
      funext o
      exact congrArg f (heq (E o) (reference n m hmn))
    change Integrable (fun o => f (E o)) P ∧
      PsiTwoNorm P (fun o => f (E o) - ∫ z, f (E z) ∂P) = 0
    simp_rw [show ∀ o, f (E o) = a from congrFun hY]
    exact ⟨integrable_const a, by simp [PsiTwoNorm, psiTwoGauge_zero]⟩
  · intro C hC hSO
    have hSO' : ProfileTransfer.CanonicalSOMeanPsiTwoProfile C := by
      intro n hn g hne
      let : IsProbabilityMeasure (Frobenius.probabilityHaar n) :=
        Frobenius.probabilityHaar_isProbability n
      obtain ⟨hi, hb⟩ := hSO n hn g hne
      exact ⟨hi, isSubGaussian_iff_psiTwoNorm_finite.mpr
        (hb.trans_lt ENNReal.ofReal_lt_top), hb⟩
    have hbound := ProfileTransfer.conditional_full_law_mean_profile_transfer C hC.le hSO'
    intro n hn m hmn Ω _ P _ E hE hLaw f hne
    obtain ⟨hi, _, hb⟩ := hbound n hn m hmn Ω P E hE hLaw f hne
    exact ⟨hi, hb⟩

end NumStability.HDP.Contract.GrassmannianStabilizerQuotient
