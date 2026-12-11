import ComputationalMathematics.HDP.Matrix.Projection.HaarLaw
import ComputationalMathematics.HDP.Matrix.Projection.InvariantNorm
import ComputationalMathematics.HDP.Probability.FiniteUnion
import Mathlib.Tactic

/-!
# Johnson–Lindenstrauss bounds for invariant projection matrix laws

Scaled matrix projection maps, logarithmic N² absorption, invariant-law finite-pair JL; canonical Haar and dimension wrappers.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open NumStability.EuclideanProjection NumStability.RealProjection
open NumStability.HDP.Vector.Spherical NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Concentration

namespace NumStability.HDP.Matrix.Projection

/-- Numerical N² absorption in the source's probabilistic union bound. -/
lemma log_union_absorption {c ε : ℝ} (hc : 0<c) (hε : 0<ε)
    {N m : ℕ} (hN : 0<N)
    (hdim : (4/c/ε^2)*Real.log (N:ℝ)≤(m:ℝ)) :
    (N:ℝ)^2*(2*Real.exp (-(c*ε^2*(m:ℝ))))≤
      2*Real.exp (-((c/2)*ε^2*(m:ℝ))) := by
  have hNpos : 0<(N:ℝ) := by exact_mod_cast hN
  have habsorb : 2*Real.log (N:ℝ)≤(c/2)*ε^2*(m:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hdim (show 0≤(c/2)*ε^2 by positivity)
    calc
      2*Real.log (N:ℝ)=(c/2)*ε^2*((4/c/ε^2)*Real.log (N:ℝ)) := by field_simp; ring
      _ ≤ _ := h
  have hfactor : (N:ℝ)^2=Real.exp (2*Real.log (N:ℝ)) := by
    have h := Real.exp_nat_mul (Real.log (N:ℝ)) 2
    rw [Real.exp_log hNpos] at h
    simpa using h.symm
  calc
    (N:ℝ)^2*(2*Real.exp (-(c*ε^2*(m:ℝ))))=
        2*Real.exp (2*Real.log (N:ℝ)-c*ε^2*(m:ℝ)) := by
      rw [hfactor,Real.exp_sub]
      rw [div_eq_mul_inv,←Real.exp_neg]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      linarith

/-- The source's actual scaled orthogonal projection, as a real linear map. -/
def scaledHaarProjectionMap {n : ℕ} (I : Finset (Fin n)) (U : RealOrthogonalGroup n) :
    Euclidean n →ₗ[ℝ] Euclidean n :=
  Real.sqrt ((n:ℝ)/(I.card:ℝ)) • Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U)

/-- Pair distances under a scaled Haar projection equal the scaled projected difference norm. -/
lemma scaledHaarProjection_distance {n : ℕ} (I : Finset (Fin n)) (U : RealOrthogonalGroup n)
    (x y : Euclidean n) :
    ‖scaledHaarProjectionMap I U x-scaledHaarProjectionMap I U y‖=
      Real.sqrt ((n:ℝ)/(I.card:ℝ))*‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) (x-y)‖ := by
  rw [←map_sub]
  change ‖Real.sqrt ((n:ℝ)/(I.card:ℝ)) •
    Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) (x-y)‖=_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Each scaled Haar-projection pair distance depends continuously on the orthogonal draw. -/
lemma continuous_scaledHaarProjection_distance {n : ℕ} (I : Finset (Fin n)) (x y : Euclidean n) :
    Continuous (fun U : RealOrthogonalGroup n =>
      ‖scaledHaarProjectionMap I U x-scaledHaarProjectionMap I U y‖) := by
  simp_rw [scaledHaarProjection_distance]
  apply Continuous.mul continuous_const
  change Continuous (fun U : RealOrthogonalGroup n =>
    ‖WithLp.toLp 2 ((conjugatedCoordinateProjectionMatrix I U).mulVec (WithLp.ofLp (x-y)))‖)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n=>ℝ)).comp
    ((continuous_conjugatedCoordinateProjectionMatrix I).matrix_mulVec continuous_const)).norm

/-- Canonical Haar Johnson–Lindenstrauss theorem: the actual scaled rank-|I|
orthogonal projections preserve all distances of a fixed nonempty finite set
with the source's logarithmic target dimension and Gaussian failure bound.
This is a theorem for the constructed basis-independent Haar law; identifying
all invariant Grassmannian realizations remains a separate law-equivalence step. -/
theorem canonical_haar_johnson_lindenstrauss :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ (d : ℕ) (I : Finset (Fin (d+1))), I.Nonempty →
      ∀ (S : Finset (Euclidean (d+1))), S.Nonempty → ∀ ε : ℝ, 0<ε →
      (C/ε^2)*Real.log (S.card:ℝ)≤(I.card:ℝ) →
        1-2*Real.exp (-(c*ε^2*(I.card:ℝ)))≤
          (normalizedOrthogonalHaar (d+1)).real
            {U | ∀ x∈S, ∀ y∈S,
              (1-ε)*‖x-y‖≤‖scaledHaarProjectionMap I U x-scaledHaarProjectionMap I U y‖ ∧
              ‖scaledHaarProjectionMap I U x-scaledHaarProjectionMap I U y‖≤(1+ε)*‖x-y‖} := by
  classical
  obtain ⟨c,hc,htail⟩ := exists_haarProjection_fixedVector_tail
  refine ⟨4/c,c/2,div_pos (by norm_num) hc,div_pos hc (by norm_num),?_⟩
  intro d I hI S hS ε hε hdim
  let p := 2*Real.exp (-(c*ε^2*(I.card:ℝ)))
  let E : Euclidean (d+1) × Euclidean (d+1) → Set (RealOrthogonalGroup (d+1)) := fun xy=>
    {U | ‖scaledHaarProjectionMap I U xy.1-scaledHaarProjectionMap I U xy.2‖<(1-ε)*‖xy.1-xy.2‖ ∨
      (1+ε)*‖xy.1-xy.2‖<‖scaledHaarProjectionMap I U xy.1-scaledHaarProjectionMap I U xy.2‖}
  have hm : 0<(I.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr hI)
  have hn : 0<(d+1:ℝ) := by positivity
  let q := Real.sqrt ((d+1:ℝ)/(I.card:ℝ))
  let a := Real.sqrt ((I.card:ℝ)/(d+1))
  have hq : 0<q := by dsimp [q]; positivity
  have hqa : q*a=1 := by
    dsimp [q,a]
    rw [Real.sqrt_div hn.le,Real.sqrt_div hm.le]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn),ne_of_gt (Real.sqrt_pos.mpr hm)]
  have hsingle : ∀ xy∈S.product S, (normalizedOrthogonalHaar (d+1)).real (E xy)≤p := by
    intro xy hxy
    have hsub : E xy ⊆
        {U | ‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) (xy.1-xy.2)‖<
            (1-ε)*a*‖xy.1-xy.2‖ ∨
          (1+ε)*a*‖xy.1-xy.2‖<‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) (xy.1-xy.2)‖} := by
      intro U hU
      change _∨_ at hU ⊢
      rw [scaledHaarProjection_distance] at hU
      have hcancel (b : ℝ) : q*(b*a*‖xy.1-xy.2‖)=b*‖xy.1-xy.2‖ := by
        calc
          _ = (q*a)*(b*‖xy.1-xy.2‖) := by ring
          _ = _ := by rw [hqa]; ring
      rcases hU with hlo|hhi
      · left
        by_contra hnot
        have hnonneg := mul_nonneg hq.le (sub_nonneg.mpr (le_of_not_gt hnot))
        have hcan := hcancel (1-ε)
        simp only [Nat.cast_add,Nat.cast_one] at hlo
        change q*‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) (xy.1-xy.2)‖<(1-ε)*‖xy.1-xy.2‖ at hlo
        nlinarith
      · right
        by_contra hnot
        have hnonneg := mul_nonneg hq.le (sub_nonneg.mpr (le_of_not_gt hnot))
        have hcan := hcancel (1+ε)
        simp only [Nat.cast_add,Nat.cast_one] at hhi
        change (1+ε)*‖xy.1-xy.2‖<q*‖Matrix.toEuclideanLin (conjugatedCoordinateProjectionMatrix I U) (xy.1-xy.2)‖ at hhi
        nlinarith
    exact (measureReal_mono hsub).trans (htail d I (xy.1-xy.2) ε hε)
  let bad := ⋃ xy∈S.product S,E xy
  have hbound := NumStability.HDP.Probability.measureReal_biUnion_le (S.product S) E p
    (by dsimp [p]; positivity) hsingle
  have hcardNat : (S.product S).card=S.card^2 := by
    simpa only [pow_two] using! Finset.card_product S S
  have hcard : ((S.product S).card:ℝ)=(S.card:ℝ)^2 := by exact_mod_cast hcardNat
  rw [hcard] at hbound
  have hbad : (normalizedOrthogonalHaar (d+1)).real bad≤
      2*Real.exp (-((c/2)*ε^2*(I.card:ℝ))) :=
    hbound.trans (log_union_absorption hc hε (Finset.card_pos.mpr hS) hdim)
  have hEmeas (xy : Euclidean (d+1) × Euclidean (d+1)) : MeasurableSet (E xy) := by
    exact (measurableSet_lt (continuous_scaledHaarProjection_distance I xy.1 xy.2).measurable
      measurable_const).union
        (measurableSet_lt measurable_const
          (continuous_scaledHaarProjection_distance I xy.1 xy.2).measurable)
  have hBadMeas : MeasurableSet bad := (S.product S).measurableSet_biUnion (fun xy _=>hEmeas xy)
  have hgood : badᶜ={U | ∀ x∈S, ∀ y∈S,
      (1-ε)*‖x-y‖≤‖scaledHaarProjectionMap I U x-scaledHaarProjectionMap I U y‖ ∧
      ‖scaledHaarProjectionMap I U x-scaledHaarProjectionMap I U y‖≤(1+ε)*‖x-y‖} := by
    ext U
    constructor
    · intro hU x hx y hy
      have hnot : U∉E (x,y) := by
        intro hfail
        apply hU
        simp only [bad,Set.mem_iUnion]
        exact ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,hfail⟩
      exact ⟨le_of_not_gt (fun h=>hnot (Or.inl h)),le_of_not_gt (fun h=>hnot (Or.inr h))⟩
    · intro hU hbadU
      obtain ⟨xy,hxy,hfail⟩ := (show ∃ xy,xy∈S.product S∧U∈E xy by
        simpa only [bad,Set.mem_iUnion,exists_prop] using hbadU)
      have hxy' := Finset.mem_product.mp hxy
      have hgood' := hU xy.1 hxy'.1 xy.2 hxy'.2
      rcases hfail with hlo|hhi
      · exact not_lt_of_ge hgood'.1 hlo
      · exact not_lt_of_ge hgood'.2 hhi
  rw [←hgood,probReal_compl_eq_one_sub hBadMeas]
  linarith

/-- The canonical actual-projection probability theorem with the source's
natural-number dimensions explicit: n>0, 1≤m≤n, no rounding restriction,
arbitrary ε>0 and an arbitrary fixed nonempty finite point set. -/
theorem canonical_haar_jl_dimensions :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ n : ℕ, 0<n → ∀ m : ℕ, 0<m → ∀ hmn : m≤n,
      ∀ (S : Finset (Euclidean n)), S.Nonempty → ∀ ε : ℝ, 0<ε →
      (C/ε^2)*Real.log (S.card:ℝ)≤(m:ℝ) →
      let I:=firstCoordinates n m hmn
      1-2*Real.exp (-(c*ε^2*(m:ℝ)))≤
        (normalizedOrthogonalHaar n).real
          {U | ∀ x∈S, ∀ y∈S,
            (1-ε)*‖x-y‖≤‖scaledHaarProjectionMap I U x-scaledHaarProjectionMap I U y‖ ∧
            ‖scaledHaarProjectionMap I U x-scaledHaarProjectionMap I U y‖≤(1+ε)*‖x-y‖} := by
  obtain ⟨C,c,hC,hc,hJL⟩ := canonical_haar_johnson_lindenstrauss
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn m hm hmn S hS ε hε hdim
  cases n with
  | zero => omega
  | succ d =>
    dsimp only
    let I:=firstCoordinates (d+1) m hmn
    have hcard : I.card=m := firstCoordinates_card _ _ _
    have hI : I.Nonempty := Finset.card_pos.mp (by omega)
    have hdim' : (C/ε^2)*Real.log (S.card:ℝ)≤(I.card:ℝ) := by simpa only [hcard] using hdim
    have h := hJL d I hI S hS ε hε hdim'
    simpa only [hcard] using h

/-- Exact source scaling for a sampled projection matrix under any law. -/
def scaledProjectionMap (d m : ℕ) (P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :
    Euclidean (d+1)→ₗ[ℝ]Euclidean (d+1) :=
  Real.sqrt ((d+1:ℝ)/(m:ℝ)) • Matrix.toEuclideanLin P

/-- Pair distances under a scaled projection are the scaling factor times the projected difference norm. -/
lemma scaledProjection_distance (d m : ℕ) (P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (x y : Euclidean (d+1)) :
    ‖scaledProjectionMap d m P x-scaledProjectionMap d m P y‖=
      Real.sqrt ((d+1:ℝ)/(m:ℝ))*‖Matrix.toEuclideanLin P (x-y)‖ := by
  rw [←map_sub]
  change ‖Real.sqrt ((d+1:ℝ)/(m:ℝ)) • Matrix.toEuclideanLin P (x-y)‖=_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Each scaled projection pair distance is continuous in the sampled matrix. -/
lemma continuous_scaledProjection_distance (d m : ℕ) (x y : Euclidean (d+1)) :
    Continuous (fun P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
      ‖scaledProjectionMap d m P x-scaledProjectionMap d m P y‖) := by
  simp_rw [scaledProjection_distance]
  apply Continuous.mul continuous_const
  change Continuous (fun P : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
    ‖WithLp.toLp 2 (P.mulVec (WithLp.ofLp (x-y)))‖)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin (d+1)=>ℝ)).comp
    (continuous_id.matrix_mulVec continuous_const)).norm

/-- Full Johnson–Lindenstrauss probability bound for an arbitrary actual
conjugation-invariant law of rank-m real orthogonal projections. All randomness
is in the sampled projection matrix; the finite point set is fixed in advance. -/
theorem invariant_projection_johnson_lindenstrauss :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ (d m : ℕ), 0<m → m≤d+1 →
      ∀ (ν : Measure (Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) [IsProbabilityMeasure ν],
      (∀ U : RealOrthogonalGroup (d+1), Measure.map
        (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ=>
          (U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ).transpose*M*(U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) ν=ν) →
      (∀ᵐ P ∂ν,P.transpose=P ∧ P*P=P ∧ P.rank=m) →
      ∀ (S : Finset (Euclidean (d+1))), S.Nonempty → ∀ ε : ℝ, 0<ε →
      (C/ε^2)*Real.log (S.card:ℝ)≤(m:ℝ) →
        1-2*Real.exp (-(c*ε^2*(m:ℝ)))≤ν.real
          {P | ∀ x∈S, ∀ y∈S,
            (1-ε)*‖x-y‖≤‖scaledProjectionMap d m P x-scaledProjectionMap d m P y‖ ∧
            ‖scaledProjectionMap d m P x-scaledProjectionMap d m P y‖≤(1+ε)*‖x-y‖} := by
  classical
  obtain ⟨c,hc,htail⟩ := exists_invariant_projection_fixedVector_tail
  refine ⟨4/c,c/2,div_pos (by norm_num) hc,div_pos hc (by norm_num),?_⟩
  intro d m hm _hmn ν _ hInv hSupport S hS ε hε hdim
  let p:=2*Real.exp (-(c*ε^2*(m:ℝ)))
  let E : Euclidean (d+1)×Euclidean (d+1)→Set (Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :=fun xy=>
    {P | ‖scaledProjectionMap d m P xy.1-scaledProjectionMap d m P xy.2‖<(1-ε)*‖xy.1-xy.2‖ ∨
      (1+ε)*‖xy.1-xy.2‖<‖scaledProjectionMap d m P xy.1-scaledProjectionMap d m P xy.2‖}
  have hmreal : 0<(m:ℝ) := by exact_mod_cast hm
  have hn : 0<(d+1:ℝ) := by positivity
  let q:=Real.sqrt ((d+1:ℝ)/(m:ℝ))
  let a:=Real.sqrt ((m:ℝ)/(d+1))
  have hq : 0<q := by dsimp [q]; positivity
  have hqa : q*a=1 := by
    dsimp [q,a]
    rw [Real.sqrt_div hn.le,Real.sqrt_div hmreal.le]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn),ne_of_gt (Real.sqrt_pos.mpr hmreal)]
  have hsingle : ∀ xy∈S.product S,ν.real (E xy)≤p := by
    intro xy _hxy
    have hsub : E xy⊆
        {P | ‖Matrix.toEuclideanLin P (xy.1-xy.2)‖<(1-ε)*a*‖xy.1-xy.2‖ ∨
          (1+ε)*a*‖xy.1-xy.2‖<‖Matrix.toEuclideanLin P (xy.1-xy.2)‖} := by
      intro P hP
      change _∨_ at hP ⊢
      rw [scaledProjection_distance] at hP
      have hcancel (b : ℝ) : q*(b*a*‖xy.1-xy.2‖)=b*‖xy.1-xy.2‖ := by
        calc
          _ = (q*a)*(b*‖xy.1-xy.2‖) := by ring
          _ = _ := by rw [hqa]; ring
      rcases hP with hlo|hhi
      · left
        by_contra hnot
        have hnonneg := mul_nonneg hq.le (sub_nonneg.mpr (le_of_not_gt hnot))
        have hcan := hcancel (1-ε)
        nlinarith
      · right
        by_contra hnot
        have hnonneg := mul_nonneg hq.le (sub_nonneg.mpr (le_of_not_gt hnot))
        have hcan := hcancel (1+ε)
        nlinarith
    exact (measureReal_mono hsub).trans (htail d m ν hInv hSupport (xy.1-xy.2) ε hε)
  let bad:=⋃ xy∈S.product S,E xy
  have hbound:=NumStability.HDP.Probability.measureReal_biUnion_le (S.product S) E p
    (by dsimp [p]; positivity) hsingle
  have hcardNat : (S.product S).card=S.card^2 := by
    simpa only [pow_two] using! Finset.card_product S S
  have hcard : ((S.product S).card:ℝ)=(S.card:ℝ)^2 := by exact_mod_cast hcardNat
  rw [hcard] at hbound
  have hbad : ν.real bad≤2*Real.exp (-((c/2)*ε^2*(m:ℝ))) :=
    hbound.trans (log_union_absorption hc hε (Finset.card_pos.mpr hS) hdim)
  have hEmeas (xy : Euclidean (d+1)×Euclidean (d+1)) : MeasurableSet (E xy) := by
    exact (measurableSet_lt (continuous_scaledProjection_distance d m xy.1 xy.2).measurable measurable_const).union
      (measurableSet_lt measurable_const (continuous_scaledProjection_distance d m xy.1 xy.2).measurable)
  have hBadMeas : MeasurableSet bad := (S.product S).measurableSet_biUnion (fun xy _=>hEmeas xy)
  have hgood : badᶜ={P | ∀ x∈S, ∀ y∈S,
      (1-ε)*‖x-y‖≤‖scaledProjectionMap d m P x-scaledProjectionMap d m P y‖ ∧
      ‖scaledProjectionMap d m P x-scaledProjectionMap d m P y‖≤(1+ε)*‖x-y‖} := by
    ext P
    constructor
    · intro hP x hx y hy
      have hnot : P∉E (x,y) := by
        intro hfail
        apply hP
        simp only [bad,Set.mem_iUnion]
        exact ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,hfail⟩
      exact ⟨le_of_not_gt (fun h=>hnot (Or.inl h)),le_of_not_gt (fun h=>hnot (Or.inr h))⟩
    · intro hP hbadP
      obtain ⟨xy,hxy,hfail⟩ := (show ∃ xy,xy∈S.product S∧P∈E xy by
        simpa only [bad,Set.mem_iUnion,exists_prop] using hbadP)
      have hxy':=Finset.mem_product.mp hxy
      have hgood':=hP xy.1 hxy'.1 xy.2 hxy'.2
      rcases hfail with hlo|hhi
      · exact not_lt_of_ge hgood'.1 hlo
      · exact not_lt_of_ge hgood'.2 hhi
  rw [←hgood,probReal_compl_eq_one_sub hBadMeas]
  linarith

end NumStability.HDP.Matrix.Projection

end
