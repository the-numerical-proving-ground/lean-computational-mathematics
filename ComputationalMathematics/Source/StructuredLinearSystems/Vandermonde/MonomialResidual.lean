import ComputationalMathematics.Source.StructuredLinearSystems.Vandermonde.Basic

/-!
# Monomial residual bounds

Canonical source-correspondence owner for the closed monomial-basis
factorization and residual bounds completing.
-/

namespace NumStability

open scoped BigOperators

noncomputable def ClosureComplexUpperBidiag {N : ℕ}
    (u e : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if i = j then u i else if (i : ℕ) + 1 = j then e i else 0

theorem ClosureComplexUpperBidiag_mul_apply {N : ℕ}
    (u e : Fin N → ℂ) (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (ClosureComplexUpperBidiag u e * X) i j =
      u i * X i j +
        if h : (i : ℕ) + 1 < N then e i * X ⟨(i : ℕ) + 1, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : (i : ℕ) + 1 < N
  · let is : Fin N := ⟨(i : ℕ) + 1, h⟩
    have his : is ≠ i := by
      intro heq
      have := congrArg Fin.val heq
      simp [is] at this
    simp only [ClosureComplexUpperBidiag]
    rw [dite_eq_left h]
    calc
      (∑ x : Fin N,
          (if i = x then u i else if (i : ℕ) + 1 = x then e i else 0) * X x j) =
          ∑ x : Fin N,
            ((if x = i then u i * X x j else 0) +
              (if x = is then e i * X x j else 0)) := by
            apply Finset.sum_congr rfl
            intro x _hx
            by_cases hxi : x = i
            · subst x
              rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm his)]
              simp
            · by_cases hxs : x = is
              · subst x
                rw [ite_eq_right (Ne.symm his), ite_eq_left rfl, ite_eq_right his, ite_eq_left rfl]
                simp [is]
              · have hval : (i : ℕ) + 1 ≠ (x : ℕ) := by
                  intro heq
                  apply hxs
                  apply Fin.ext
                  simpa [is] using heq.symm
                rw [ite_eq_right (Ne.symm hxi), ite_eq_right hval, zero_mul,
                  ite_eq_right hxi, ite_eq_right hxs, zero_add]
      _ = u i * X i j + e i * X is j := by
        rw [Finset.sum_add_distrib, Fintype.sum_ite_eq',
          Fintype.sum_ite_eq']
      _ = _ := by rfl
  · simp only [ClosureComplexUpperBidiag]
    rw [dite_eq_right h]
    calc
      (∑ x : Fin N,
          (if i = x then u i else if (i : ℕ) + 1 = x then e i else 0) * X x j) =
          ∑ x : Fin N, if x = i then u i * X x j else 0 := by
            apply Finset.sum_congr rfl
            intro x _hx
            by_cases hxi : x = i
            · subst x
              simp
            · have hval : (i : ℕ) + 1 ≠ (x : ℕ) := by
                intro heq
                have hxlt : (i : ℕ) + 1 < N := heq ▸ x.isLt
                exact h hxlt
              rw [ite_eq_right (Ne.symm hxi), ite_eq_right hval, zero_mul, ite_eq_right hxi]
      _ = u i * X i j := by rw [Fintype.sum_ite_eq']
      _ = _ := by ring

theorem ClosureComplexUpperBidiag_mulVec_apply {N : ℕ}
    (u e : Fin N → ℂ) (z : Fin N → ℂ) (i : Fin N) :
    (ClosureComplexUpperBidiag u e).mulVec z i =
      u i * z i +
        if h : (i : ℕ) + 1 < N then e i * z ⟨(i : ℕ) + 1, h⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h : (i : ℕ) + 1 < N
  · let is : Fin N := ⟨(i : ℕ) + 1, h⟩
    have his : is ≠ i := by
      intro heq
      have := congrArg Fin.val heq
      simp [is] at this
    simp only [ClosureComplexUpperBidiag]
    rw [dite_eq_left h]
    calc
      (∑ x : Fin N,
          (if i = x then u i else if (i : ℕ) + 1 = x then e i else 0) * z x) =
          ∑ x : Fin N,
            ((if x = i then u i * z x else 0) +
              (if x = is then e i * z x else 0)) := by
            apply Finset.sum_congr rfl
            intro x _hx
            by_cases hxi : x = i
            · subst x
              rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm his)]
              simp
            · by_cases hxs : x = is
              · subst x
                rw [ite_eq_right (Ne.symm his), ite_eq_left rfl, ite_eq_right his, ite_eq_left rfl]
                simp [is]
              · have hval : (i : ℕ) + 1 ≠ (x : ℕ) := by
                  intro heq
                  apply hxs
                  apply Fin.ext
                  simpa [is] using heq.symm
                rw [ite_eq_right (Ne.symm hxi), ite_eq_right hval, zero_mul,
                  ite_eq_right hxi, ite_eq_right hxs, zero_add]
      _ = u i * z i + e i * z is := by
        rw [Finset.sum_add_distrib, Fintype.sum_ite_eq',
          Fintype.sum_ite_eq']
      _ = _ := by rfl
  · simp only [ClosureComplexUpperBidiag]
    rw [dite_eq_right h]
    calc
      (∑ x : Fin N,
          (if i = x then u i else if (i : ℕ) + 1 = x then e i else 0) * z x) =
          ∑ x : Fin N, if x = i then u i * z x else 0 := by
            apply Finset.sum_congr rfl
            intro x _hx
            by_cases hxi : x = i
            · subst x
              simp
            · have hval : (i : ℕ) + 1 ≠ (x : ℕ) := by
                intro heq
                have hxlt : (i : ℕ) + 1 < N := heq ▸ x.isLt
                exact h hxlt
              rw [ite_eq_right (Ne.symm hxi), ite_eq_right hval, zero_mul, ite_eq_right hxi]
      _ = u i * z i := by rw [Fintype.sum_ite_eq']
      _ = _ := by ring

noncomputable def ClosureComplexUpperBidiagInvEntry {N : ℕ}
    (u e : Fin N → ℂ) (i j : Fin N) : ℂ :=
  if (j : ℕ) < i then 0
  else
    (∏ p ∈ Finset.univ.filter
      (fun p : Fin N => (i : ℕ) ≤ p ∧ (p : ℕ) < j), (-e p / u p)) *
      (1 / u j)

theorem ClosureComplexUpperBidiagInvEntry_diag {N : ℕ}
    (u e : Fin N → ℂ) (i : Fin N) :
    ClosureComplexUpperBidiagInvEntry u e i i = 1 / u i := by
  simp only [ClosureComplexUpperBidiagInvEntry, lt_irrefl, if_false]
  have hempty : Finset.univ.filter
      (fun p : Fin N => (i : ℕ) ≤ p ∧ (p : ℕ) < i) = ∅ := by
    ext p
    simp
  rw [hempty]
  simp

theorem ClosureComplexUpperBidiagInvEntry_below {N : ℕ}
    (u e : Fin N → ℂ) (i j : Fin N) (hji : (j : ℕ) < i) :
    ClosureComplexUpperBidiagInvEntry u e i j = 0 := by
  simp [ClosureComplexUpperBidiagInvEntry, hji]

theorem ClosureComplexUpperBidiagInvEntry_recurrence {N : ℕ}
    (u e : Fin N → ℂ) (hu : ∀ p, u p ≠ 0)
    (i j : Fin N) (hij : (i : ℕ) < j) :
    let is : Fin N := ⟨(i : ℕ) + 1, by omega⟩
    u i * ClosureComplexUpperBidiagInvEntry u e i j +
      e i * ClosureComplexUpperBidiagInvEntry u e is j = 0 := by
  let is : Fin N := ⟨(i : ℕ) + 1, by omega⟩
  have hnotji : ¬(j : ℕ) < i := by omega
  have hnjs : ¬(j : ℕ) < (i : ℕ) + 1 := by omega
  let S : Finset (Fin N) := Finset.univ.filter
    (fun p : Fin N => (i : ℕ) ≤ p ∧ (p : ℕ) < j)
  let Ss : Finset (Fin N) := Finset.univ.filter
    (fun p : Fin N => (i : ℕ) + 1 ≤ p ∧ (p : ℕ) < j)
  have hsplit : S = insert i Ss := by
    ext p
    simp only [S, Ss, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · intro hp
      by_cases hpi : p = i
      · exact Or.inl hpi
      · right
        constructor
        · omega
        · exact hp.2
    · rintro (hpi | hp)
      · subst p
        exact ⟨le_rfl, hij⟩
      · constructor
        · omega
        · exact hp.2
  have hini : i ∉ Ss := by
    simp [Ss]
  simp only [ClosureComplexUpperBidiagInvEntry, ite_eq_right hnotji, ite_eq_right hnjs]
  change u i * ((∏ p ∈ S, -e p / u p) * (1 / u j)) +
      e i * ((∏ p ∈ Ss, -e p / u p) * (1 / u j)) = 0
  rw [hsplit, Finset.prod_insert hini]
  field_simp [hu i]
  ring

noncomputable def ClosureComplexUpperBidiagInvMatrix {N : ℕ}
    (u e : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ClosureComplexUpperBidiagInvEntry u e i j

theorem ClosureComplexUpperBidiag_mul_invEntries {N : ℕ}
    (u e : Fin N → ℂ) (hu : ∀ p, u p ≠ 0) :
    ClosureComplexUpperBidiag u e *
        ClosureComplexUpperBidiagInvMatrix u e = 1 := by
  ext i j
  rw [ClosureComplexUpperBidiag_mul_apply]
  simp only [ClosureComplexUpperBidiagInvMatrix]
  by_cases hji : (j : ℕ) < i
  · rw [ClosureComplexUpperBidiagInvEntry_below u e i j hji]
    by_cases hi : (i : ℕ) + 1 < N
    · rw [dite_eq_left hi]
      have hjs : (j : ℕ) < ((⟨(i : ℕ) + 1, hi⟩ : Fin N) : ℕ) := by
        simp
        omega
      rw [ClosureComplexUpperBidiagInvEntry_below u e _ j hjs]
      simp [Matrix.one_apply, Fin.ext_iff]
      omega
    · rw [dite_eq_right hi]
      simp [Matrix.one_apply, Fin.ext_iff]
      omega
  · by_cases hij : i = j
    · subst j
      rw [ClosureComplexUpperBidiagInvEntry_diag]
      by_cases hi : (i : ℕ) + 1 < N
      · rw [dite_eq_left hi]
        have hisi : (i : ℕ) < ((⟨(i : ℕ) + 1, hi⟩ : Fin N) : ℕ) := by simp
        rw [ClosureComplexUpperBidiagInvEntry_below u e _ i hisi]
        simp [hu i]
      · rw [dite_eq_right hi]
        simp [hu i]
    · have hijlt : (i : ℕ) < j := by omega
      have hi : (i : ℕ) + 1 < N := by omega
      rw [dite_eq_left hi]
      have hrec := ClosureComplexUpperBidiagInvEntry_recurrence
        u e hu i j hijlt
      dsimp only at hrec
      rw [hrec]
      simp [hij]

theorem ClosureComplexUpperBidiag_inv_apply {N : ℕ}
    (u e : Fin N → ℂ) (hu : ∀ p, u p ≠ 0) (i j : Fin N) :
    (ClosureComplexUpperBidiag u e)⁻¹ i j =
      ClosureComplexUpperBidiagInvEntry u e i j := by
  have hinv : (ClosureComplexUpperBidiag u e)⁻¹ =
      ClosureComplexUpperBidiagInvMatrix u e :=
    Matrix.inv_eq_right_inv (ClosureComplexUpperBidiag_mul_invEntries u e hu)
  exact congrFun (congrFun hinv i) j

theorem ClosureComplexErrorProd_eq_prod :
    ∀ (m : ℕ) (δ : Fin m → ℂ),
      ComplexErrorProd m δ = ∏ i : Fin m, (1 + δ i) := by
  intro m
  induction m with
  | zero =>
      intro δ
      simp [ComplexErrorProd]
  | succ m ih =>
      intro δ
      rw [ComplexErrorProd, Fin.prod_univ_succ, ih]

theorem closure_complex_mixed_product
    {N : ℕ} (eps delta : Fin N → ℂ) (i j : Fin N) (uround : ℝ)
    (hu0 : 0 ≤ uround)
    (heps : ∀ p, ‖eps p‖ ≤ uround)
    (hdelta : ∀ p, ‖delta p‖ ≤ uround)
    (hu1 : uround < 1)
    (hvalid : gammaValid
      (FPModel.exactWithUnitRoundoff uround hu0)
      ((Finset.univ.filter
        (fun p : Fin N => (i : ℕ) ≤ p ∧ (p : ℕ) < j)).card + 1)) :
    ∃ η : ℂ,
      ‖η‖ ≤ gamma (FPModel.exactWithUnitRoundoff uround hu0)
        ((Finset.univ.filter
          (fun p : Fin N => (i : ℕ) ≤ p ∧ (p : ℕ) < j)).card + 1) ∧
      ((∏ p ∈ Finset.univ.filter
          (fun p : Fin N => (i : ℕ) ≤ p ∧ (p : ℕ) < j), (1 + delta p)) /
        (1 + eps j)) = 1 + η := by
  let S : Finset (Fin N) := Finset.univ.filter
    (fun p : Fin N => (i : ℕ) ≤ p ∧ (p : ℕ) < j)
  let fp := FPModel.exactWithUnitRoundoff uround hu0
  let d : Fin S.card → ℂ := fun k => delta ((S.equivFin).symm k)
  have hvalidS : gammaValid fp S.card :=
    gammaValid_mono fp (Nat.le_succ S.card) (by simpa [fp, S] using hvalid)
  have hvalid1 : gammaValid fp 1 :=
    gammaValid_mono fp (Nat.succ_le_succ (Nat.zero_le S.card))
      (by simpa [fp, S, Nat.add_comm] using hvalid)
  have hd : ∀ k, ‖d k‖ ≤ fp.u := by
    intro k
    simpa [d, fp, FPModel.exactWithUnitRoundoff] using
      hdelta (((S.equivFin).symm k).1)
  have hprodS : (∏ p ∈ S, (1 + delta p)) = ∏ k : Fin S.card, (1 + d k) := by
    calc
      (∏ p ∈ S, (1 + delta p)) = ∏ p : S, (1 + delta p.1) := by
        exact (Finset.prod_attach S (fun p => 1 + delta p)).symm
      _ = ∏ k : Fin S.card, (1 + d k) := by
        apply Fintype.prod_equiv S.equivFin
        intro p
        simp [d]
  let θ : ℂ := (∏ k : Fin S.card, (1 + d k)) - 1
  have hθraw : ‖θ‖ ≤ (1 + uround) ^ S.card - 1 := by
    have h := ComplexErrorProd_sub_one_norm_le
      uround hu0 S.card d (by simpa [fp, FPModel.exactWithUnitRoundoff] using hd)
    simpa [θ, ClosureComplexErrorProd_eq_prod] using h
  have hθgamma : ‖θ‖ ≤ gamma fp S.card := by
    apply hθraw.trans
    simpa using
      (one_add_pow_sub_one_le_gamma_mul_of_le_gamma fp S.card 1 hu0
        (u_le_gamma fp Nat.one_pos hvalid1) (by simpa using hvalidS))
  let α : ℂ := InverseLocalError (eps j)
  have hα : ‖α‖ ≤ gamma fp 1 := by
    have h := inverseLocalError_norm_le uround hu0 hu1 (heps j)
    simpa [α, fp, gamma, FPModel.exactWithUnitRoundoff] using h
  have hepsne : 1 + eps j ≠ 0 := by
    apply one_add_ne_zero_of_norm_lt_one
    exact (heps j).trans_lt hu1
  let η : ℂ := θ + α + θ * α
  have hηγamma : ‖η‖ ≤ gamma fp (S.card + 1) := by
    calc
      ‖η‖ ≤ ‖θ‖ + ‖α‖ + ‖θ‖ * ‖α‖ := by
        dsimp [η]
        calc
          ‖θ + α + θ * α‖ ≤ ‖θ + α‖ + ‖θ * α‖ := norm_add_le _ _
          _ ≤ (‖θ‖ + ‖α‖) + ‖θ‖ * ‖α‖ := by
            rw [norm_mul]
            gcongr
            exact norm_add_le _ _
      _ ≤ gamma fp S.card + gamma fp 1 +
          gamma fp S.card * gamma fp 1 := by
        have hgS : 0 ≤ gamma fp S.card := gamma_nonneg fp hvalidS
        have hg1 : 0 ≤ gamma fp 1 := gamma_nonneg fp hvalid1
        gcongr
      _ ≤ gamma fp (S.card + 1) :=
        gamma_sum_le fp S.card 1 (by simpa [fp, S] using hvalid)
  refine ⟨η, by simpa [fp, S] using hηγamma, ?_⟩
  change ((∏ p ∈ S, (1 + delta p)) / (1 + eps j)) = 1 + η
  rw [hprodS]
  have hθeq : (∏ k : Fin S.card, (1 + d k)) = 1 + θ := by
    simp [θ]
  rw [hθeq, div_eq_mul_inv, ← one_add_inverseLocalError hepsne]
  simp only [α, η]
  ring

theorem closure_complex_structured_factor
    {N : ℕ} (u e eps delta : Fin N → ℂ) (i j : Fin N)
    (hij : (i : ℕ) ≤ j) (heps : ∀ p, 1 + eps p ≠ 0) :
    ClosureComplexUpperBidiagInvEntry
        (fun p => (1 + eps p) * u p)
        (fun p => (1 + eps p) * (1 + delta p) * e p) i j =
      ((∏ p ∈ Finset.univ.filter
          (fun p : Fin N => (i : ℕ) ≤ p ∧ (p : ℕ) < j), (1 + delta p)) /
        (1 + eps j)) * ClosureComplexUpperBidiagInvEntry u e i j := by
  simp only [ClosureComplexUpperBidiagInvEntry, not_lt.mpr hij, if_false]
  have hterm : ∀ p : Fin N,
      -((1 + eps p) * (1 + delta p) * e p) /
          ((1 + eps p) * u p) =
        (1 + delta p) * (-e p / u p) := by
    intro p
    field_simp [heps p]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  field_simp [heps j]

theorem closure_complex_structured_difference
    {N : ℕ} (u e eps delta : Fin N → ℂ) (i j : Fin N)
    (hij : (i : ℕ) ≤ j) (heps : ∀ p, 1 + eps p ≠ 0) :
    ClosureComplexUpperBidiagInvEntry
          (fun p => (1 + eps p) * u p)
          (fun p => (1 + eps p) * (1 + delta p) * e p) i j -
        ClosureComplexUpperBidiagInvEntry u e i j =
      (((∏ p ∈ Finset.univ.filter
          (fun p : Fin N => (i : ℕ) ≤ p ∧ (p : ℕ) < j), (1 + delta p)) /
        (1 + eps j)) - 1) * ClosureComplexUpperBidiagInvEntry u e i j := by
  rw [closure_complex_structured_factor
    u e eps delta i j hij heps]
  ring

theorem closure_complex_inverse_entry_bound
    {N : ℕ} (u e eps delta : Fin N → ℂ) (i j : Fin N) (uround : ℝ)
    (hu0 : 0 ≤ uround)
    (heps : ∀ p, ‖eps p‖ ≤ uround)
    (hdelta : ∀ p, ‖delta p‖ ≤ uround)
    (hvalid : gammaValid (FPModel.exactWithUnitRoundoff uround hu0) N) :
    ‖ClosureComplexUpperBidiagInvEntry
          (fun p => (1 + eps p) * u p)
          (fun p => (1 + eps p) * (1 + delta p) * e p) i j -
        ClosureComplexUpperBidiagInvEntry u e i j‖ ≤
      gamma (FPModel.exactWithUnitRoundoff uround hu0) N *
        ‖ClosureComplexUpperBidiagInvEntry u e i j‖ := by
  let fp := FPModel.exactWithUnitRoundoff uround hu0
  have hu1 : uround < 1 := by
    have hv := hvalid
    unfold gammaValid at hv
    dsimp [FPModel.exactWithUnitRoundoff] at hv
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le i) i.isLt
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_iff.mpr hNpos)
    have hu_le : uround ≤ (N : ℝ) * uround := by
      simpa using mul_le_mul_of_nonneg_right hN hu0
    linarith
  have heps_ne : ∀ p, 1 + eps p ≠ 0 := by
    intro p
    apply one_add_ne_zero_of_norm_lt_one
    exact (heps p).trans_lt hu1
  by_cases hij : (i : ℕ) ≤ j
  · let S : Finset (Fin N) := Finset.univ.filter
      (fun p : Fin N => (i : ℕ) ≤ p ∧ (p : ℕ) < j)
    have hSsub : S ⊂ (Finset.univ : Finset (Fin N)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro hEq
      have hjmem : j ∈ S := by simp [hEq]
      simp [S] at hjmem
    have hcardlt : S.card < N := by
      simpa using Finset.card_lt_card hSsub
    have hcard : S.card + 1 ≤ N := by omega
    have hvalidS : gammaValid fp (S.card + 1) :=
      gammaValid_mono fp hcard (by simpa [fp] using hvalid)
    obtain ⟨η, hη, hratio⟩ := closure_complex_mixed_product
      eps delta i j uround hu0 heps hdelta hu1
        (by simpa [S, fp] using hvalidS)
    have hdiff := closure_complex_structured_difference
      u e eps delta i j hij heps_ne
    have hfactor :
        ClosureComplexUpperBidiagInvEntry
              (fun p => (1 + eps p) * u p)
              (fun p => (1 + eps p) * (1 + delta p) * e p) i j -
            ClosureComplexUpperBidiagInvEntry u e i j =
          η * ClosureComplexUpperBidiagInvEntry u e i j := by
      rw [hdiff, hratio]
      ring
    rw [hfactor, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact hη.trans (gamma_mono fp hcard (by simpa [fp] using hvalid))
  · have hji : (j : ℕ) < i := Nat.lt_of_not_ge hij
    simp [ClosureComplexUpperBidiagInvEntry, hji]

theorem closure_complex_matrix_inverse_bound
    {N : ℕ} (u e eps delta : Fin N → ℂ) (i j : Fin N) (uround : ℝ)
    (hu : ∀ p, u p ≠ 0)
    (hu0 : 0 ≤ uround)
    (heps : ∀ p, ‖eps p‖ ≤ uround)
    (hdelta : ∀ p, ‖delta p‖ ≤ uround)
    (hvalid : gammaValid (FPModel.exactWithUnitRoundoff uround hu0) N) :
    ‖(ClosureComplexUpperBidiag
          (fun p => (1 + eps p) * u p)
          (fun p => (1 + eps p) * (1 + delta p) * e p))⁻¹ i j -
        (ClosureComplexUpperBidiag u e)⁻¹ i j‖ ≤
      gamma (FPModel.exactWithUnitRoundoff uround hu0) N *
        ‖(ClosureComplexUpperBidiag u e)⁻¹ i j‖ := by
  have hu1 : uround < 1 := by
    have hv := hvalid
    unfold gammaValid at hv
    dsimp [FPModel.exactWithUnitRoundoff] at hv
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le i) i.isLt
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_iff.mpr hNpos)
    have hu_le : uround ≤ (N : ℝ) * uround := by
      simpa using mul_le_mul_of_nonneg_right hN hu0
    linarith
  have hup : ∀ p, (1 + eps p) * u p ≠ 0 := by
    intro p
    apply mul_ne_zero
    · apply one_add_ne_zero_of_norm_lt_one
      exact (heps p).trans_lt hu1
    · exact hu p
  simp only [ClosureComplexUpperBidiag_inv_apply _ _ hup,
    ClosureComplexUpperBidiag_inv_apply _ _ hu]
  exact closure_complex_inverse_entry_bound
    u e eps delta i j uround hu0 heps hdelta hvalid

noncomputable def ClosureMonomialStageIIDiag {n : ℕ} : Fin (n + 1) → ℂ :=
  fun _ => 1

noncomputable def ClosureMonomialStageIISuper {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (k : ℕ) : Fin (n + 1) → ℂ :=
  fun i => if k ≤ (i : ℕ) ∧ (i : ℕ) < n then
    -finExtend alpha k else 0

theorem Closure_exact_monomial_stageII_factor_eq_bidiag {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (k : ℕ) (hk : k < n) :
    StageIIUpperFactor MonomialTheta
        MonomialBeta MonomialGamma alpha k =
      ClosureComplexUpperBidiag ClosureMonomialStageIIDiag
        (ClosureMonomialStageIISuper alpha k) := by
  ext i j
  rw [StageIIUpperFactor, LinearMap.toMatrix'_apply]
  change printedStageIIStep
      MonomialTheta MonomialBeta MonomialGamma
      (finExtend alpha) n k
      (finExtend (Pi.single j 1)) i = _
  simp only [printedStageIIStep,
    MonomialTheta, MonomialBeta, MonomialGamma,
    ClosureComplexUpperBidiag, ClosureMonomialStageIIDiag,
    ClosureMonomialStageIISuper]
  split_ifs with hi hinter hlast hn hdiag hactive hsuper
  all_goals simp only [FinExtend_single]
  all_goals split_ifs <;> subst_vars
  all_goals try omega
  all_goals simp

@[simp] theorem Closure_source_addError_zero_right
    (rm : SourceRoundModel) (x : ℂ) :
    rm.toScalarRoundModel.addError x 0 = 0 := by
  by_cases hx : x = 0
  · simp [ScalarRoundModel.addError, hx]
  · have h := rm.toScalarRoundModel.flAdd_eq x 0
    rw [rm.flAdd_zero_right] at h
    have h' : x = x * (1 + rm.toScalarRoundModel.addError x 0) := by
      simpa using h
    have he : x * rm.toScalarRoundModel.addError x 0 = 0 := by
      rw [show x * rm.toScalarRoundModel.addError x 0 =
          x * (1 + rm.toScalarRoundModel.addError x 0) - x by ring]
      exact sub_eq_zero.mpr h'.symm
    exact (mul_eq_zero.mp he).resolve_left hx

@[simp] theorem Closure_source_subError_zero_left
    (rm : SourceRoundModel) (x : ℂ) :
    rm.toScalarRoundModel.subError 0 x = 0 := by
  by_cases hx : x = 0
  · simp [ScalarRoundModel.subError, hx]
  · have h := rm.toScalarRoundModel.flSub_eq 0 x
    rw [rm.flSub_zero_left] at h
    have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    have he : (-x) * rm.toScalarRoundModel.subError 0 x = 0 := by
      rw [show (-x) * rm.toScalarRoundModel.subError 0 x =
          (0 - x) * (1 + rm.toScalarRoundModel.subError 0 x) - (-x) by ring]
      exact sub_eq_zero.mpr h.symm
    exact (mul_eq_zero.mp he).resolve_left hnx

@[simp] theorem Closure_source_divError_one
    (rm : SourceRoundModel) (x : ℂ) :
    rm.toScalarRoundModel.divError x 1 = 0 := by
  by_cases hx : x = 0
  · simp [ScalarRoundModel.divError, hx]
  · have h := rm.toScalarRoundModel.flDiv_eq x 1
    rw [rm.flDiv_one] at h
    have he : x * rm.toScalarRoundModel.divError x 1 = 0 := by
      rw [show x * rm.toScalarRoundModel.divError x 1 =
          (x / 1) * (1 + rm.toScalarRoundModel.divError x 1) - x by ring]
      exact sub_eq_zero.mpr h.symm
    exact (mul_eq_zero.mp he).resolve_left hx

@[simp] theorem Closure_source_flSub_zero_left
    (rm : SourceRoundModel) (x : ℂ) :
    rm.toScalarRoundModel.flSub 0 x = -x := rm.flSub_zero_left x

@[simp] theorem Closure_source_flAdd_zero_right
    (rm : SourceRoundModel) (x : ℂ) :
    rm.toScalarRoundModel.flAdd x 0 = x := rm.flAdd_zero_right x

@[simp] theorem Closure_source_flDiv_one
    (rm : SourceRoundModel) (x : ℂ) :
    rm.toScalarRoundModel.flDiv x 1 = x := rm.flDiv_one x

@[simp] theorem Closure_scalar_flMul_zero_left
    (rm : ScalarRoundModel) (x : ℂ) : rm.flMul 0 x = 0 := by
  rw [ScalarRoundModel.flMul_eq]
  ring

noncomputable def ClosureMonomialStageIIEps {n : ℕ}
    (rm : SourceRoundModel) (alpha a : Fin (n + 1) → ℂ) (k : ℕ) :
    Fin (n + 1) → ℂ := fun i =>
  if k ≤ (i : ℕ) ∧ (i : ℕ) < n then
    rm.toScalarRoundModel.addError
      (finExtend a i)
      (rm.toScalarRoundModel.flMul
        (-finExtend alpha k) (finExtend a ((i : ℕ) + 1)))
  else 0

noncomputable def ClosureMonomialStageIIDelta {n : ℕ}
    (rm : SourceRoundModel) (alpha a : Fin (n + 1) → ℂ) (k : ℕ) :
    Fin (n + 1) → ℂ := fun i =>
  if k ≤ (i : ℕ) ∧ (i : ℕ) < n then
    rm.toScalarRoundModel.mulError
      (-finExtend alpha k) (finExtend a ((i : ℕ) + 1))
  else 0

theorem Closure_monomial_stageII_eps_bound {n : ℕ}
    (rm : SourceRoundModel) (alpha a : Fin (n + 1) → ℂ) (k : ℕ) :
    ∀ i, ‖ClosureMonomialStageIIEps rm alpha a k i‖ ≤ rm.u := by
  intro i
  by_cases h : k ≤ (i : ℕ) ∧ (i : ℕ) < n
  · simp only [ClosureMonomialStageIIEps, ite_eq_left h]
    exact rm.toScalarRoundModel.addError_bound _ _
  · simp [ClosureMonomialStageIIEps, h, rm.u_nonneg]

theorem Closure_monomial_stageII_delta_bound {n : ℕ}
    (rm : SourceRoundModel) (alpha a : Fin (n + 1) → ℂ) (k : ℕ) :
    ∀ i, ‖ClosureMonomialStageIIDelta rm alpha a k i‖ ≤ rm.u := by
  intro i
  by_cases h : k ≤ (i : ℕ) ∧ (i : ℕ) < n
  · simp only [ClosureMonomialStageIIDelta, ite_eq_left h]
    exact rm.toScalarRoundModel.mulError_bound _ _
  · simp [ClosureMonomialStageIIDelta, h, rm.u_nonneg]

theorem Closure_monomial_stageII_linearized_eq_bidiag_mulVec {n : ℕ}
    (rm : SourceRoundModel) (alpha a z : Fin (n + 1) → ℂ)
    (k : ℕ) (hk : k < n) :
    (fun i : Fin (n + 1) =>
      StageIILinearizedStep rm.toScalarRoundModel
        MonomialTheta MonomialBeta MonomialGamma
        (finExtend alpha) n k (finExtend a)
        (finExtend z) i) =
      (ClosureComplexUpperBidiag
        (fun i => (1 + ClosureMonomialStageIIEps rm alpha a k i) *
          ClosureMonomialStageIIDiag i)
        (fun i => (1 + ClosureMonomialStageIIEps rm alpha a k i) *
          (1 + ClosureMonomialStageIIDelta rm alpha a k i) *
            ClosureMonomialStageIISuper alpha k i)).mulVec z := by
  funext i
  rw [ClosureComplexUpperBidiag_mulVec_apply]
  simp only [StageIILinearizedStep,
    MonomialTheta, MonomialBeta, MonomialGamma,
    ClosureMonomialStageIIDiag, ClosureMonomialStageIISuper,
    ClosureMonomialStageIIEps, ClosureMonomialStageIIDelta]
  split_ifs
  all_goals try omega
  all_goals simp [ThreeTermTotalEta0, ThreeTermTotalEta1,
    ThreeTermTotalEta2, ThreeTermEta0, ThreeTermEta1,
    ThreeTermEta2, ThreeTermMul1, ThreeTermMul2,
    ThreeTermSum1, TwoTermTotalEta0,
    TwoTermTotalEta1]
  all_goals simp only [finExtend]
  all_goals split_ifs
  all_goals try omega
  all_goals subst_vars
  all_goals try ring
  all_goals
    by_cases hiN : (i : ℕ) = n
    · first
      | omega
      | (have hiFinN : (⟨n, by omega⟩ : Fin (n + 1)) = i := by
           apply Fin.ext
           exact hiN.symm
         exact congrArg z hiFinN)
    · first
      | omega
      | (have hiLast : (i : ℕ) = n - 1 := by omega
         have hiFin : i = (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
           apply Fin.ext
           exact hiLast
         have hnsub : 1 + (n - 1) = n := by omega
         simp only [hiFin, Fin.val_mk, hnsub])

theorem Closure_rounded_monomial_stageII_factor_eq_bidiag {n : ℕ}
    (rm : SourceRoundModel) (alpha a : Fin (n + 1) → ℂ)
    (k : ℕ) (hk : k < n) :
    RoundedStageIIUpperFactor rm.toScalarRoundModel
        MonomialTheta MonomialBeta MonomialGamma
        alpha a k =
      ClosureComplexUpperBidiag
        (fun i => (1 + ClosureMonomialStageIIEps rm alpha a k i) *
          ClosureMonomialStageIIDiag i)
        (fun i => (1 + ClosureMonomialStageIIEps rm alpha a k i) *
          (1 + ClosureMonomialStageIIDelta rm alpha a k i) *
            ClosureMonomialStageIISuper alpha k i) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  simp only [RoundedStageIIUpperFactor,
    LinearMap.toMatrix'_mulVec, RoundedStageIIUpperLinear]
  exact Closure_monomial_stageII_linearized_eq_bidiag_mulVec
    rm alpha a (Pi.single j 1) k hk

theorem Closure_monomial_stageII_factor_inverse_bound {n : ℕ}
    (rm : SourceRoundModel) (alpha a : Fin (n + 1) → ℂ)
    (k : ℕ) (hk : k < n)
    (hvalid : gammaValid
      (FPModel.exactWithUnitRoundoff rm.u rm.u_nonneg) (n + 1)) :
    ∀ i j,
      ‖(RoundedStageIIUpperFactor rm.toScalarRoundModel
            MonomialTheta MonomialBeta MonomialGamma
            alpha a k)⁻¹ i j -
          (StageIIUpperFactor MonomialTheta
            MonomialBeta MonomialGamma alpha k)⁻¹ i j‖ ≤
        vandermondeCoefficient (n + 1) rm.u *
          ‖(StageIIUpperFactor MonomialTheta
            MonomialBeta MonomialGamma alpha k)⁻¹ i j‖ := by
  intro i j
  rw [Closure_rounded_monomial_stageII_factor_eq_bidiag rm alpha a k hk,
    Closure_exact_monomial_stageII_factor_eq_bidiag alpha k hk]
  simpa [vandermondeCoefficient, gamma,
    FPModel.exactWithUnitRoundoff] using
    (closure_complex_matrix_inverse_bound
      ClosureMonomialStageIIDiag (ClosureMonomialStageIISuper alpha k)
      (ClosureMonomialStageIIEps rm alpha a k)
      (ClosureMonomialStageIIDelta rm alpha a k) i j rm.u
      (by intro p; simp [ClosureMonomialStageIIDiag]) rm.u_nonneg
      (Closure_monomial_stageII_eps_bound rm alpha a k)
      (Closure_monomial_stageII_delta_bound rm alpha a k) hvalid)

theorem Closure_monomial_stageII_factor_det_isUnit {n : ℕ}
    (rm : SourceRoundModel) (alpha a : Fin (n + 1) → ℂ)
    (k : ℕ) (hk : k < n)
    (hvalid : gammaValid
      (FPModel.exactWithUnitRoundoff rm.u rm.u_nonneg) (n + 1)) :
    IsUnit (RoundedStageIIUpperFactor rm.toScalarRoundModel
      MonomialTheta MonomialBeta MonomialGamma
      alpha a k).det := by
  have hu1 : rm.u < 1 := by
    have hv := hvalid
    unfold gammaValid at hv
    dsimp [FPModel.exactWithUnitRoundoff] at hv
    have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hu_le : rm.u ≤ ((n + 1 : ℕ) : ℝ) * rm.u := by
      simpa using mul_le_mul_of_nonneg_right hN rm.u_nonneg
    exact hu_le.trans_lt hv
  let eps := ClosureMonomialStageIIEps rm alpha a k
  let delta := ClosureMonomialStageIIDelta rm alpha a k
  let u := ClosureMonomialStageIIDiag (n := n)
  let e := ClosureMonomialStageIISuper alpha k
  have hup : ∀ p, (1 + eps p) * u p ≠ 0 := by
    intro p
    apply mul_ne_zero
    · apply one_add_ne_zero_of_norm_lt_one
      exact (Closure_monomial_stageII_eps_bound rm alpha a k p).trans_lt hu1
    · simp [u, ClosureMonomialStageIIDiag]
  rw [Closure_rounded_monomial_stageII_factor_eq_bidiag rm alpha a k hk]
  apply isUnit_iff_ne_zero.mpr
  intro hzero
  have hprod := ClosureComplexUpperBidiag_mul_invEntries
    (fun p => (1 + eps p) * u p)
    (fun p => (1 + eps p) * (1 + delta p) * e p) hup
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hzero] at hdet
  norm_num at hdet

theorem Closure_monomial_stageII_factorSeq_spec {n : ℕ}
    (rm : SourceRoundModel) (alpha a : Fin (n + 1) → ℂ)
    (s : ℕ) (hs : s ≤ n)
    (hvalid : gammaValid
      (FPModel.exactWithUnitRoundoff rm.u rm.u_nonneg) (n + 1)) :
    (∀ q : Fin s, IsUnit
      (RoundedStageIIUpperFactorSeq rm.toScalarRoundModel
        MonomialTheta MonomialBeta MonomialGamma
        alpha s a q).det) ∧
    ∀ q : Fin s, ∀ i j,
      ‖(RoundedStageIIUpperFactorSeq rm.toScalarRoundModel
            MonomialTheta MonomialBeta MonomialGamma
            alpha s a q)⁻¹ i j -
          (ExactStageIIUpperFactorSeq MonomialTheta
            MonomialBeta MonomialGamma alpha s q)⁻¹ i j‖ ≤
        vandermondeCoefficient (n + 1) rm.u *
          ‖(ExactStageIIUpperFactorSeq MonomialTheta
            MonomialBeta MonomialGamma alpha s q)⁻¹ i j‖ := by
  induction s generalizing a with
  | zero =>
      constructor
      · intro q
        exact Fin.elim0 q
      · intro q
        exact Fin.elim0 q
  | succ k ih =>
      let b : Fin (n + 1) → ℂ := fun i =>
        RoundedStageIIStep rm.toScalarRoundModel
          MonomialTheta MonomialBeta MonomialGamma
          (finExtend alpha) n k (finExtend a) i
      have ihb := ih b (by omega)
      constructor
      · intro q
        refine Fin.lastCases ?_ (fun r => ?_) q
        · simpa [RoundedStageIIUpperFactorSeq] using
            Closure_monomial_stageII_factor_det_isUnit
              rm alpha a k (by omega) hvalid
        · simpa [RoundedStageIIUpperFactorSeq, b] using ihb.1 r
      · intro q i j
        refine Fin.lastCases ?_ (fun r => ?_) q
        · simpa [RoundedStageIIUpperFactorSeq,
            ExactStageIIUpperFactorSeq] using
            Closure_monomial_stageII_factor_inverse_bound
              rm alpha a k (by omega) hvalid i j
        · simpa [RoundedStageIIUpperFactorSeq,
            ExactStageIIUpperFactorSeq, b] using ihb.2 r i j

theorem closure_monomial {n : ℕ}
    (rm : SourceRoundModel) (alpha f : Fin (n + 1) → ℂ)
    (hvalid : gammaValid
      (FPModel.exactWithUnitRoundoff rm.u rm.u_nonneg) (n + 1)) :
    RoundedUpperFactorInverseBudget rm MonomialTheta MonomialBeta
      MonomialGamma alpha f
      (vandermondeCoefficient (n + 1) rm.u) := by
  unfold RoundedUpperFactorInverseBudget
  exact Closure_monomial_stageII_factorSeq_spec rm alpha
    (RoundedStageIFin rm.toScalarRoundModel
      alpha f n) n (by omega) hvalid

/--  for monomials with its premise produced from
the actual rounded Stage-II execution. -/
theorem monomial_residual_closed
    (rm : SourceRoundModel) (huround : rm.u < 1)
    {n : ℕ} (alpha : Fin (n + 1) → ℝ) (halpha : StrictMono alpha)
    (f : Fin (n + 1) → ℂ)
    (hvalid : gammaValid
      (FPModel.exactWithUnitRoundoff rm.u rm.u_nonneg) (n + 1)) :
    ∀ i,
      ‖f i -
          (HermiteConfluentVandermondeLike
            (fun q : Fin (n + 1) =>
              PolynomialSequence MonomialTheta
                MonomialBeta MonomialGamma q)
            (fun q => (alpha q : ℂ))).transpose.mulVec
            (VandermondeFactorizationRounded rm.toScalarRoundModel
              MonomialTheta MonomialBeta
              MonomialGamma (fun q => (alpha q : ℂ)) f) i‖ ≤
        chebyshevNodeExtremaCoefficient n rm.u *
          ∑ j : Fin (n + 1),
            matSeqProd (n + 1) (n + n)
                (fun r => NormMatrix
                  (VandermondeFactorizationExactInverseFactorSeq
                    MonomialTheta MonomialBeta
                    MonomialGamma (fun q => (alpha q : ℂ)) r)) i j *
              ‖VandermondeFactorizationRounded rm.toScalarRoundModel
                MonomialTheta MonomialBeta
                MonomialGamma (fun q => (alpha q : ℂ)) f j‖ := by
  apply monomial_residual
    rm huround alpha halpha f hvalid
  simpa [upperInverseCoefficient] using
    closure_monomial rm
      (fun q => (alpha q : ℂ)) f hvalid

end NumStability
