/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Multiset.ZeroCons

/-!
# Matching roots under fixed-degree coefficient perturbations

Synthetic division by a monic linear factor has coefficients polynomial in
the original coefficients and the chosen root, including at the root zero.
Degree induction matches one nearby root and then matches the quotient roots.
Small evaluation gives the nearby root through the complete FTA product formula.

The argument follows the elementary approach of Nathanson and Ross,
*Continuity of the roots of a polynomial*, arXiv:2206.13013v3. The pinned
synthetic-division coefficient formula avoids division by the chosen root.
-/

set_option autoImplicit false
open scoped BigOperators Topology
open Filter Polynomial

namespace NumStability.PolynomialRoots

/-- A polynomial with sufficiently small value at `z` has a root close to `z`.
The bound uses every root with its multiplicity. -/
theorem exists_root_near_of_eval_small {q : ℂ[X]} (hq : q ≠ 0) (z : ℂ)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : ‖q.eval z‖ < ‖q.leadingCoeff‖ * r ^ q.natDegree) :
    ∃ w : ℂ, q.IsRoot w ∧ ‖z - w‖ < r := by
  by_contra! h
  have hbound (s : Multiset ℂ) (hs : ∀ w ∈ s, r ≤ ‖z - w‖) :
      r ^ s.card ≤ ‖(s.map (z - ·)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ]
      simpa only [mul_comm] using
        mul_le_mul (ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw)))
          (hs a (Multiset.mem_cons_self _ _)) hr (norm_nonneg _)
  have hs : ∀ w ∈ q.roots, r ≤ ‖z - w‖ := by
    intro w hw
    exact h w ((Polynomial.mem_roots hq).mp hw)
  have hprod := hbound q.roots hs
  rw [← (IsAlgClosed.splits q).natDegree_eq_card_roots] at hprod
  have heq : ‖q.eval z‖ = ‖q.leadingCoeff‖ * ‖(q.roots.map (z - ·)).prod‖ := by
    rw [(IsAlgClosed.splits q).eval_eq_prod_roots, norm_mul]
  rw [heq] at hsmall
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))) hsmall

/-- A fixed upper bound on degree gives a fixed finite synthetic-division sum. -/
theorem coeff_divByMonic_linear_of_natDegree_le {p : ℂ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (a : ℂ) (k : ℕ) :
    (p /ₘ (X - C a)).coeff k =
      ∑ i ∈ Finset.Icc (k + 1) n, a ^ (i - (k + 1)) * p.coeff i := by
  rw [Polynomial.coeff_divByMonic_X_sub_C]
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right hp)
  intro i hi hnot
  have hlt : p.natDegree < i := by
    have hlo := (Finset.mem_Icc.mp hi).1
    by_contra! hle
    exact hnot (Finset.mem_Icc.mpr ⟨hlo, hle⟩)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

/-- Finite coefficient windows reconstruct every polynomial of bounded degree. -/
private theorem ofFn_coeff_window {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    Polynomial.ofFn (n + 1) (fun i : Fin (n + 1) => p.coeff i) = p := by
  exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hp)

/-- Every coefficient of synthetic division is continuous in both the coefficient
window and the divisor root, without a nonzero-root hypothesis. -/
theorem continuous_coeff_divByMonic (n k : ℕ) :
    Continuous (fun x : (Fin (n + 1) → ℂ) × ℂ =>
      ((Polynomial.ofFn (n + 1) x.1) /ₘ (X - C x.2)).coeff k) := by
  have heq (x : (Fin (n + 1) → ℂ) × ℂ) :
      ((Polynomial.ofFn (n + 1) x.1) /ₘ (X - C x.2)).coeff k =
        ∑ i ∈ Finset.Icc (k + 1) n,
          x.2 ^ (i - (k + 1)) * (Polynomial.ofFn (n + 1) x.1).coeff i :=
    coeff_divByMonic_linear_of_natDegree_le
      (Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) x.1)) x.2 k
  simp_rw [heq]
  apply continuous_finsetSum
  intro i hi
  have hcoeff : Continuous (fun v : Fin (n + 1) → ℂ =>
      (Polynomial.ofFn (n + 1) v).coeff i) :=
    ((Polynomial.lcoeff ℂ i).comp (Polynomial.ofFn (n + 1))).continuous_of_finiteDimensional
  exact (continuous_snd.pow _).mul (hcoeff.comp continuous_fst)

/-- Synthetic division preserves coefficient closeness when the chosen roots
are close; both the base and moving roots may be zero. -/
theorem divByMonic_coeff_close (n m : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ n)
    (z : ℂ) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ (q : ℂ[X]), q.natDegree ≤ n →
      (∀ j ≤ n, ‖q.coeff j - p.coeff j‖ < δ) →
      ∀ w : ℂ, ‖w - z‖ < δ → ∀ j ≤ m,
        ‖(q /ₘ (X - C w)).coeff j - (p /ₘ (X - C z)).coeff j‖ < η := by
  let F : ((Fin (n + 1) → ℂ) × ℂ) → (Fin (m + 1) → ℂ) :=
    fun x j => ((Polynomial.ofFn (n + 1) x.1) /ₘ (X - C x.2)).coeff j
  have hF : Continuous F := continuous_pi fun j => continuous_coeff_divByMonic n j
  let pv : Fin (n + 1) → ℂ := fun i => p.coeff i
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hF.continuousAt η hη
  refine ⟨δ, hδ, ?_⟩
  intro q hq hcoeff w hw j hj
  let qv : Fin (n + 1) → ℂ := fun i => q.coeff i
  have hin : dist (qv, w) (pv, z) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_pi_lt_iff hδ).mpr (fun i => ?_), ?_⟩
    · simpa only [dist_eq_norm] using hcoeff i (Nat.le_of_lt_succ i.isLt)
    · simpa only [dist_eq_norm] using hw
  have hout := (dist_pi_lt_iff hη).mp (hclose hin) ⟨j, Nat.lt_succ_of_le hj⟩
  simp only [F, dist_eq_norm] at hout
  simpa only [qv, pv, ofFn_coeff_window hq, ofFn_coeff_window hp] using hout

/-- Each root has a nearby root for every sufficiently small fixed-degree
coefficient perturbation. Multiplicities are not asserted by this helper. -/
theorem exists_root_near_of_coeff_close (n : ℕ) (p : ℂ[X]) (hp : p ≠ 0)
    (hpn : p.natDegree = n) (z : ℂ) (hz : p.IsRoot z) (r : ℝ) (hr : 0 < r) :
    ∃ δ > 0, ∀ q : ℂ[X], q ≠ 0 → q.natDegree = n →
      (∀ j ≤ n, ‖q.coeff j - p.coeff j‖ < δ) →
      ∃ w : ℂ, q.IsRoot w ∧ ‖z - w‖ < r := by
  classical
  let pv : Fin (n + 1) → ℂ := fun i => p.coeff i
  let g : (Fin (n + 1) → ℂ) → ℝ := fun v =>
    ‖(Polynomial.ofFn (n + 1) v).eval z‖ - ‖v ⟨n, Nat.lt_succ_self n⟩‖ * r ^ n
  have heval : Continuous (fun v : Fin (n + 1) → ℂ =>
      (Polynomial.ofFn (n + 1) v).eval z) :=
    ((Polynomial.leval z).comp (Polynomial.ofFn (n + 1))).continuous_of_finiteDimensional
  have hg : Continuous g := heval.norm.sub ((continuous_apply _).norm.mul_const _)
  have hlead : 0 < ‖p.coeff n‖ := by
    rw [← hpn, Polynomial.coeff_natDegree]
    exact norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hbase : g pv < 0 := by
    dsimp only [g, pv]
    rw [ofFn_coeff_window hpn.le, hz, norm_zero]
    exact sub_neg.mpr (mul_pos hlead (pow_pos hr n))
  have hopen : IsOpen {v | g v < 0} := isOpen_lt hg continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen pv hbase
  refine ⟨δ, hδ, ?_⟩
  intro q hq hqn hcoeff
  let qv : Fin (n + 1) → ℂ := fun i => q.coeff i
  have hnear : dist qv pv < δ :=
    (dist_pi_lt_iff hδ).mpr (fun i => by
      simpa only [dist_eq_norm] using hcoeff i (Nat.le_of_lt_succ i.isLt))
  have hval : g qv < 0 := hball hnear
  dsimp only [g, qv] at hval
  rw [ofFn_coeff_window hqn.le] at hval
  have hsmall : ‖q.eval z‖ < ‖q.leadingCoeff‖ * r ^ q.natDegree := by
    rw [hqn, ← Polynomial.coeff_natDegree, hqn]
    exact sub_lt_zero.mp hval
  exact exists_root_near_of_eval_small hq z r hr.le hsmall

/-- Removing an actual root removes exactly one copy from the root multiset. -/
theorem roots_cons_divByMonic {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ} (hz : p.IsRoot z) :
    p.roots = z ::ₘ (p /ₘ (X - C z)).roots := by
  have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hz
  calc p.roots = ((X - C z) * (p /ₘ (X - C z))).roots := congrArg Polynomial.roots hfac.symm
    _ = (X - C z).roots + (p /ₘ (X - C z)).roots :=
      Polynomial.roots_mul (by rw [hfac]; exact hp)
    _ = z ::ₘ (p /ₘ (X - C z)).roots := by simp

/-- Continuity of all complex roots, matched with their multiplicities, on
every exact-degree stratum of nonzero polynomials, including degree zero. -/
theorem roots_continuous_matching :
    ∀ (n : ℕ) (p : ℂ[X]), p ≠ 0 → p.natDegree = n →
      ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ q : ℂ[X], q ≠ 0 → q.natDegree = n →
        (∀ j ≤ n, ‖q.coeff j - p.coeff j‖ < δ) →
        Multiset.Rel (fun z w : ℂ => ‖z - w‖ < ε) p.roots q.roots := by
  intro n
  induction n with
  | zero =>
    intro p hp hpn ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro q hq hqn hcoeff
    have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hpn
    have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqn
    rw [hpC, hqC, Polynomial.roots_C, Polynomial.roots_C]
    exact Multiset.Rel.zero
  | succ n ih =>
    intro p hp hpn ε hε
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by
      intro hzero
      have hnzero : p.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hzero
      omega)
    let p' := p /ₘ (X - C z)
    have hp' : p' ≠ 0 := by
      intro hzero
      have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hz
      change (X - C z) * p' = p at hfac
      rw [hzero, mul_zero] at hfac
      exact hp hfac.symm
    have hp'n : p'.natDegree = n := by
      change (p /ₘ (X - C z)).natDegree = n
      rw [Polynomial.natDegree_divByMonic p (Polynomial.monic_X_sub_C z),
        Polynomial.natDegree_X_sub_C, hpn]
      omega
    obtain ⟨η, hη, hind⟩ := ih p' hp' hp'n ε hε
    obtain ⟨κ, hκ, hdiv⟩ := divByMonic_coeff_close (n + 1) n p hpn.le z η hη
    obtain ⟨δ, hδ, hroot⟩ := exists_root_near_of_coeff_close (n + 1) p hp hpn z hz
      (min ε κ) (lt_min hε hκ)
    refine ⟨min δ κ, lt_min hδ hκ, ?_⟩
    intro q hq hqn hcoeff
    obtain ⟨w, hw, hzw⟩ := hroot q hq hqn (fun j hj => (hcoeff j hj).trans_le (min_le_left _ _))
    let q' := q /ₘ (X - C w)
    have hq' : q' ≠ 0 := by
      intro hzero
      have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hw
      change (X - C w) * q' = q at hfac
      rw [hzero, mul_zero] at hfac
      exact hq hfac.symm
    have hq'n : q'.natDegree = n := by
      change (q /ₘ (X - C w)).natDegree = n
      rw [Polynomial.natDegree_divByMonic q (Polynomial.monic_X_sub_C w),
        Polynomial.natDegree_X_sub_C, hqn]
      omega
    have hquot : ∀ j ≤ n, ‖q'.coeff j - p'.coeff j‖ < η :=
      hdiv q hqn.le (fun j hj => (hcoeff j hj).trans_le (min_le_right _ _)) w
        (by rw [norm_sub_rev]; exact hzw.trans_le (min_le_right _ _))
    have hmatch := hind q' hq' hq'n hquot
    rw [roots_cons_divByMonic hp hz, roots_cons_divByMonic hq hw]
    exact Multiset.Rel.cons (hzw.trans_le (min_le_left _ _)) hmatch

end NumStability.PolynomialRoots
