import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.MixedPivot
import ComputationalMathematics.Source.SymmetricFactorizations.RookPivoting.ExecutorAdapter
import ComputationalMathematics.Source.SymmetricFactorizations.RookPivoting.SourceClosure
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.CompletePivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.PartialPivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.RookPivoting

/-!
# RookExactTrace

Canonical owner materialized from the reviewed route contract.
-/

/-
Exact closure for.

The trace below runs the literal bounded rook search on each symmetric active
matrix, applies the selected symmetric permutation, and recurses on the exact
Schur complement.  Its derived schedule, multiplier origins, block support,
and active-matrix growth discharge every rook-specific premise of the printed
 product bound.
-/

namespace NumStability
namespace RookPivotingExecutor

open SymmetricIndefiniteAnalysis.Mixed

abbrev RookMatrix (n : ℕ) := Fin n → Fin n → ℝ

def symmetricPermute {n : ℕ} (A : RookMatrix n)
    (p : Equiv.Perm (Fin n)) : RookMatrix n :=
  fun i j => A (p i) (p j)

theorem symmetricPermute_symmetric {n : ℕ}
    (A : RookMatrix n) (p : Equiv.Perm (Fin n))
    (hA : IsSymmetricFiniteMatrix A) :
    IsSymmetricFiniteMatrix (symmetricPermute A p) := by
  intro i j
  exact hA (p i) (p j)

noncomputable def exactRookTerminalIndex {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A) :
    Fin (n + 1) :=
  rookSearchPath A 0
    (rookTerminalStep symmetricFactorBunchParlettAlpha A hA 0)

noncomputable def exactRookNextIndex {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A) :
    Fin (n + 1) :=
  rookColumnArgmax A
    (exactRookTerminalIndex A hA)

noncomputable def exactRookScalarIndex {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A) :
    Fin (n + 1) :=
  let i := exactRookTerminalIndex A hA
  if |A i i| ≥ symmetricFactorBunchParlettAlpha *
      rookColumnMax A i then i
  else rookColumnArgmax A i

noncomputable def exactRookOnePerm {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap 0 (exactRookScalarIndex A hA)

noncomputable def exactRookTwoPerm {n : ℕ}
    (A : RookMatrix (n + 2)) (hA : IsSymmetricFiniteMatrix A) :
    Equiv.Perm (Fin (n + 2)) :=
  let i := exactRookTerminalIndex A hA
  let r := rookColumnArgmax A i
  let s0 : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 i
  (Equiv.swap 1 (s0 r)).trans s0

theorem rookColumnMax_nonneg {n : ℕ}
    (A : RookMatrix n) (i : Fin n) :
    0 ≤ rookColumnMax A i := by
  unfold rookColumnMax
  positivity

theorem exactRookTerminal_stops {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A) :
    rookSearchStops symmetricFactorBunchParlettAlpha A
      (exactRookTerminalIndex A hA) := by
  exact rookTerminalStep_stops
    symmetricFactorBunchParlettAlpha A hA 0

theorem exactRookTwo_omega_pos {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A)
    (hsize : rookPivotSize symmetricFactorBunchParlettAlpha A
      (exactRookTerminalIndex A hA) = PivotSize.two) :
    0 < rookColumnMax A
      (exactRookTerminalIndex A hA) := by
  let i := exactRookTerminalIndex A hA
  let omega := rookColumnMax A i
  have homega0 : 0 ≤ omega := rookColumnMax_nonneg A i
  by_contra hnot
  have homega : omega = 0 := le_antisymm (le_of_not_gt hnot) homega0
  change rookColumnMax A i = 0 at homega
  have hone : rookPivotSize symmetricFactorBunchParlettAlpha A i =
      PivotSize.one := by
    simp [rookPivotSize, homega]
  rw [hone] at hsize
  contradiction

theorem exactRookTwo_next_ne {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A)
    (hsize : rookPivotSize symmetricFactorBunchParlettAlpha A
      (exactRookTerminalIndex A hA) = PivotSize.two) :
    rookColumnArgmax A
        (exactRookTerminalIndex A hA) ≠
      exactRookTerminalIndex A hA := by
  intro h
  have hpos := exactRookTwo_omega_pos A hA hsize
  unfold rookColumnMax at hpos
  rw [ite_eq_left h] at hpos
  simp at hpos

@[simp] theorem exactRookOnePerm_zero {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A) :
    exactRookOnePerm A hA 0 =
      exactRookScalarIndex A hA := by
  simp [exactRookOnePerm]

theorem exactRookTwoPerm_zero {n : ℕ}
    (A : RookMatrix (n + 2)) (hA : IsSymmetricFiniteMatrix A)
    (hsize : rookPivotSize symmetricFactorBunchParlettAlpha A
      (exactRookTerminalIndex A hA) = PivotSize.two) :
    exactRookTwoPerm A hA 0 =
      exactRookTerminalIndex A hA := by
  let i := exactRookTerminalIndex A hA
  let r := rookColumnArgmax A i
  have hri : r ≠ i := exactRookTwo_next_ne A hA hsize
  have hs0r : Equiv.swap (0 : Fin (n + 2)) i r ≠ 0 := by
    intro h
    have := congrArg (Equiv.swap (0 : Fin (n + 2)) i) h
    simp [hri] at this
  change (Equiv.swap 0 i)
      ((Equiv.swap 1 ((Equiv.swap 0 i) r)) 0) = i
  rw [Equiv.swap_apply_of_ne_of_ne (by simp) (Ne.symm hs0r)]
  simp

theorem exactRookTwoPerm_one {n : ℕ}
    (A : RookMatrix (n + 2)) (hA : IsSymmetricFiniteMatrix A) :
    exactRookTwoPerm A hA 1 =
      rookColumnArgmax A
        (exactRookTerminalIndex A hA) := by
  let i := exactRookTerminalIndex A hA
  let r := rookColumnArgmax A i
  change (Equiv.swap 0 i)
      ((Equiv.swap 1 ((Equiv.swap 0 i) r)) 1) = r
  simp

noncomputable def exactRookOneActive {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A) :
    RookMatrix (n + 1) :=
  symmetricPermute A (exactRookOnePerm A hA)

noncomputable def exactRookTwoActive {n : ℕ}
    (A : RookMatrix (n + 2)) (hA : IsSymmetricFiniteMatrix A) :
    RookMatrix (n + 2) :=
  symmetricPermute A (exactRookTwoPerm A hA)

noncomputable def exactSchurOne {n : ℕ}
    (A : RookMatrix (n + 1)) : RookMatrix n :=
  fun i j => A i.succ j.succ - A i.succ 0 * A j.succ 0 / A 0 0

theorem exactSchurOne_symmetric {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A) :
    IsSymmetricFiniteMatrix (exactSchurOne A) := by
  intro i j
  simp only [exactSchurOne]
  rw [hA i.succ j.succ]
  ring

noncomputable def exactMultTwo {n : ℕ}
    (A : RookMatrix (n + 2)) (i : Fin n) : Fin 2 → ℝ :=
  let e11 := A 0 0
  let e21 := A (Fin.succ 0) 0
  let e22 := A (Fin.succ 0) (Fin.succ 0)
  let c1 := A i.succ.succ 0
  let c2 := A i.succ.succ (Fin.succ 0)
  fun p => Fin.cases
    (c1 * (e22 / (e11 * e22 - e21 ^ 2)) +
      c2 * (-(e21 / (e11 * e22 - e21 ^ 2))))
    (fun _ =>
      c1 * (-(e21 / (e11 * e22 - e21 ^ 2))) +
        c2 * (e11 / (e11 * e22 - e21 ^ 2))) p

@[simp] theorem exactMultTwo_zero {n : ℕ}
    (A : RookMatrix (n + 2)) (i : Fin n) :
    exactMultTwo A i 0 =
      A i.succ.succ 0 *
          (A (Fin.succ 0) (Fin.succ 0) /
            (A 0 0 * A (Fin.succ 0) (Fin.succ 0) - A (Fin.succ 0) 0 ^ 2)) +
        A i.succ.succ (Fin.succ 0) *
          (-(A (Fin.succ 0) 0 /
            (A 0 0 * A (Fin.succ 0) (Fin.succ 0) - A (Fin.succ 0) 0 ^ 2))) := by
  rfl

@[simp] theorem exactMultTwo_one {n : ℕ}
    (A : RookMatrix (n + 2)) (i : Fin n) :
    exactMultTwo A i 1 =
      A i.succ.succ 0 *
          (-(A (Fin.succ 0) 0 /
            (A 0 0 * A (Fin.succ 0) (Fin.succ 0) - A (Fin.succ 0) 0 ^ 2))) +
        A i.succ.succ (Fin.succ 0) *
          (A 0 0 /
            (A 0 0 * A (Fin.succ 0) (Fin.succ 0) - A (Fin.succ 0) 0 ^ 2)) := by
  rfl

noncomputable def exactSchurTwo {n : ℕ}
    (A : RookMatrix (n + 2)) : RookMatrix n :=
  fun i j =>
    A i.succ.succ j.succ.succ -
      (exactMultTwo A i 0 * A j.succ.succ 0 +
        exactMultTwo A i 1 * A j.succ.succ (Fin.succ 0))

theorem exactSchurTwo_symmetric {n : ℕ}
    (A : RookMatrix (n + 2)) (hA : IsSymmetricFiniteMatrix A) :
    IsSymmetricFiniteMatrix (exactSchurTwo A) := by
  intro i j
  simp only [exactSchurTwo, exactMultTwo_zero,
    exactMultTwo_one]
  rw [hA i.succ.succ j.succ.succ]
  rw [hA i.succ.succ 0, hA i.succ.succ (Fin.succ 0)]
  rw [hA j.succ.succ 0, hA j.succ.succ (Fin.succ 0)]
  ring

inductive ExactRookTrace :
    {n : ℕ} → (A : RookMatrix n) → Type
  | nil (A : RookMatrix 0) : ExactRookTrace A
  | one {n : ℕ} (A : RookMatrix (n + 1))
      (hA : IsSymmetricFiniteMatrix A)
      (hsize : rookPivotSize symmetricFactorBunchParlettAlpha
        A (exactRookTerminalIndex A hA) = PivotSize.one)
      (tail : ExactRookTrace
        (exactSchurOne (exactRookOneActive A hA))) :
      ExactRookTrace A
  | two {n : ℕ} (A : RookMatrix (n + 2))
      (hA : IsSymmetricFiniteMatrix A)
      (hsize : rookPivotSize symmetricFactorBunchParlettAlpha
        A (exactRookTerminalIndex A hA) = PivotSize.two)
      (tail : ExactRookTrace
        (exactSchurTwo (exactRookTwoActive A hA))) :
      ExactRookTrace A

noncomputable def ExactRookTrace.schedule :
    {n : ℕ} → {A : RookMatrix n} → ExactRookTrace A →
      PivotSchedule n
  | _, _, .nil _ => .nil
  | _, _, .one _ _ _ tail => tail.schedule.consOne
  | _, _, .two _ _ _ tail => tail.schedule.consTwo

theorem exactRookPivotSize_finOne
    (A : RookMatrix 1) (hA : IsSymmetricFiniteMatrix A) :
    rookPivotSize symmetricFactorBunchParlettAlpha A
      (exactRookTerminalIndex A hA) = PivotSize.one := by
  let i := exactRookTerminalIndex A hA
  have hi : i = 0 := Fin.eq_zero i
  have harg : rookColumnArgmax A i = i := by
    calc
      rookColumnArgmax A i = 0 := Fin.eq_zero _
      _ = i := hi.symm
  have hcol : rookColumnMax A i = 0 := by
    unfold rookColumnMax
    rw [ite_eq_left harg]
    simp
  change rookPivotSize symmetricFactorBunchParlettAlpha A i =
    PivotSize.one
  unfold rookPivotSize
  rw [hcol]
  simp

theorem nonempty_exactRookTrace :
    ∀ {n : ℕ} (A : RookMatrix n),
      IsSymmetricFiniteMatrix A → Nonempty (ExactRookTrace A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A hA
      cases n with
      | zero =>
          exact ⟨.nil A⟩
      | succ m =>
          let i := exactRookTerminalIndex A hA
          cases hsize : rookPivotSize
              symmetricFactorBunchParlettAlpha A i with
          | one =>
              let B := exactRookOneActive A hA
              have hB : IsSymmetricFiniteMatrix B :=
                symmetricPermute_symmetric A _ hA
              let S := exactSchurOne B
              have hS : IsSymmetricFiniteMatrix S :=
                exactSchurOne_symmetric B hB
              let tail : ExactRookTrace S :=
                Classical.choice (ih m (by omega) S hS)
              exact ⟨.one A hA hsize tail⟩
          | two =>
              cases m with
              | zero =>
                  have hone := exactRookPivotSize_finOne A hA
                  rw [hone] at hsize
                  contradiction
              | succ k =>
                  let B := exactRookTwoActive A hA
                  have hB : IsSymmetricFiniteMatrix B :=
                    symmetricPermute_symmetric A _ hA
                  let S := exactSchurTwo B
                  have hS : IsSymmetricFiniteMatrix S :=
                    exactSchurTwo_symmetric B hB
                  let tail : ExactRookTrace S :=
                    Classical.choice (ih k (by omega) S hS)
                  exact ⟨.two A hA hsize tail⟩

noncomputable def ExactRookTrace.L :
    {n : ℕ} → {A : RookMatrix n} → ExactRookTrace A →
      RookMatrix n
  | _, _, .nil _ => fun i _ => Fin.elim0 i
  | _, _, .one A hA _ tail =>
      let B := exactRookOneActive A hA
      fun I J =>
        Fin.cases (Fin.cases 1 (fun _ => 0) J)
          (fun i => Fin.cases (B i.succ 0 / B 0 0)
            (fun j => tail.L i j) J) I
  | _, _, .two A hA _ tail =>
      let B := exactRookTwoActive A hA
      fun I J =>
        Fin.cases
          (Fin.cases 1 (fun l => Fin.cases 0 (fun _ => 0) l) J)
          (fun k => Fin.cases
            (Fin.cases 0 (fun l => Fin.cases 1 (fun _ => 0) l) J)
            (fun i => Fin.cases (exactMultTwo B i 0)
              (fun l => Fin.cases (exactMultTwo B i 1)
                (fun j => tail.L i j) l) J)
            k) I

noncomputable def ExactRookTrace.D :
    {n : ℕ} → {A : RookMatrix n} → ExactRookTrace A →
      RookMatrix n
  | _, _, .nil _ => fun i _ => Fin.elim0 i
  | _, _, .one A hA _ tail =>
      let B := exactRookOneActive A hA
      fun I J =>
        Fin.cases (Fin.cases (B 0 0) (fun _ => 0) J)
          (fun i => Fin.cases 0 (fun j => tail.D i j) J) I
  | _, _, .two A hA _ tail =>
      let B := exactRookTwoActive A hA
      fun I J =>
        Fin.cases
          (Fin.cases (B 0 0)
            (fun l => Fin.cases (B 0 (Fin.succ 0)) (fun _ => 0) l) J)
          (fun k => Fin.cases
            (Fin.cases (B (Fin.succ 0) 0)
              (fun l => Fin.cases (B (Fin.succ 0) (Fin.succ 0))
                (fun _ => 0) l) J)
            (fun i => Fin.cases 0
              (fun l => Fin.cases 0 (fun j => tail.D i j) l) J)
            k) I

@[simp] theorem ExactRookTrace.L_one_00 {n : ℕ}
    (A : RookMatrix (n + 1)) (hA) (hsize) (tail) :
    (ExactRookTrace.one A hA hsize tail).L 0 0 = 1 := by
  simp [ExactRookTrace.L]

theorem exactRookOne_pivot_data {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A)
    (hsize : rookPivotSize symmetricFactorBunchParlettAlpha A
      (exactRookTerminalIndex A hA) = PivotSize.one) :
    let B := exactRookOneActive A hA
    ∃ omega : ℝ, 0 ≤ omega ∧
      omega = rookColumnMax A
        (exactRookScalarIndex A hA) ∧
      symmetricFactorBunchParlettAlpha * omega ≤ |B 0 0| ∧
      ∀ j : Fin n, |B j.succ 0| ≤ omega := by
  let i := exactRookTerminalIndex A hA
  let r := rookColumnArgmax A i
  let q := exactRookScalarIndex A hA
  let p := exactRookOnePerm A hA
  let B := exactRookOneActive A hA
  by_cases hfirst : |A i i| ≥ symmetricFactorBunchParlettAlpha *
      rookColumnMax A i
  · have hq : q = i := by
      simp [q, exactRookScalarIndex, i, hfirst]
    have hp0 : p 0 = q := by
      change exactRookScalarIndex A hA = q
      rfl
    refine ⟨rookColumnMax A i,
      rookColumnMax_nonneg A i, ?_, ?_, ?_⟩
    · rw [show exactRookScalarIndex A hA = q by rfl, hq]
    · change symmetricFactorBunchParlettAlpha *
        rookColumnMax A i ≤ |A (p 0) (p 0)|
      rw [hp0, hq]
      exact hfirst
    · intro j
      change |A (p j.succ) (p 0)| ≤ rookColumnMax A i
      rw [hp0, hq]
      have hne : p j.succ ≠ i := by
        intro h
        have hp : p j.succ = p 0 := by simpa [hp0, hq] using h
        have := p.injective hp
        simp at this
      simpa [hne] using rookColumnMax_spec A i (p j.succ)
  · have hsecond :
        |A r r| ≥ symmetricFactorBunchParlettAlpha *
          rookColumnMax A r := by
      by_contra hnot
      have htwo : rookPivotSize symmetricFactorBunchParlettAlpha A i =
          PivotSize.two := by
        simp [rookPivotSize, r, hfirst, hnot]
      rw [htwo] at hsize
      contradiction
    have hq : q = r := by
      simp [q, exactRookScalarIndex, i, r, hfirst]
    have hp0 : p 0 = q := by
      change exactRookScalarIndex A hA = q
      rfl
    refine ⟨rookColumnMax A r,
      rookColumnMax_nonneg A r, ?_, ?_, ?_⟩
    · rw [show exactRookScalarIndex A hA = q by rfl, hq]
    · change symmetricFactorBunchParlettAlpha *
        rookColumnMax A r ≤ |A (p 0) (p 0)|
      rw [hp0, hq]
      exact hsecond
    · intro j
      change |A (p j.succ) (p 0)| ≤ rookColumnMax A r
      rw [hp0, hq]
      have hne : p j.succ ≠ r := by
        intro h
        have hp : p j.succ = p 0 := by simpa [hp0, hq] using h
        have := p.injective hp
        simp at this
      simpa [hne] using rookColumnMax_spec A r (p j.succ)

theorem exactRookTwo_pivot_data {n : ℕ}
    (A : RookMatrix (n + 2)) (hA : IsSymmetricFiniteMatrix A)
    (hsize : rookPivotSize symmetricFactorBunchParlettAlpha A
      (exactRookTerminalIndex A hA) = PivotSize.two) :
    let B := exactRookTwoActive A hA
    ∃ omega : ℝ, 0 < omega ∧
      omega = rookColumnMax A
        (exactRookTerminalIndex A hA) ∧
      |B 0 0| ≤ symmetricFactorBunchParlettAlpha * omega ∧
      |B (Fin.succ 0) (Fin.succ 0)| ≤
        symmetricFactorBunchParlettAlpha * omega ∧
      B (Fin.succ 0) 0 ^ 2 = omega ^ 2 ∧
      ∀ j : Fin n,
        |B j.succ.succ 0| ≤ omega ∧
        |B j.succ.succ (Fin.succ 0)| ≤ omega := by
  let i := exactRookTerminalIndex A hA
  let r := rookColumnArgmax A i
  let omega := rookColumnMax A i
  let p := exactRookTwoPerm A hA
  let B := exactRookTwoActive A hA
  have homega : 0 < omega :=
    exactRookTwo_omega_pos A hA hsize
  have hstop : rookSearchStops symmetricFactorBunchParlettAlpha A i :=
    exactRookTerminal_stops A hA
  obtain ⟨hii, hrr, heq, hriabs⟩ :=
    rook_twoByTwo_terminal_pivot_data
      symmetricFactorBunchParlettAlpha A i hstop hsize homega
  have hp0 : p 0 = i :=
    exactRookTwoPerm_zero A hA hsize
  have hp1 : p 1 = r :=
    exactRookTwoPerm_one A hA
  refine ⟨omega, homega, rfl, ?_, ?_, ?_, ?_⟩
  · change |A (p 0) (p 0)| ≤ symmetricFactorBunchParlettAlpha * omega
    rw [hp0]
    exact le_of_lt hii
  · change |A (p 1) (p 1)| ≤ symmetricFactorBunchParlettAlpha * omega
    rw [hp1]
    exact le_of_lt hrr
  · change A (p 1) (p 0) ^ 2 = omega ^ 2
    rw [hp0, hp1, ← sq_abs, hriabs]
  · intro j
    have hpi : p j.succ.succ ≠ i := by
      intro h
      have hp : p j.succ.succ = p 0 := by simpa [hp0] using h
      have := p.injective hp
      simp at this
    have hpr : p j.succ.succ ≠ r := by
      intro h
      have hp : p j.succ.succ = p 1 := by simpa [hp1] using h
      have := p.injective hp
      have hval := congrArg Fin.val this
      simp at hval
    constructor
    · change |A (p j.succ.succ) (p 0)| ≤ omega
      rw [hp0]
      simpa [hpi] using rookColumnMax_spec A i (p j.succ.succ)
    · change |A (p j.succ.succ) (p 1)| ≤ omega
      rw [hp1]
      calc
        |A (p j.succ.succ) r| ≤ rookColumnMax A r := by
          simpa [hpr] using
            rookColumnMax_spec A r (p j.succ.succ)
        _ = omega := heq

theorem ExactRookTrace.multiplierOrigin
    {n : ℕ} {A : RookMatrix n} (t : ExactRookTrace A) :
    ∀ i j : Fin n,
      RookMultiplierOrigin symmetricFactorBunchParlettAlpha
        (t.L i j) := by
  induction t with
  | nil A =>
      intro i
      exact Fin.elim0 i
  | @one n A hA hsize tail ih =>
      let B := exactRookOneActive A hA
      obtain ⟨omega, homega, _homega_eq, hpivot, hcolumn⟩ :=
        exactRookOne_pivot_data A hA hsize
      intro i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simpa [ExactRookTrace.L] using
            (RookMultiplierOrigin.one
              (α := symmetricFactorBunchParlettAlpha))
        · simpa [ExactRookTrace.L] using
            (RookMultiplierOrigin.zero
              (α := symmetricFactorBunchParlettAlpha))
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · change RookMultiplierOrigin
            symmetricFactorBunchParlettAlpha (B i.succ 0 / B 0 0)
          exact RookMultiplierOrigin.scalar
            (B 0 0) omega (B i.succ 0) homega hpivot (hcolumn i)
        · simpa [ExactRookTrace.L] using ih i j
  | @two n A hA hsize tail ih =>
      let B := exactRookTwoActive A hA
      obtain ⟨omega, homega, _homega_eq, he11, he22, he21, hcolumn⟩ :=
        exactRookTwo_pivot_data A hA hsize
      intro i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simpa [ExactRookTrace.L] using
            (RookMultiplierOrigin.one
              (α := symmetricFactorBunchParlettAlpha))
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · simpa [ExactRookTrace.L] using!
              (RookMultiplierOrigin.zero
                (α := symmetricFactorBunchParlettAlpha))
          · simpa [ExactRookTrace.L] using
              (RookMultiplierOrigin.zero
                (α := symmetricFactorBunchParlettAlpha))
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · simpa [ExactRookTrace.L] using!
              (RookMultiplierOrigin.zero
                (α := symmetricFactorBunchParlettAlpha))
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
            · simpa [ExactRookTrace.L] using!
                (RookMultiplierOrigin.one
                  (α := symmetricFactorBunchParlettAlpha))
            · simpa [ExactRookTrace.L] using!
                (RookMultiplierOrigin.zero
                  (α := symmetricFactorBunchParlettAlpha))
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · change RookMultiplierOrigin
              symmetricFactorBunchParlettAlpha
                (exactMultTwo B i 0)
            exact RookMultiplierOrigin.blockLeft
              (B i.succ.succ 0) (B i.succ.succ (Fin.succ 0))
              (B 0 0) (B (Fin.succ 0) (Fin.succ 0))
              (B (Fin.succ 0) 0) omega homega he11 he22 he21
              (hcolumn i).1 (hcolumn i).2
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
            · change RookMultiplierOrigin
                symmetricFactorBunchParlettAlpha
                  (exactMultTwo B i 1)
              exact RookMultiplierOrigin.blockRight
                (B i.succ.succ 0) (B i.succ.succ (Fin.succ 0))
                (B 0 0) (B (Fin.succ 0) (Fin.succ 0))
                (B (Fin.succ 0) 0) omega homega he11 he22 he21
                (hcolumn i).1 (hcolumn i).2
            · simpa [ExactRookTrace.L] using ih i j

theorem ExactRookTrace.blockDiagonalSupport
    {n : ℕ} {A : RookMatrix n} (t : ExactRookTrace A) :
    RookBlockDiagonalSupport t.D
      (mixedSchedulePartner t.schedule) := by
  induction t with
  | nil A =>
      intro i
      exact Fin.elim0 i
  | @one n A hA hsize tail ih =>
      intro i j hji hjpartner
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · exact False.elim (hji rfl)
        · simp [ExactRookTrace.D]
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simp [ExactRookTrace.D]
        · change tail.D i j = 0
          apply ih i j
          · intro h
            apply hji
            exact congrArg Fin.succ h
          · intro h
            apply hjpartner
            simpa [ExactRookTrace.schedule] using congrArg Fin.succ h
  | @two n A hA hsize tail ih =>
      intro i j hji hjpartner
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · exact False.elim (hji rfl)
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · exact False.elim (hjpartner rfl)
          · simp [ExactRookTrace.D]
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · exact False.elim (hjpartner rfl)
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
            · exact False.elim (hji rfl)
            · rfl
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · simp [ExactRookTrace.D]
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
            · rfl
            · change tail.D i j = 0
              apply ih i j
              · intro h
                apply hji
                exact congrArg Fin.succ (congrArg Fin.succ h)
              · intro h
                apply hjpartner
                simpa [ExactRookTrace.schedule] using
                  congrArg Fin.succ (congrArg Fin.succ h)

theorem rookColumnMax_le_of_entry_bound {n : ℕ}
    (A : RookMatrix n) (mu : ℝ)
    (hbound : ∀ i j : Fin n, |A i j| ≤ mu) (i : Fin n) :
    rookColumnMax A i ≤ mu := by
  unfold rookColumnMax
  split_ifs with h
  · simpa using (show 0 ≤ mu from (abs_nonneg (A i i)).trans (hbound i i))
  · exact hbound _ _

theorem exactRookOneActive_entry_bound {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A)
    (mu : ℝ) (hbound : ∀ i j, |A i j| ≤ mu) :
    ∀ i j, |exactRookOneActive A hA i j| ≤ mu := by
  intro i j
  exact hbound _ _

theorem exactRookTwoActive_entry_bound {n : ℕ}
    (A : RookMatrix (n + 2)) (hA : IsSymmetricFiniteMatrix A)
    (mu : ℝ) (hbound : ∀ i j, |A i j| ≤ mu) :
    ∀ i j, |exactRookTwoActive A hA i j| ≤ mu := by
  intro i j
  exact hbound _ _

theorem exactRookOne_schur_entry_bound {n : ℕ}
    (A : RookMatrix (n + 1)) (hA : IsSymmetricFiniteMatrix A)
    (hsize : rookPivotSize symmetricFactorBunchParlettAlpha A
      (exactRookTerminalIndex A hA) = PivotSize.one)
    (mu : ℝ) (hmu : 0 ≤ mu) (hbound : ∀ i j, |A i j| ≤ mu) :
    ∀ i j : Fin n,
      |exactSchurOne
        (exactRookOneActive A hA) i j| ≤
      (1 + symmetricFactorBunchParlettAlpha⁻¹) * mu := by
  let B := exactRookOneActive A hA
  have hB : ∀ i j, |B i j| ≤ mu :=
    exactRookOneActive_entry_bound A hA mu hbound
  obtain ⟨omega, homega, homega_eq, hpivot, hcolumn⟩ :=
    exactRookOne_pivot_data A hA hsize
  have homega_le : omega ≤ mu := by
    rw [homega_eq]
    exact rookColumnMax_le_of_entry_bound A mu hbound _
  intro i j
  change |B i.succ j.succ - B i.succ 0 * B j.succ 0 / B 0 0| ≤
    (1 + symmetricFactorBunchParlettAlpha⁻¹) * mu
  by_cases homega_zero : omega = 0
  · have hci : B i.succ 0 = 0 := by
      apply abs_eq_zero.mp
      exact le_antisymm ((hcolumn i).trans_eq homega_zero) (abs_nonneg _)
    have hcj : B j.succ 0 = 0 := by
      apply abs_eq_zero.mp
      exact le_antisymm ((hcolumn j).trans_eq homega_zero) (abs_nonneg _)
    rw [hci, hcj]
    simp only [zero_mul, zero_div, sub_zero]
    exact (hB i.succ j.succ).trans (le_mul_of_one_le_left hmu (by
      have hα : 0 < symmetricFactorBunchParlettAlpha := by
        simpa [symmetricFactorBunchParlettAlpha] using bunch_parlett_alpha_pos
      exact le_add_of_nonneg_right (inv_nonneg.mpr (le_of_lt hα))))
  · have homega_pos : 0 < omega := lt_of_le_of_ne homega (Ne.symm homega_zero)
    have hα : 0 < symmetricFactorBunchParlettAlpha := by
      simpa [symmetricFactorBunchParlettAlpha] using bunch_parlett_alpha_pos
    have hmult : |B i.succ 0 / B 0 0| ≤
        1 / symmetricFactorBunchParlettAlpha :=
      symmetricFactorOneByOne_multiplier_bound
        (B i.succ 0) (B 0 0) omega symmetricFactorBunchParlettAlpha
        hα homega_pos (hcolumn i) hpivot
    have hcorr : |B i.succ 0 * B j.succ 0 / B 0 0| ≤
        symmetricFactorBunchParlettAlpha⁻¹ * mu := by
      rw [show B i.succ 0 * B j.succ 0 / B 0 0 =
          (B i.succ 0 / B 0 0) * B j.succ 0 by ring, abs_mul]
      calc
        |B i.succ 0 / B 0 0| * |B j.succ 0| ≤
            (1 / symmetricFactorBunchParlettAlpha) * omega :=
          mul_le_mul hmult (hcolumn j) (abs_nonneg _)
            (by positivity)
        _ ≤ (1 / symmetricFactorBunchParlettAlpha) * mu :=
          mul_le_mul_of_nonneg_left homega_le (by positivity)
        _ = symmetricFactorBunchParlettAlpha⁻¹ * mu := by
          rw [one_div]
    calc
      |B i.succ j.succ - B i.succ 0 * B j.succ 0 / B 0 0| ≤
          |B i.succ j.succ| + |B i.succ 0 * B j.succ 0 / B 0 0| :=
        abs_sub _ _
      _ ≤ mu + symmetricFactorBunchParlettAlpha⁻¹ * mu :=
        add_le_add (hB i.succ j.succ) hcorr
      _ = (1 + symmetricFactorBunchParlettAlpha⁻¹) * mu := by ring

theorem exactRookTwo_schur_entry_bound {n : ℕ}
    (A : RookMatrix (n + 2)) (hA : IsSymmetricFiniteMatrix A)
    (hsize : rookPivotSize symmetricFactorBunchParlettAlpha A
      (exactRookTerminalIndex A hA) = PivotSize.two)
    (mu : ℝ) (_hmu : 0 ≤ mu) (hbound : ∀ i j, |A i j| ≤ mu) :
    ∀ i j : Fin n,
      |exactSchurTwo
        (exactRookTwoActive A hA) i j| ≤
      (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ 2 * mu := by
  let B := exactRookTwoActive A hA
  have hB : ∀ i j, |B i j| ≤ mu :=
    exactRookTwoActive_entry_bound A hA mu hbound
  obtain ⟨omega, homega, homega_eq, he11, he22, he21, hcolumn⟩ :=
    exactRookTwo_pivot_data A hA hsize
  have homega_le : omega ≤ mu := by
    rw [homega_eq]
    exact rookColumnMax_le_of_entry_bound A mu hbound _
  have hα : 0 < symmetricFactorBunchParlettAlpha := by
    simpa [symmetricFactorBunchParlettAlpha] using bunch_parlett_alpha_pos
  have hα1 : symmetricFactorBunchParlettAlpha < 1 := by
    simpa [symmetricFactorBunchParlettAlpha] using bunch_parlett_alpha_lt_one
  let K : ℝ :=
    ((1 - symmetricFactorBunchParlettAlpha ^ 2) * omega)⁻¹
  have hden : 0 <
      (1 - symmetricFactorBunchParlettAlpha ^ 2) * omega := by
    apply mul_pos
    · nlinarith
    · exact homega
  have hK : (1 - symmetricFactorBunchParlettAlpha ^ 2) * omega * K = 1 :=
    mul_inv_cancel₀ (ne_of_gt hden)
  have hrowsum : ∀ i : Fin n,
      |exactMultTwo B i 0| +
          |exactMultTwo B i 1| ≤
        2 / (1 - symmetricFactorBunchParlettAlpha) := by
    intro i
    simpa [exactMultTwo_zero,
      exactMultTwo_one] using
      twoByTwo_multiplier_row_sum_bound_of_block
        (B i.succ.succ 0) (B i.succ.succ (Fin.succ 0))
        (B 0 0) (B (Fin.succ 0) (Fin.succ 0))
        (B (Fin.succ 0) 0) omega
        (symmetricFactorBunchParlettAlpha * omega)
        symmetricFactorBunchParlettAlpha K
        (mul_nonneg (le_of_lt hα) (le_of_lt homega))
        (le_of_lt hα) hα1 homega he11 he22 he21 (le_refl _) hK
        (hcolumn i).1 (hcolumn i).2
  intro i j
  let correction :=
    exactMultTwo B i 0 * B j.succ.succ 0 +
      exactMultTwo B i 1 * B j.succ.succ (Fin.succ 0)
  have hcoeff0 : 0 ≤ 2 / (1 - symmetricFactorBunchParlettAlpha) := by
    exact div_nonneg (by norm_num) (le_of_lt (sub_pos.mpr hα1))
  have hcorr : |correction| ≤
      (2 / (1 - symmetricFactorBunchParlettAlpha)) * mu := by
    calc
      |correction| ≤
          |exactMultTwo B i 0| * |B j.succ.succ 0| +
            |exactMultTwo B i 1| *
              |B j.succ.succ (Fin.succ 0)| := by
        dsimp [correction]
        simpa [abs_mul] using abs_add_le
          (exactMultTwo B i 0 * B j.succ.succ 0)
          (exactMultTwo B i 1 * B j.succ.succ (Fin.succ 0))
      _ ≤ |exactMultTwo B i 0| * omega +
          |exactMultTwo B i 1| * omega :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hcolumn j).1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hcolumn j).2 (abs_nonneg _))
      _ = (|exactMultTwo B i 0| +
          |exactMultTwo B i 1|) * omega := by ring
      _ ≤ (2 / (1 - symmetricFactorBunchParlettAlpha)) * omega :=
        mul_le_mul_of_nonneg_right (hrowsum i) (le_of_lt homega)
      _ ≤ (2 / (1 - symmetricFactorBunchParlettAlpha)) * mu :=
        mul_le_mul_of_nonneg_left homega_le hcoeff0
  change |B i.succ.succ j.succ.succ - correction| ≤
    (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ 2 * mu
  calc
    |B i.succ.succ j.succ.succ - correction| ≤
        |B i.succ.succ j.succ.succ| + |correction| := abs_sub _ _
    _ ≤ mu + (2 / (1 - symmetricFactorBunchParlettAlpha)) * mu :=
      add_le_add (hB i.succ.succ j.succ.succ) hcorr
    _ = (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ 2 * mu := by
      rw [show symmetricFactorBunchParlettAlpha⁻¹ =
        1 / symmetricFactorBunchParlettAlpha by simp]
      rw [growth_balance]
      ring

theorem rookGrowthFactor_one_le :
    1 ≤ 1 + symmetricFactorBunchParlettAlpha⁻¹ := by
  have hα : 0 ≤ symmetricFactorBunchParlettAlpha := by
    exact le_of_lt (by
      simpa [symmetricFactorBunchParlettAlpha] using bunch_parlett_alpha_pos)
  exact le_add_of_nonneg_right (inv_nonneg.mpr hα)

theorem ExactRookTrace.D_entry_bound
    {n : ℕ} {A : RookMatrix n}
    (t : ExactRookTrace A) :
    ∀ (mu : ℝ), 0 ≤ mu → (∀ i j : Fin n, |A i j| ≤ mu) →
      ∀ i j : Fin n,
        |t.D i j| ≤
          (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n - 1) * mu := by
  induction t with
  | nil A =>
      intro mu hmu hbound i
      exact Fin.elim0 i
  | @one n A hA hsize tail ih =>
      intro mu hmu hbound i j
      let B := exactRookOneActive A hA
      have hB : ∀ i j, |B i j| ≤ mu :=
        exactRookOneActive_entry_bound A hA mu hbound
      have hfactor : 1 ≤ 1 + symmetricFactorBunchParlettAlpha⁻¹ :=
        rookGrowthFactor_one_le
      have hmu_le : mu ≤
          (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ n * mu := by
        exact le_mul_of_one_le_left hmu (one_le_pow₀ hfactor)
      have htarget_nonneg : 0 ≤
          (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ n * mu :=
        hmu.trans hmu_le
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simpa [ExactRookTrace.D, B] using
            (hB (0 : Fin (n + 1)) (0 : Fin (n + 1))).trans hmu_le
        · simpa [ExactRookTrace.D] using htarget_nonneg
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simpa [ExactRookTrace.D] using htarget_nonneg
        · have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
          calc
            |(ExactRookTrace.one A hA hsize tail).D i.succ j.succ| =
                |tail.D i j| := by rfl
            _ ≤ (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n - 1) *
                ((1 + symmetricFactorBunchParlettAlpha⁻¹) * mu) :=
              ih ((1 + symmetricFactorBunchParlettAlpha⁻¹) * mu)
                (mul_nonneg
                  (le_trans (by norm_num) hfactor) hmu)
                (exactRookOne_schur_entry_bound
                  A hA hsize mu hmu hbound) i j
            _ = (1 + symmetricFactorBunchParlettAlpha⁻¹) ^
                  ((n - 1) + 1) * mu := by
              rw [pow_succ]
              ring
            _ = (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ n * mu := by
              rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
            _ = (1 + symmetricFactorBunchParlettAlpha⁻¹) ^
                  ((n + 1) - 1) * mu := by simp
  | @two n A hA hsize tail ih =>
      intro mu hmu hbound i j
      let B := exactRookTwoActive A hA
      have hB : ∀ i j, |B i j| ≤ mu :=
        exactRookTwoActive_entry_bound A hA mu hbound
      have hfactor : 1 ≤ 1 + symmetricFactorBunchParlettAlpha⁻¹ :=
        rookGrowthFactor_one_le
      have hmu_le : mu ≤
          (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n + 1) * mu := by
        exact le_mul_of_one_le_left hmu (one_le_pow₀ hfactor)
      have htarget_nonneg : 0 ≤
          (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n + 1) * mu :=
        hmu.trans hmu_le
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simpa [ExactRookTrace.D, B] using
            (hB (0 : Fin (n + 2)) (0 : Fin (n + 2))).trans hmu_le
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · simpa [ExactRookTrace.D, B] using!
              (hB (0 : Fin (n + 2)) (Fin.succ 0)).trans hmu_le
          · simpa [ExactRookTrace.D] using htarget_nonneg
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · simpa [ExactRookTrace.D, B] using!
              (hB (Fin.succ 0) (0 : Fin (n + 2))).trans hmu_le
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
            · simpa [ExactRookTrace.D, B] using!
                (hB (Fin.succ 0) (Fin.succ 0)).trans hmu_le
            · change |0| ≤
                (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n + 1) * mu
              simpa using htarget_nonneg
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · simpa [ExactRookTrace.D] using htarget_nonneg
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
            · change |0| ≤
                (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n + 1) * mu
              simpa using htarget_nonneg
            · have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
              calc
                |(ExactRookTrace.two A hA hsize tail).D
                    i.succ.succ j.succ.succ| = |tail.D i j| := by rfl
                _ ≤ (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n - 1) *
                    ((1 + symmetricFactorBunchParlettAlpha⁻¹) ^ 2 * mu) :=
                  ih ((1 + symmetricFactorBunchParlettAlpha⁻¹) ^ 2 * mu)
                    (mul_nonneg (pow_nonneg
                      (le_trans (by norm_num) hfactor) _) hmu)
                    (exactRookTwo_schur_entry_bound
                      A hA hsize mu hmu hbound) i j
                _ = (1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n + 1) * mu := by
                  rw [← mul_assoc, ← pow_add]
                  congr 2
                  omega
                _ = (1 + symmetricFactorBunchParlettAlpha⁻¹) ^
                      ((n + 2) - 1) * mu := by simp

/-- The exact bounded-search trace supplies the property
(3) without any caller-provided origin, support, or growth certificate. -/
theorem ExactRookTrace.symmetricFactorProduct_bound
    {n : ℕ} {A : RookMatrix n}
    (t : ExactRookTrace A) (hn : 0 < n)
    (Amax : ℝ) (hAmax : 0 ≤ Amax)
    (hbound : ∀ i j : Fin n, |A i j| ≤ Amax) :
    bunchKaufmanMaxEntryProductBound n
      (bunchKaufmanProductMax n hn t.L t.D)
      ((1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n - 1)) Amax := by
  apply rook_product_bound hn t.L t.D
    (mixedSchedulePartner t.schedule)
    ((1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n - 1)) Amax
  · exact pow_nonneg
      (le_trans (by norm_num) rookGrowthFactor_one_le) _
  · exact hAmax
  · exact t.multiplierOrigin
  · exact t.blockDiagonalSupport
  · exact t.D_entry_bound Amax hAmax hbound

/-- Every symmetric matrix has a literal bounded-search rook trace whose exact
factors satisfy the product certificate. -/
theorem exists_exactRookTrace_product_bound
    {n : ℕ} (hn : 0 < n) (A : RookMatrix n)
    (hA : IsSymmetricFiniteMatrix A)
    (Amax : ℝ) (hAmax : 0 ≤ Amax)
    (hbound : ∀ i j : Fin n, |A i j| ≤ Amax) :
    ∃ t : ExactRookTrace A,
      bunchKaufmanMaxEntryProductBound n
        (bunchKaufmanProductMax n hn t.L t.D)
        ((1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n - 1)) Amax := by
  let t : ExactRookTrace A :=
    Classical.choice (nonempty_exactRookTrace A hA)
  exact ⟨t, t.symmetricFactorProduct_bound hn Amax hAmax hbound⟩

/-- Final handoff for a trace-produced exact rook factor pair.
The remaining input is precisely the generic block-LDLᵀ rounding certificate
all rook-specific numerical certificates are discharged by
the bounded-search trace. -/
theorem ExactRookTrace.symmetricFactorBackward_error
    {n : ℕ} {Atrace : RookMatrix n}
    (t : ExactRookTrace Atrace) (hn : 0 < n)
    (A : RookMatrix n) (σ : Fin n → Fin n)
    (ε Amax : ℝ) (hε : 0 ≤ ε) (hAmax : 0 ≤ Amax)
    (hbound : ∀ i j : Fin n, |Atrace i j| ≤ Amax)
    (hbe : BlockLDLTBackwardError n A t.L t.D σ ε) :
    ∃ ΔA1 ΔA2 : Fin n → Fin n → ℝ,
      (∀ i j : Fin n,
        |ΔA1 i j| ≤ ε *
          (36 * (n : ℝ) *
            ((1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n - 1)) * Amax)) ∧
      (∀ i j : Fin n,
        |ΔA2 i j| ≤ ε *
          (36 * (n : ℝ) *
            ((1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n - 1)) * Amax)) ∧
      (∀ i j : Fin n,
        ∑ k₁ : Fin n, ∑ k₂ : Fin n,
          t.L i k₁ * t.D k₁ k₂ * t.L j k₂ =
            A (σ i) (σ j) + ΔA1 i j) := by
  exact rook_backward_error hn A t.L t.D σ
    (mixedSchedulePartner t.schedule) ε
    ((1 + symmetricFactorBunchParlettAlpha⁻¹) ^ (n - 1)) Amax
    hε (pow_nonneg
      (le_trans (by norm_num) rookGrowthFactor_one_le) _)
    hAmax hbe t.multiplierOrigin
    t.blockDiagonalSupport (t.D_entry_bound Amax hAmax hbound)


end RookPivotingExecutor
end NumStability
