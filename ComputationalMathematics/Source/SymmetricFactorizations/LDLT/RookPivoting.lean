import ComputationalMathematics.Algorithms.LinearSystems.SymmetricIndefinite.ErrorAnalysis.BlockLDLT
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.CompletePivoting

/-!
# RookPivoting

Canonical owner materialized from the reviewed route contract.
-/

namespace NumStability

open scoped BigOperators

/-! ## Rook pivoting-/

/-- source decision predicate for symmetric rook pivoting. -/
abbrev symmetricRookFirstPivotChoice
    (α a11 arr ω1 ωr : ℝ) (s : PivotSize) : Prop :=
  SymmetricRookFirstPivotChoice α a11 arr ω1 ωr s

/-- The deterministic row index `r` selected by one pass of the algorithm:
it maximizes the magnitude of the off-diagonal entries in column `i`.
The diagonal is replaced by zero, so the definition also covers a zero column. -/
noncomputable def rookColumnArgmax {n : ℕ}
    (A : Fin n → Fin n → ℝ) (i : Fin n) : Fin n :=
  (Finset.exists_max_image Finset.univ
    (fun j : Fin n => |if j = i then 0 else A j i|)
    ⟨i, Finset.mem_univ i⟩).choose

/-- `ωᵢ`, the largest off-diagonal magnitude in column `i`. -/
noncomputable def rookColumnMax {n : ℕ}
    (A : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  |if rookColumnArgmax A i = i then 0
    else A (rookColumnArgmax A i) i|

theorem rookColumnMax_spec {n : ℕ}
    (A : Fin n → Fin n → ℝ) (i j : Fin n) :
    |if j = i then 0 else A j i| ≤ rookColumnMax A i := by
  exact ((Finset.exists_max_image Finset.univ
    (fun j : Fin n => |if j = i then 0 else A j i|)
    ⟨i, Finset.mem_univ i⟩).choose_spec.2 j (Finset.mem_univ j))

/-- On a symmetric matrix, following the row/column argmax cannot decrease
`ω`: the selected entry in column `i` occurs, by symmetry, in the next column. -/
theorem rookColumnMax_le_next {n : ℕ}
    (A : Fin n → Fin n → ℝ) (hA : IsSymmetricFiniteMatrix A) (i : Fin n) :
    rookColumnMax A i ≤
      rookColumnMax A (rookColumnArgmax A i) := by
  by_cases hri : rookColumnArgmax A i = i
  · rw [hri]
  · have hspec := rookColumnMax_spec A
      (rookColumnArgmax A i) i
    rw [ite_eq_right (Ne.symm hri)] at hspec
    rw [hA i (rookColumnArgmax A i)] at hspec
    simpa [rookColumnMax, hri] using hspec

/-- The recursive index schedule traversed by 's repeat loop. -/
noncomputable def rookSearchPath {n : ℕ}
    (A : Fin n → Fin n → ℝ) (i₀ : Fin n) : ℕ → Fin n
  | 0 => i₀
  | k + 1 => rookColumnArgmax A
      (rookSearchPath A i₀ k)

/-- The three source stopping tests at a current rook-search index: accept the
current diagonal, accept the next diagonal, or accept their intersection as a
`2×2` rook pivot. -/
def rookSearchStops {n : ℕ} (α : ℝ)
    (A : Fin n → Fin n → ℝ) (i : Fin n) : Prop :=
  |A i i| ≥ α * rookColumnMax A i ∨
  |A (rookColumnArgmax A i) (rookColumnArgmax A i)| ≥
    α * rookColumnMax A (rookColumnArgmax A i) ∨
  rookColumnMax A i =
    rookColumnMax A (rookColumnArgmax A i)

/-- termination.** If no stopping test fires, symmetry and
the argmax property make the column maxima strictly increase.  More than `n`
such states would inject `Fin (n+1)` into `Fin n`, so the recursive rook search
must choose a pivot after at most `n` passes. -/
theorem rookSearchStops_exists {n : ℕ} (α : ℝ)
    (A : Fin n → Fin n → ℝ) (hA : IsSymmetricFiniteMatrix A) (i₀ : Fin n) :
    ∃ k, k ≤ n ∧
      rookSearchStops α A (rookSearchPath A i₀ k) := by
  by_contra hnone
  push_neg at hnone
  have hlt : ∀ k, k < n →
      rookColumnMax A (rookSearchPath A i₀ k) <
        rookColumnMax A (rookSearchPath A i₀ (k + 1)) := by
    intro k hk
    have hnostop := hnone k (Nat.le_of_lt hk)
    have hne :
        rookColumnMax A (rookSearchPath A i₀ k) ≠
          rookColumnMax A
            (rookColumnArgmax A (rookSearchPath A i₀ k)) := by
      intro heq
      exact hnostop (Or.inr (Or.inr heq))
    rw [rookSearchPath]
    exact lt_of_le_of_ne
      (rookColumnMax_le_next A hA
        (rookSearchPath A i₀ k)) hne
  let f : Fin (n + 1) → Fin n := fun k => rookSearchPath A i₀ k.val
  let g : Fin (n + 1) → ℝ := fun k => rookColumnMax A (f k)
  have hg : StrictMono g := by
    rw [Fin.strictMono_iff_lt_succ]
    intro k
    change rookColumnMax A (rookSearchPath A i₀ k.val) <
      rookColumnMax A (rookSearchPath A i₀ (k.val + 1))
    exact hlt k.val k.isLt
  have hf : Function.Injective f := by
    intro a b hab
    apply hg.injective
    simp only [g, hab]
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

/-- The first successful pass of the bounded search. -/
noncomputable def rookTerminalStep {n : ℕ} (α : ℝ)
    (A : Fin n → Fin n → ℝ) (hA : IsSymmetricFiniteMatrix A) (i₀ : Fin n) : ℕ := by
  classical
  exact Nat.find (rookSearchStops_exists α A hA i₀)

theorem rookTerminalStep_le {n : ℕ} (α : ℝ)
    (A : Fin n → Fin n → ℝ) (hA : IsSymmetricFiniteMatrix A) (i₀ : Fin n) :
    rookTerminalStep α A hA i₀ ≤ n := by
  classical
  exact (Nat.find_spec (rookSearchStops_exists α A hA i₀)).1

theorem rookTerminalStep_stops {n : ℕ} (α : ℝ)
    (A : Fin n → Fin n → ℝ) (hA : IsSymmetricFiniteMatrix A) (i₀ : Fin n) :
    rookSearchStops α A
      (rookSearchPath A i₀
        (rookTerminalStep α A hA i₀)) := by
  classical
  exact (Nat.find_spec (rookSearchStops_exists α A hA i₀)).2

/-- Pivot size selected at a successful rook-search state. -/
noncomputable def rookPivotSize {n : ℕ} (α : ℝ)
    (A : Fin n → Fin n → ℝ) (i : Fin n) : PivotSize :=
  if |A i i| ≥ α * rookColumnMax A i then PivotSize.one
  else if |A (rookColumnArgmax A i) (rookColumnArgmax A i)| ≥
      α * rookColumnMax A (rookColumnArgmax A i)
    then PivotSize.one
  else PivotSize.two

theorem rookSearchStops_choice {n : ℕ} (α : ℝ)
    (A : Fin n → Fin n → ℝ) (i : Fin n)
    (hstop : rookSearchStops α A i) :
    symmetricRookFirstPivotChoice α (A i i)
      (A (rookColumnArgmax A i) (rookColumnArgmax A i))
      (rookColumnMax A i)
      (rookColumnMax A (rookColumnArgmax A i))
      (rookPivotSize α A i) := by
  rcases hstop with hfirst | hsecond | hequal
  · exact Or.inl ⟨hfirst, by simp [rookPivotSize, hfirst]⟩
  · exact Or.inr (Or.inl ⟨hsecond, by
      simp [rookPivotSize, hsecond]⟩)
  · by_cases hfirst : |A i i| ≥ α * rookColumnMax A i
    · exact Or.inl ⟨hfirst, by simp [rookPivotSize, hfirst]⟩
    · by_cases hsecond :
        |A (rookColumnArgmax A i) (rookColumnArgmax A i)| ≥
          α * rookColumnMax A (rookColumnArgmax A i)
      · exact Or.inr (Or.inl ⟨hsecond, by
          simp [rookPivotSize, hfirst, hsecond]⟩)
      · exact Or.inr (Or.inr ⟨hequal, by
          simp [rookPivotSize, hfirst, hsecond]⟩)

/-- Executable conclusion: the bounded recursive search returns
a source-certified `1×1` or `2×2` rook pivot. -/
theorem rookTerminalChoice {n : ℕ} (α : ℝ)
    (A : Fin n → Fin n → ℝ) (hA : IsSymmetricFiniteMatrix A) (i₀ : Fin n) :
    let i := rookSearchPath A i₀
      (rookTerminalStep α A hA i₀)
    symmetricRookFirstPivotChoice α (A i i)
      (A (rookColumnArgmax A i) (rookColumnArgmax A i))
      (rookColumnMax A i)
      (rookColumnMax A (rookColumnArgmax A i))
      (rookPivotSize α A i) := by
  dsimp only
  exact rookSearchStops_choice α A _
    (rookTerminalStep_stops α A hA i₀)

/-- The printed rook-pivoting entry bound for the `L` factor. -/
def rookPivotLBound (n : ℕ) (α : ℝ)
    (L : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, |L i j| ≤ max (1 / (1 - α)) (1 / α)

/-- 's accepted `1×1` branch gives the scalar multiplier cap
`|c/a| ≤ 1/α`, hence the printed common rook bound.  The zero-column case is
handled explicitly, so no hidden nonzero-pivot assumption is required. -/
theorem rook_oneByOne_multiplier_bound (α a ω c : ℝ)
    (hα : 0 < α) (hω : 0 ≤ ω)
    (ha : α * ω ≤ |a|) (hc : |c| ≤ ω) :
    |c / a| ≤ max (1 / (1 - α)) (1 / α) := by
  by_cases hω0 : ω = 0
  · have hc0 : c = 0 := by
      apply abs_eq_zero.mp
      exact le_antisymm (hc.trans_eq hω0) (abs_nonneg c)
    rw [hc0, zero_div, abs_zero]
    exact (div_nonneg zero_le_one (le_of_lt hα)).trans (le_max_right _ _)
  · have hωpos : 0 < ω := lt_of_le_of_ne hω (Ne.symm hω0)
    exact
      (symmetricFactorOneByOne_multiplier_bound c a ω α hα hωpos hc ha).trans
        (le_max_right _ _)

/-- 's genuine `2×2` rook branch gives both entries of a
multiplier row the cap `1/(1-α)`.  This instantiates the already-derived exact
inverse-block bound with `μ₀=ω`, `μ₁=αω`, and
`K=((1-α²)ω)⁻¹`. -/
theorem rook_twoByTwo_multiplier_bound
    (c1 c2 e11 e22 e21 ω α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hω : 0 < ω)
    (he11 : |e11| ≤ α * ω) (he22 : |e22| ≤ α * ω)
    (he21 : e21 ^ 2 = ω ^ 2)
    (hc1 : |c1| ≤ ω) (hc2 : |c2| ≤ ω) :
    |c1 * (e22 / (e11 * e22 - e21 ^ 2)) +
        c2 * (-(e21 / (e11 * e22 - e21 ^ 2)))|
        ≤ max (1 / (1 - α)) (1 / α) ∧
      |c1 * (-(e21 / (e11 * e22 - e21 ^ 2))) +
        c2 * (e11 / (e11 * e22 - e21 ^ 2))|
        ≤ max (1 / (1 - α)) (1 / α) := by
  let K : ℝ := ((1 - α ^ 2) * ω)⁻¹
  have hαsq : α ^ 2 < 1 := by nlinarith
  have hden : 0 < (1 - α ^ 2) * ω := mul_pos (by linarith) hω
  have hK : (1 - α ^ 2) * ω * K = 1 := by
    exact mul_inv_cancel₀ (ne_of_gt hden)
  obtain ⟨hleft, hright⟩ :=
    twoByTwo_multiplier_row_bound_of_block
      c1 c2 e11 e22 e21 ω (α * ω) α K
      (mul_nonneg hα0 (le_of_lt hω)) hα0 hα1 hω
      he11 he22 he21 (le_refl _) hK hc1 hc2
  exact ⟨hleft.trans (le_max_left _ _), hright.trans (le_max_left _ _)⟩

/-- Origin certificate for entries of the global rook-pivoted `L` factor.
It records exactly the unit/zero structural entries and the two algebraic
multiplier forms emitted by accepted `1×1` and `2×2` pivots. -/
inductive RookMultiplierOrigin (α : ℝ) : ℝ → Prop
  | zero : RookMultiplierOrigin α 0
  | one : RookMultiplierOrigin α 1
  | scalar (a ω c : ℝ) (hω : 0 ≤ ω) (ha : α * ω ≤ |a|)
      (hc : |c| ≤ ω) : RookMultiplierOrigin α (c / a)
  | blockLeft (c1 c2 e11 e22 e21 ω : ℝ) (hω : 0 < ω)
      (he11 : |e11| ≤ α * ω) (he22 : |e22| ≤ α * ω)
      (he21 : e21 ^ 2 = ω ^ 2) (hc1 : |c1| ≤ ω) (hc2 : |c2| ≤ ω) :
      RookMultiplierOrigin α
        (c1 * (e22 / (e11 * e22 - e21 ^ 2)) +
          c2 * (-(e21 / (e11 * e22 - e21 ^ 2))))
  | blockRight (c1 c2 e11 e22 e21 ω : ℝ) (hω : 0 < ω)
      (he11 : |e11| ≤ α * ω) (he22 : |e22| ≤ α * ω)
      (he21 : e21 ^ 2 = ω ^ 2) (hc1 : |c1| ≤ ω) (hc2 : |c2| ≤ ω) :
      RookMultiplierOrigin α
        (c1 * (-(e21 / (e11 * e22 - e21 ^ 2))) +
          c2 * (e11 / (e11 * e22 - e21 ^ 2)))

theorem RookMultiplierOrigin.bound {α x : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (hx : RookMultiplierOrigin α x) :
    |x| ≤ max (1 / (1 - α)) (1 / α) := by
  cases hx with
  | zero =>
      simp only [abs_zero]
      exact (div_nonneg zero_le_one (le_of_lt hα)).trans (le_max_right _ _)
  | one =>
      have hright : 1 ≤ 1 / α := by
        rw [le_div_iff₀ hα]
        simpa using le_of_lt hα1
      simpa using hright.trans (le_max_right _ _)
  | scalar a ω c hω ha hc =>
      exact rook_oneByOne_multiplier_bound α a ω c hα hω ha hc
  | blockLeft c1 c2 e11 e22 e21 ω hω he11 he22 he21 hc1 hc2 =>
      exact (rook_twoByTwo_multiplier_bound c1 c2 e11 e22 e21 ω α
        (le_of_lt hα) hα1 hω he11 he22 he21 hc1 hc2).1
  | blockRight c1 c2 e11 e22 e21 ω hω he11 he22 he21 hc1 hc2 =>
      exact (rook_twoByTwo_multiplier_bound c1 c2 e11 e22 e21 ω α
        (le_of_lt hα) hα1 hω he11 he22 he21 hc1 hc2).2

/-- global `L` bound.** Once the recursive factorization
writes every entry of `L` as one of the certified outputs of its accepted rook
pivots, the printed uniform entry bound follows for the whole factor, with no
per-entry inequality assumed separately. -/
theorem rookPivotLBound_of_origins {n : ℕ} (α : ℝ)
    (L : Fin n → Fin n → ℝ) (hα : 0 < α) (hα1 : α < 1)
    (horigin : ∀ i j, RookMultiplierOrigin α (L i j)) :
    rookPivotLBound n α L := by
  intro i j
  exact (horigin i j).bound hα hα1

/-- The printed condition-number bound for accepted 2 by 2 rook pivots. -/
def rookPivotTwoByTwoCondBound (α κ : ℝ) : Prop :=
  κ ≤ (1 + α) / (1 - α)

/-- source-shaped forward-error bound. -/
def forwardErrorBound
    (relativeError p_n u condAx residualTerm : ℝ) : Prop :=
  relativeError ≤ p_n * u * condAx + residualTerm


end NumStability
