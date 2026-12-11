import ComputationalMathematics.HDP.Matrix.RealSpectral.FunctionalCalculus

/-!
# Dimension and totality of PSD difference order

PSD difference defines a partial order in every finite dimension. On symmetric
real matrices it is total exactly in dimensions zero and one. A diagonal pair
with opposite signs in two coordinate directions witnesses non-totality in
every dimension at least two.
-/

noncomputable section
open scoped MatrixOrder
namespace NumStability.HDP.Matrix.RealSpectral

/-- In dimension one, PSD difference order is ordinary real scalar order. -/
lemma rawLE_fin_one_iff (X Y : RealMatrix 1) : RawLE X Y ↔ X 0 0 ≤ Y 0 0 := by
  constructor
  · intro h
    have q := ((rawPSD_iff_posSemidef (Y-X)).1 h).diag_nonneg (i := 0)
    simpa only [Matrix.sub_apply, sub_nonneg] using q
  · intro h
    apply (rawPSD_iff_posSemidef _).2
    have he : Y-X = Matrix.diagonal (fun _ : Fin 1 => Y 0 0-X 0 0) := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun _ => sub_nonneg.mpr h)

/-- Two available coordinates give an explicit incomparable symmetric pair. -/
lemma exists_incomparable_symmetric_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ X Y : RealMatrix n, RawSymmetric X ∧ RawSymmetric Y ∧ ¬RawLE X Y ∧ ¬RawLE Y X := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let D : RealMatrix n := Matrix.diagonal (fun k => if k=i then (1:ℝ) else if k=j then -1 else 0)
  have hji : j ≠ i := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have hD : RawSymmetric D := by
    intro r s
    simpa using (Matrix.isHermitian_diagonal (fun k : Fin n => if k=i then (1:ℝ) else if k=j then -1 else 0)).apply s r
  refine ⟨0, D, by intro r s; rfl, hD, ?_, ?_⟩
  · intro h
    have q := ((rawPSD_iff_posSemidef _).1 h).diag_nonneg (i := j)
    norm_num [D, hji] at q
  · intro h
    have q := ((rawPSD_iff_posSemidef _).1 h).diag_nonneg (i := i)
    norm_num [D] at q

/-- Symmetric PSD difference order is total precisely in dimensions at most one. -/
theorem total_on_symmetric_iff_dimension_le_one (n : ℕ) :
    (∀ X Y : RealMatrix n, RawSymmetric X → RawSymmetric Y → RawLE X Y ∨ RawLE Y X) ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    have hn' : 2 ≤ n := by omega
    obtain ⟨X,Y,hX,hY,hXY,hYX⟩ := exists_incomparable_symmetric_of_two_le hn'
    exact (h X Y hX hY).elim hXY hYX
  · intro hn X Y hX hY
    have hcases : n=0 ∨ n=1 := by omega
    rcases hcases with rfl | rfl
    · left
      exact (rawLE_iff_nativeLE X Y).2 (le_of_eq (Subsingleton.elim _ _))
    · simpa only [rawLE_fin_one_iff] using le_total (X 0 0) (Y 0 0)
/-- Coordinate PSD difference defines a partial order in every dimension. -/
theorem rawLE_partial_order_laws (n : ℕ) :
    (∀ X : RealMatrix n, RawLE X X) ∧
    (∀ X Y : RealMatrix n, RawLE X Y → RawLE Y X → X=Y) ∧
    (∀ X Y Z : RealMatrix n, RawLE X Y → RawLE Y Z → RawLE X Z) := by
  refine ⟨fun X => (rawLE_iff_nativeLE X X).2 le_rfl, ?_, ?_⟩
  · intro X Y hXY hYX
    exact le_antisymm ((rawLE_iff_nativeLE X Y).1 hXY) ((rawLE_iff_nativeLE Y X).1 hYX)
  · intro X Y Z hXY hYZ
    exact (rawLE_iff_nativeLE X Z).2
      (le_trans ((rawLE_iff_nativeLE X Y).1 hXY) ((rawLE_iff_nativeLE Y Z).1 hYZ))
end NumStability.HDP.Matrix.RealSpectral
