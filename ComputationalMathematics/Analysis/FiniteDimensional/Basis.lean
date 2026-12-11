import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite dimension and finite bases

This interface characterizes the natural-valued dimension of a finite vector
space by an ordinary finite basis, including dimension zero.
-/

noncomputable section
namespace NumStability

/-- A finite-dimensional vector space has dimension `m` exactly when it has
an `m`-element basis. -/
theorem finiteDimensional_finrank_eq_iff_nonempty_basis
    {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (m : ℕ) :
    Module.finrank K V = m ↔ Nonempty (Module.Basis (Fin m) K V) := by
  constructor
  · intro h
    exact ⟨Module.finBasisOfFinrankEq K V h⟩
  · rintro ⟨b⟩
    simpa using Module.finrank_eq_card_basis b

end NumStability
