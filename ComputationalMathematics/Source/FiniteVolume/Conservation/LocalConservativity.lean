import ComputationalMathematics.Source.FiniteVolume.Conservation.LocalConservativityTarget

/-!
# Local Conservativity

The introductory local-conservativity terminology is precisely the
opposite-sign identity for the outward numerical fluxes at each interface.

This module contains an accepted proof wrapper.
-/

set_option autoImplicit false

namespace NumStability.FiniteVolume.DiscreteModels

/-- The introductory local-conservativity terminology is precisely the
opposite-sign identity for the outward numerical fluxes at each interface. -/
theorem localConservativity : localConservativityTarget := by
  intro Cell Face Time Value inst left right _distinct flux
  rfl

end NumStability.FiniteVolume.DiscreteModels
