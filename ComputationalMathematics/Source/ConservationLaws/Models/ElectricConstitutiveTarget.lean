/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.MaxwellScalarConstitutiveModel

/-!
# Electric Constitutive Target
-/

namespace NumStability.ConservationLaws

/-- The electric constitutive relation `D=εE` has both the homogeneous
isotropic fixed-scalar form and the spatially varying matrix form described
beside. Each vector-field identity is equivalent to its
three component equations. -/
def electricConstitutiveTarget : Prop :=
  (∀ (permittivity : ℝ)
      (electricDisplacement electricField : MaxwellField),
      IsMaxwellScalarConstitutive electricDisplacement electricField permittivity ↔
        ∀ (position : MaxwellVector) (time : ℝ) (component : Fin 3),
          electricDisplacement position time component =
            permittivity * electricField position time component) ∧
  (∀ (permittivity : MaxwellVector → Matrix (Fin 3) (Fin 3) ℝ)
      (electricDisplacement electricField : MaxwellField),
      IsMaxwellMatrixConstitutive electricDisplacement electricField permittivity ↔
        ∀ (position : MaxwellVector) (time : ℝ) (component : Fin 3),
          electricDisplacement position time component =
            ∑ j : Fin 3,
              permittivity position component j * electricField position time j)

end NumStability.ConservationLaws
