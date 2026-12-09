import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Factorization.Spec
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Solve.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.RankGeometry
import ComputationalMathematics.Algorithms.LinearSystems.QR.GramSchmidt
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.Conditioning.Componentwise.UnderdeterminedSolve
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Pseudoinverse.UnderdeterminedSpec
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.Perturbation.Componentwise.UnderdeterminedSolve
import ComputationalMathematics.Analysis.Conditioning.LinearSystems.InversePerturbation
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Normwise
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.PerturbationTheory
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.OrthogonalFactorizations.ElementaryTransformations
import ComputationalMathematics.Source.LeastSquares.BackwardError.QR.QRSolve

/-!
# Uniform Closure

W04 semantic leaf; declaration commands are preserved byte-for-byte from C0006.
-/

--
-- A uniform fixed-radius form of the Q-method bound in.



namespace NumStability

set_option maxHeartbeats 1200000

/-- A direction-independent entrywise envelope for every normalized rowwise
    perturbation direction used in. -/
noncomputable def uniformDirectionEnvelope {m n : Nat}
    (A : Fin m -> Fin n -> Real) : Fin m -> Fin n -> Real :=
  fun _ _ => frobNormRect A

/-- The induced Gram-perturbation envelope at the fixed radius `rho`. -/
noncomputable def uniformGramEnvelope {m n : Nat}
    (A : Fin m -> Fin n -> Real) (rho : Real) : Fin m -> Fin m -> Real :=
  undetGramPerturbationComponentBudget A
    (uniformDirectionEnvelope A) rho

/-- The fixed-radius contraction controlling all perturbed Gram
    inverses arising from normalized rowwise directions. -/
noncomputable def uniformGramContraction {m n : Nat}
    (A : Fin m -> Fin n -> Real) (rho : Real) : Real :=
  rho * infNorm
    (InverseFirstProductSensitivity m (undetGramNonsingInv A)
      (uniformGramEnvelope A rho))

/-- One contraction condition at `rho` packages both the Q-method smallness
    condition and the uniform perturbed-Gram inverse condition. -/
noncomputable def uniformContraction {m n : Nat}
    (A : Fin m -> Fin n -> Real) (rho : Real) : Real :=
  max
    (rho * underdeterminedCond2With A (undetAplusOfGramNonsingInv A))
    (uniformGramContraction A rho)

/-- A direction- and parameter-independent Frobenius bound for every
    perturbed Gram inverse in the fixed `rho` neighborhood. -/
noncomputable def uniformGramInverseBound {m n : Nat}
    (A : Fin m -> Fin n -> Real) (rho : Real) : Real :=
  let c := uniformGramContraction A rho
  Real.sqrt ((m : Real) * (m : Real)) *
    (((m : Real) * (1 / (1 - c))) * infNorm (undetGramNonsingInv A))

/-- A direction-independent Frobenius bound obtained from the uniform entry
    envelope. -/
noncomputable def uniformDirectionFrobBound {m n : Nat}
    (A : Fin m -> Fin n -> Real) : Real :=
  Real.sqrt ((m : Real) * (n : Real)) * frobNormRect A

noncomputable def uniformGramLinearFrobBound {m n : Nat}
    (A : Fin m -> Fin n -> Real) : Real :=
  2 * frobNormRect A * uniformDirectionFrobBound A

noncomputable def uniformGramQuadraticFrobBound {m n : Nat}
    (A : Fin m -> Fin n -> Real) : Real :=
  uniformDirectionFrobBound A ^ 2

noncomputable def uniformGramAbsFrobBound {m n : Nat}
    (A : Fin m -> Fin n -> Real) (rho : Real) : Real :=
  uniformGramLinearFrobBound A +
    rho * uniformGramQuadraticFrobBound A

noncomputable def uniformFirstProductFrobBound {m n : Nat}
    (A : Fin m -> Fin n -> Real) (rho : Real) : Real :=
  frobNorm (undetGramNonsingInv A) *
    uniformGramAbsFrobBound A rho

noncomputable def uniformInverseQuadraticBound {m n : Nat}
    (A : Fin m -> Fin n -> Real) (rho : Real) : Real :=
  uniformFirstProductFrobBound A rho ^ 2 *
    uniformGramInverseBound A rho

noncomputable def uniformLinearizedLinearBound {m n : Nat}
    (A : Fin m -> Fin n -> Real) : Real :=
  frobNorm (undetGramNonsingInv A) ^ 2 *
    uniformGramLinearFrobBound A

noncomputable def uniformLinearizedQuadraticBound {m n : Nat}
    (A : Fin m -> Fin n -> Real) : Real :=
  frobNorm (undetGramNonsingInv A) ^ 2 *
    uniformGramQuadraticFrobBound A

noncomputable def uniformInverseDifferenceBound {m n : Nat}
    (A : Fin m -> Fin n -> Real) (rho : Real) : Real :=
  uniformLinearizedLinearBound A +
    rho * uniformLinearizedQuadraticBound A +
    rho * uniformInverseQuadraticBound A rho

noncomputable def uniformCancellationBound {m n : Nat}
    (A : Fin m -> Fin n -> Real) (rho : Real) : Real :=
  uniformLinearizedQuadraticBound A +
    uniformInverseQuadraticBound A rho

/-- The absolute quadratic remainder coefficient.  It contains no normalized
    direction and no actual perturbation parameter. -/
noncomputable def uniformAbsoluteCoefficient {m n : Nat}
    (A : Fin m -> Fin n -> Real) (b : Fin m -> Real) (rho : Real) : Real :=
  frobNormRect A * uniformCancellationBound A rho * vecNorm2 b +
    uniformDirectionFrobBound A *
      uniformInverseDifferenceBound A rho * vecNorm2 b

/-- The relative fixed-radius coefficient in the uniform form of the relation.
    It depends only on `A`, `b`, `rho`, and the matrix dimensions. -/
noncomputable def uniformRelativeCoefficient {m n : Nat}
    (A : Fin m -> Fin n -> Real) (b : Fin m -> Real) (rho : Real) : Real :=
  uniformAbsoluteCoefficient A b rho /
    vecNorm2 (rectMatMulVec (undetAplusOfGramNonsingInv A) b)
































































































































































































































































































































































































































































































































































































































































































































end NumStability
