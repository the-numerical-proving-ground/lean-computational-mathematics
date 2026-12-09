# Library lookup

Use a subject import for developments in one area. Use `ComputationalMathematics`
for interactive exploration across the library. Declaration names generally
live in the `NumStability` namespace.

| Subject | Import | Contents |
| --- | --- | --- |
| Rounding | `ComputationalMathematics.FloatingPoint` | Floating-point formats, rounding and IEEE values |
| Error and stability | `ComputationalMathematics.Core` | Error measures, first-order bounds and stability definitions |
| Matrix norms and conditioning | `ComputationalMathematics.Analysis.MatrixNorms`, `ComputationalMathematics.Analysis.Conditioning` | Vector-induced norms, norm inequalities and sensitivity |
| Perturbation theory | `ComputationalMathematics.Analysis.Perturbation` | Perturbation bounds for linear systems and least squares |
| Summation | `ComputationalMathematics.Algorithms.Summation` | Recursive, pairwise and compensated summation |
| Linear systems | `ComputationalMathematics.Algorithms.LinearSystems` | Triangular solves, matrix factorizations, least squares and refinement |
| Polynomial evaluation | `ComputationalMathematics.Algorithms.PolynomialEvaluation` | Evaluation algorithms, including Horner's method |
| Randomized numerical linear algebra | `ComputationalMathematics.Algorithms.RandomizedLinearAlgebra` | Sampling, embeddings, least-squares sketching and low-rank approximation |
| Numerical analysis | `ComputationalMathematics.Source.NumericalAnalysis` | Specialized error and conditioning results, solvers, structured matrices and transforms |
| Probability and geometry | `ComputationalMathematics.HDP` | Scalar and vector concentration, random matrices, covering, packing and coding |
| Probability results | `ComputationalMathematics.Source.ProbabilityResults` | Concentration, random matrices, random vectors and geometric probability |
| Conservation laws | `ComputationalMathematics.Source.ConservationLaws` | Characteristics, Riemann problems, fluxes and wave propagation |
| Finite volume methods | `ComputationalMathematics.Source.FiniteVolume` | Mesh geometry and flux balances |
| Optimization | `ComputationalMathematics.Optimization.Convex.Euclidean`, `ComputationalMathematics.Source.Optimization` | Convexity and optimality, modeling and constrained problems |

The [architecture guide](../ARCHITECTURE.md) explains dependency direction and
module placement. See the [verification commands](../README.md#verification-and-contribution)
to check changes locally.
