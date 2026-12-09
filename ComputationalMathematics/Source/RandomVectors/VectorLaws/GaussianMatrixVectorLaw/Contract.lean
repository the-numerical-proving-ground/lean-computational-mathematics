import ComputationalMathematics.Source.RandomVectors.VectorLaws.GaussianMatrixVectorLaw.Signature
import ComputationalMathematics.Source.RandomVectors.VectorLaws.StandardGaussianLinearMarginal.Contract

/-! a Gaussian matrix acting on a fixed unit vector. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NumStability.HDP.Contract

/-- Independent standard-Gaussian rows, applied to a fixed unit vector, form
a standard-Gaussian output vector.  The row packaging is equivalent to the
source's i.i.d. standard-Gaussian entry description. -/
theorem gaussian_matrix_vector_law : gaussian_matrix_vector_law_contract_type := by
  intro m n Omega _ mu _ G u hRows hRowLaw hu
  apply NumStability.HDP.Vector.Gaussian.isStandardNormal_iff_iIndepFun_hasLaw.mpr
  constructor
  · have hIndep := hRows.comp
      (fun _ row => ∑ j, row j * u j) (fun _ => by fun_prop)
    simpa [Function.comp_def] using hIndep
  · intro i
    have hLaw := standard_gaussian_linear_marginal mu (G i) u (hRowLaw i)
    convert hLaw using 1
    congr 2
    apply NNReal.eq
    change (1 : ℝ) = ‖u‖ ^ 2
    rw [hu]
    norm_num

set_option linter.style.nameCheck false in
theorem gaussian_matrix_vector_law_contract : gaussian_matrix_vector_law_contract_type :=
  gaussian_matrix_vector_law


end NumStability.HDP.Contract
