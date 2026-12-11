import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.HaarProbability

/-!
# Concentration on `SO(n)`

There is one absolute constant `C > 0` such that for every `n ≥ 1`, every random matrix `X`
whose law is the Haar probability of `SO(n)` and every function `f` that is Lipschitz for the
Frobenius distance `(∑ᵢⱼ (Aᵢⱼ - Bᵢⱼ)²)^{1/2}`, `f(X)` is integrable and, with
`Z = f(X) - E f(X)` and `b = C ‖f‖_Lip / √n`, `Z` is measurable, `Z = 0` almost surely if
`b = 0`, and `E exp(Z²/b²) ≤ 2` if `b > 0`. Here `‖f‖_Lip` is the optimal nonnegative
Lipschitz constant, and the law of `X` is given as a pushforward measure.
-/

noncomputable section
universe u
open MeasureTheory

namespace NumStability.HDP.Contract.SpecialOrthogonalConcentration

open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius

/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n

/-- All nonnegative Lipschitz constants for the unnormalized Frobenius distance. -/
def admissible (n : ℕ) (f : SpecialOrthogonal n → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ A B : SpecialOrthogonal n,
    |f A - f B| ≤ L * Real.sqrt (∑ ij : Fin n × Fin n, (A.val ij.1 ij.2 - B.val ij.1 ij.2) ^ 2)}

/-- Square-exponential concentration on `SO(n)` with one absolute constant, for every random
matrix with the Haar law; at scale zero the function equals its mean almost surely. -/
def Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → SpecialOrthogonal n), Measurable X →
      Measure.map X P = probabilityHaar n →
      ∀ f : SpecialOrthogonal n → ℝ, (admissible n f).Nonempty →
        let Y : Ω → ℝ := fun ω => f (X ω)
        let Z : Ω → ℝ := fun ω => Y ω - ∫ z, Y z ∂P
        let b : ℝ := C * sInf (admissible n f) / Real.sqrt n
        Integrable Y P ∧ Measurable Z ∧
          (b = 0 → Z =ᵐ[P] (fun _ => 0)) ∧
          (0 < b →
            Integrable (fun ω => Real.exp (Z ω ^ 2 / b ^ 2)) P ∧
            (∫ ω, Real.exp (Z ω ^ 2 / b ^ 2) ∂P) ≤ 2)

end NumStability.HDP.Contract.SpecialOrthogonalConcentration
