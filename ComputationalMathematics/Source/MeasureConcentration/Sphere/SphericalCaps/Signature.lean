import ComputationalMathematics.HDP.Metric.Sphere.Defs

/-!
# Spherical caps are linear sublevel sets

On the spheres of radius `1` and of radius `√n` in `ℝⁿ`, `n ≥ 1`, with the chord metric,
the closed caps `{x | ‖x - a‖ ≤ r}` (center `a` on the sphere, `r` any real number) are
exactly the sets `{x | ⟨θ, x⟩ ≤ s}` with `θ ∈ ℝⁿ` (including `θ = 0`) and `s ∈ ℝ`. Caps of
negative radius are empty, the cap of radius zero is the singleton of its center,
and caps of radius at least twice the sphere radius are the whole sphere.
-/

noncomputable section

namespace NumStability.HDP.Contract.SphericalCaps

/-- Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The sphere of radius `R` in `ℝⁿ`, with the chord metric induced by the norm. -/
abbrev Sphere (n : ℕ) (R : ℝ) :=
  NumStability.HDP.Metric.Sphere.RadiusSphere (Euclidean n) R

/-- The closed cap with center `a` and chord radius `r ∈ ℝ`. -/
def closedCap {n : ℕ} {R : ℝ} (a : Sphere n R) (r : ℝ) : Set (Sphere n R) :=
  Metric.closedBall a r

/-- The sublevel set `{x | ⟨θ, x⟩ ≤ s}` of a linear functional on the sphere. -/
def linearSublevel (n : ℕ) (R : ℝ) (theta : Euclidean n) (s : ℝ) :
    Set (Sphere n R) :=
  {x | inner ℝ theta x.val ≤ s}

/-- On the sphere of radius `R`: caps of negative radius are empty, the cap of radius
zero is a singleton, caps of radius at least `2R` are the whole sphere, and the caps
are exactly the linear sublevel sets. -/
def atRadius (n : ℕ) (R : ℝ) : Prop :=
  (∀ (a : Sphere n R) (r : ℝ), r < 0 → closedCap a r = ∅) ∧
  (∀ a : Sphere n R, closedCap a 0 = {a}) ∧
  (∀ (a : Sphere n R) (r : ℝ), 2 * R ≤ r → closedCap a r = Set.univ) ∧
  {A : Set (Sphere n R) | ∃ (a : Sphere n R) (r : ℝ), A = closedCap a r} =
    {A : Set (Sphere n R) |
      ∃ (theta : Euclidean n) (s : ℝ), A = linearSublevel n R theta s}

/-- The properties `atRadius` hold on the spheres of radius `1` and `√n`, in every
dimension `n ≥ 1`. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ R : ℝ, (R = 1 ∨ R = Real.sqrt (n : ℝ)) → atRadius n R

end NumStability.HDP.Contract.SphericalCaps
