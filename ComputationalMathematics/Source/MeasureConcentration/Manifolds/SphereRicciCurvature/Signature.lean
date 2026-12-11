import ComputationalMathematics.HDP.Geometry.RiemannianPlain
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Ricci curvature of the round sphere and concentration on the sphere

For the round unit sphere `S^d ⊂ ℝ^{d+1}` with `d ≥ 1` (ambient dimension `n = d + 1 ≥ 2`,
including the circle), with the metric induced by the inclusion: the round metric exists,
a Levi-Civita connection exists, and the Ricci curvature equals `n - 2` on every unit
tangent vector, that is `Ric = (n - 2) g`, so the curvature scalar is `n - 2`. One absolute
constant `C` gives `‖f(X) - E f(X)‖_{ψ₂} ≤ C ‖f‖_Lip / √n`, in square-exponential form
(`SquareBound`), for every random point `X` with the normalized surface-area law and every
function `f` that is Lipschitz for the great-circle (geodesic) distance, and likewise for the
chordal (ambient Euclidean) distance; `f(X)` is integrable.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u

open Set MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace NumStability.HDP.Contract.SphereRicciCurvature

open NumStability.HDP.Geometry.RiemannianPlain

/-- The chart model `ℝᵈ` of the sphere `S^d`. -/
def Model (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The Euclidean norm on the chart model. -/
instance modelNormedAddCommGroup (d : ℕ) : NormedAddCommGroup (Model d) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin d)))
/-- The Euclidean inner product on the chart model. -/
instance modelInnerProductSpace (d : ℕ) : InnerProductSpace ℝ (Model d) :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin d)))
/-- The chart model is finite-dimensional. -/
instance modelFiniteDimensional (d : ℕ) : FiniteDimensional ℝ (Model d) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)))
/-- The Borel σ-algebra on the chart model. -/
instance modelMeasurableSpace (d : ℕ) : MeasurableSpace (Model d) :=
  inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin d)))
/-- The σ-algebra of the chart model is the Borel σ-algebra. -/
instance modelBorelSpace (d : ℕ) : BorelSpace (Model d) :=
  inferInstanceAs (BorelSpace (EuclideanSpace ℝ (Fin d)))

/-- The ambient Euclidean space `ℝ^{d+1}`. -/
def Ambient (d : ℕ) : Type := EuclideanSpace ℝ (Fin (d + 1))

/-- The Euclidean norm on `ℝ^{d+1}`. -/
instance ambientNormedAddCommGroup (d : ℕ) : NormedAddCommGroup (Ambient d) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin (d + 1))))
/-- The Euclidean inner product on `ℝ^{d+1}`. -/
instance ambientInnerProductSpace (d : ℕ) : InnerProductSpace ℝ (Ambient d) :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin (d + 1))))
/-- `ℝ^{d+1}` is finite-dimensional. -/
instance ambientFiniteDimensional (d : ℕ) : FiniteDimensional ℝ (Ambient d) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (d + 1))))
/-- Lebesgue measure on `ℝ^{d+1}`. -/
instance ambientMeasureSpace (d : ℕ) : MeasureSpace (Ambient d) :=
  inferInstanceAs (MeasureSpace (EuclideanSpace ℝ (Fin (d + 1))))
/-- The σ-algebra of `ℝ^{d+1}` is the Borel σ-algebra. -/
instance ambientBorelSpace (d : ℕ) : BorelSpace (Ambient d) :=
  inferInstanceAs (BorelSpace (EuclideanSpace ℝ (Fin (d + 1))))
/-- `ℝ^{d+1}` has dimension `d + 1`. -/
instance ambientDimension (d : ℕ) : Fact (Module.finrank ℝ (Ambient d) = d + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The unit sphere `S^d` of `ℝ^{d+1}`. -/
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Ambient d) 1

/-- The sphere's charts, by stereographic projection. -/
instance sphereCharts (d : ℕ) : ChartedSpace (Model d) (Sphere d) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin d)) (Sphere d))

/-- The sphere's smooth structure. -/
instance sphereManifold (d : ℕ) : IsManifold 𝓘(ℝ, Model d) ∞ (Sphere d) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (Sphere d))

/-- The image in `ℝ^{d+1}` of the tangent vector `v` at `p`: the derivative of the
inclusion `S^d → ℝ^{d+1}` written in the chart at `p`, in which tangent vectors at `p`
have coordinates in `ℝᵈ`. -/
def ambientVector {d : ℕ} (p : Sphere d) (v : Model d) : Ambient d :=
  fderiv ℝ (fun y : Model d => (((chartAt (Model d) p).symm y : Sphere d) : Ambient d))
    (chartAt (Model d) p p) v

/-- `g` is the round metric: the metric induced by the inclusion `S^d → ℝ^{d+1}`. -/
def IsRoundMetric {d : ℕ} (g : Metric (Model d) (Sphere d)) : Prop :=
  ∀ (p : Sphere d) (v w : Model d),
    metricAt g p v w = inner ℝ (ambientVector p v) (ambientVector p w)

/-- Nonnegative Lipschitz constants of `f` for the great-circle distance. -/
def angleConstants {d : ℕ} (f : Sphere d → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ x y : Sphere d,
    |f x - f y| ≤ L * InnerProductGeometry.angle (x : Ambient d) (y : Ambient d)}

/-- Nonnegative Lipschitz constants of `f` for the chordal distance of `ℝ^{d+1}`. -/
def chordConstants {d : ℕ} (f : Sphere d → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ x y : Sphere d, |f x - f y| ≤ L * dist (x : Ambient d) (y : Ambient d)}

/-- The uniform law on `S^d`: normalized surface area. -/
def uniformLaw (d : ℕ) : Measure (Sphere d) :=
  ((volume : Measure (Ambient d)).toSphere univ)⁻¹ • (volume : Measure (Ambient d)).toSphere

/-- The Ricci curvature of the round sphere: `Ric_p(v, v) = d - 1 = n - 2` on every unit
tangent vector `v`, hence `c(S^d) = n - 2`. -/
def Geometry : Prop :=
  ∀ d : ℕ, 0 < d →
    (∃ g : Metric (Model d) (Sphere d), IsRoundMetric g) ∧
    ∀ g : Metric (Model d) (Sphere d), IsRoundMetric g →
      (∃ D, IsLeviCivita g D) ∧
      ∀ D, IsLeviCivita g D →
        unitRicciValues g D = {(d : ℝ) - 1} ∧ ricciConstant g D = (d : ℝ) - 1

/-- Concentration on the round sphere with one absolute constant. -/
def Concentration : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ d : ℕ, 0 < d →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Sphere d), Measurable X → Measure.map X P = uniformLaw d →
        (∀ f : Sphere d → ℝ, (angleConstants f).Nonempty →
          Integrable (fun s => f (X s)) P ∧
            SquareBound P (fun s => f (X s) - ∫ z, f (X z) ∂P)
              (C * sInf (angleConstants f) / Real.sqrt ((d + 1 : ℕ) : ℝ))) ∧
        (∀ f : Sphere d → ℝ, (chordConstants f).Nonempty →
          Integrable (fun s => f (X s)) P ∧
            SquareBound P (fun s => f (X s) - ∫ z, f (X z) ∂P)
              (C * sInf (chordConstants f) / Real.sqrt ((d + 1 : ℕ) : ℝ)))

/-- The Ricci curvature of the round sphere and concentration on the sphere for both the
great-circle and the chordal distance. -/
def Statement : Prop := Geometry ∧ Concentration.{u}

end NumStability.HDP.Contract.SphereRicciCurvature
