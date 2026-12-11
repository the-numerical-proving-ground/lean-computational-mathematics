import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import ComputationalMathematics.Analysis.Geometry.SmoothConnection

/-! # Riemannian geometry on a smooth manifold modelled on a finite-dimensional real normed space `E`, in plain terms

A smooth Riemannian metric `g`, its intrinsic distance and arclength (Mathlib's
infimum of lengths of `C¹` paths), its Levi-Civita connection characterized by
its defining laws on smooth vector fields, the Ricci curvature on unit tangent
vectors as the trace of the Riemann curvature in a `g`-orthonormal frame, and the
Riemannian volume measure characterized by its density `√det(gᵢⱼ)` in every chart.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Set MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace NumStability.HDP.Geometry.RiemannianPlain

/-- A smooth Riemannian metric on `M`. -/
abbrev Metric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M => TangentSpace 𝓘(ℝ, E) p)

/-- Smooth tangent vector fields on `M`. -/
abbrev Field (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :=
  NumStability.Analysis.Geometry.SmoothTangentField 𝓘(ℝ, E) M

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The inner product `g_p(v, w)` of two tangent vectors at `p`. -/
def metricAt (g : Metric E M) (p : M) (v w : E) : ℝ := g.inner p v w

/-- The value `U(p)` of a smooth vector field. -/
def fieldAt (U : Field E M) (p : M) : E := U p

/-- The sum `U + V` of two smooth vector fields. -/
def fieldAdd (U V : Field E M) : Field E M := U + V

/-- The Lie bracket `[U, V](p)` of two smooth vector fields. -/
def bracketAt (U V : Field E M) (p : M) : E := VectorField.mlieBracket 𝓘(ℝ, E) U V p

/-- `f` is a smooth real function on `M`. -/
def IsSmoothFunction (f : M → ℝ) : Prop := ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f

/-- The derivative `df_p(v)` of a real function on `M`. -/
def derivAt (f : M → ℝ) (p : M) (v : E) : ℝ := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p : E →L[ℝ] ℝ) v

/-- `D` is the Levi-Civita connection of `g`: an affine connection on smooth vector
fields (additive in both slots, `C^∞`-linear in the direction, Leibniz in the
differentiated field) that is compatible with `g` and torsion free. -/
def IsLeviCivita (g : Metric E M) (D : Field E M → Field E M → Field E M) : Prop :=
  (∀ (U U' W : Field E M) (p : M),
    fieldAt (D (fieldAdd U U') W) p = fieldAt (D U W) p + fieldAt (D U' W) p) ∧
  (∀ (U W W' : Field E M) (p : M),
    fieldAt (D U (fieldAdd W W')) p = fieldAt (D U W) p + fieldAt (D U W') p) ∧
  (∀ (f : M → ℝ), IsSmoothFunction (E := E) f →
    ∀ (U U' W : Field E M), (∀ q, fieldAt U' q = f q • fieldAt U q) →
      ∀ p, fieldAt (D U' W) p = f p • fieldAt (D U W) p) ∧
  (∀ (f : M → ℝ), IsSmoothFunction (E := E) f →
    ∀ (U W W' : Field E M), (∀ q, fieldAt W' q = f q • fieldAt W q) →
      ∀ p, fieldAt (D U W') p =
        derivAt f p (fieldAt U p) • fieldAt W p + f p • fieldAt (D U W) p) ∧
  (∀ (U W Z : Field E M) (p : M),
    derivAt (fun q => metricAt g q (fieldAt W q) (fieldAt Z q)) p (fieldAt U p) =
      metricAt g p (fieldAt (D U W) p) (fieldAt Z p) +
        metricAt g p (fieldAt W p) (fieldAt (D U Z) p)) ∧
  (∀ (U W : Field E M) (p : M),
    fieldAt (D U W) p - fieldAt (D W U) p = bracketAt U W p)

/-- The values `Ric_p(v, v)` on `g`-unit tangent vectors `v`. Each value is
`Σᵢ g(R(Fᵢ, V)V, Fᵢ)(p)` for a smooth field `V` with `V(p) = v` and smooth fields
`F₁, …, F_d` (`d = dim E`) that are `g`-orthonormal at `p`, where
`R(U, V)W = D_U D_V W - D_V D_U W - D_{[U,V]} W` and `Bᵢ = [Fᵢ, V]`. -/
def unitRicciValues (g : Metric E M) (D : Field E M → Field E M → Field E M) : Set ℝ :=
  {r | ∃ (p : M) (V : Field E M) (F B : Fin (Module.finrank ℝ E) → Field E M),
    metricAt g p (fieldAt V p) (fieldAt V p) = 1 ∧
    (∀ i j, metricAt g p (fieldAt (F i) p) (fieldAt (F j) p) = if i = j then 1 else 0) ∧
    (∀ i q, fieldAt (B i) q = bracketAt (F i) V q) ∧
    r = ∑ i : Fin (Module.finrank ℝ E), metricAt g p
      (fieldAt (D (F i) (D V V)) p - fieldAt (D V (D (F i) V)) p - fieldAt (D (B i) V) p)
      (fieldAt (F i) p)}

/-- The curvature scalar `c(M)`: the infimum of the Ricci curvature over unit tangent
vectors in positive dimension, completed by `0` in dimension zero. -/
def ricciConstant (g : Metric E M) (D : Field E M → Field E M → Field E M) : ℝ :=
  if Module.finrank ℝ E = 0 then 0 else sInf (unitRicciValues g D)

/-- The point with coordinates `y` in the chart at `a`. -/
def chartPoint (a : M) (y : E) : M := (chartAt E a).symm y

/-- The coordinate vector `v` at `y` in the chart at `a`, as a tangent vector of `M`. -/
def chartVector (a : M) (y v : E) : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a).symm y v

/-- The metric coefficients `gᵢⱼ(y)` in the chart at `a`, for a basis `b` of `E`. -/
def chartGram (g : Metric E M) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (a : M) (y : E) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  fun i j => metricAt g (chartPoint a y) (chartVector a y (b i)) (chartVector a y (b j))

/-- `μ` is the Riemannian volume measure of `g`: in every chart, and for every basis
`b` of `E`, its density with respect to the Lebesgue measure of `b` is `√det(gᵢⱼ)`. -/
def IsRiemannianVolume [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    (g : Metric E M) (μ : Measure M) : Prop :=
  ∀ (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (a : M) (S : Set M), MeasurableSet S →
    S ⊆ (chartAt E a).source →
    μ S = ∫⁻ y in (chartAt E a).target ∩ chartPoint a ⁻¹' S,
      ENNReal.ofReal (Real.sqrt (chartGram g b a y).det) ∂b.addHaar

/-- The velocity `γ'(t)` of a curve. -/
def velocity (γ : ℝ → M) (t : ℝ) : E := mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t 1

/-- The `g`-length `∫ₐᵇ √g(γ', γ')` of a curve on `[a, b]`. -/
def length (g : Metric E M) (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, ENNReal.ofReal (Real.sqrt (metricAt g (γ t) (velocity γ t) (velocity γ t)))

/-- The intrinsic distance: the infimum of the `g`-lengths of the curves from `x` to `y`
that are `C¹` on `[0, 1]`. -/
def distance (g : Metric E M) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) (_ : γ 0 = x) (_ : γ 1 = y),
    length g γ 0 1

/-- The infimum of the `g`-lengths of the piecewise `C¹` curves from `x` to `y`: curves
that are `C¹` on each interval `[τ i, τ (i + 1)]` of a partition `τ 0 ≤ … ≤ τ n`. -/
def piecewiseDistance (g : Metric E M) (x y : M) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (τ : ℕ → ℝ) (γ : ℝ → M) (_ : ∀ i < n, τ i ≤ τ (i + 1))
    (_ : ∀ i < n, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc (τ i) (τ (i + 1))))
    (_ : γ (τ 0) = x) (_ : γ (τ n) = y),
    ∑ i ∈ Finset.range n, length g γ (τ i) (τ (i + 1))

/-- `γ` is a minimizing geodesic from `x` to `y`: a smooth curve on `[0, 1]` that
travels at constant speed along a shortest path, so that
`d(γ s, γ t) = |t - s| d(x, y)` on `[0, 1]`, and whose length is `d(x, y)`. -/
def IsMinimizingGeodesic (g : Metric E M) (γ : ℝ → M) (x y : M) : Prop :=
  ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ (Icc 0 1) ∧
    γ 0 = x ∧ γ 1 = y ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      distance g (γ s) (γ t) = ENNReal.ofReal |t - s| * distance g x y) ∧
    length g γ 0 1 = distance g x y

/-- Nonnegative Lipschitz constants of `f` for the intrinsic distance. -/
def lipschitzConstants (g : Metric E M) (f : M → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * (distance g x y).toReal}

/-- `Z` has a finite square-exponential moment at scale `b`, that is `‖Z‖_{ψ₂} ≤ b`.
At scale zero this means `Z = 0` almost surely. -/
def SquareBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) (b : ℝ) : Prop :=
  (b = 0 → Z =ᵐ[P] fun _ => 0) ∧
  (0 < b →
    Integrable (fun s => Real.exp (Z s ^ 2 / b ^ 2)) P ∧
    ∫ s, Real.exp (Z s ^ 2 / b ^ 2) ∂P ≤ 2)

end NumStability.HDP.Geometry.RiemannianPlain
