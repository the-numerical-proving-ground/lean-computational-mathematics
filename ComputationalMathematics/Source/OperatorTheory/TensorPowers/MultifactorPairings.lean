/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorQuotientCoherence
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorNamedOperands
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.MultifactorTensorConstruction
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.SharedEvaluationMultifactorTensorSpec

/-! # Multifactor Pairings -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory
open Specifications.SharedMultifactor
open Specifications.NamedMultifactor

section ProductBasis

variable {k : ℕ} (H : Fin k → Type u) [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)]

theorem basisCoefficient_eq_coordinate (core : PairingCore H)
    (b : ProductBasis H core) (q : Tensor H) (p : ProductIndex H) :
    letI : Fintype (ProductIndex H) := productIndexFintype H
    letI : NormedAddCommGroup (Tensor H) := coreNormedGroup H core
    letI : InnerProductSpace ℂ (Tensor H) := coreInnerProduct H core
    basisCoefficient H core b q p = orthonormalBasisCoordinate b q p := by
  let : Fintype (ProductIndex H) := productIndexFintype H
  let : NormedAddCommGroup (Tensor H) := coreNormedGroup H core
  let : InnerProductSpace ℂ (Tensor H) := coreInnerProduct H core
  exact (OrthonormalBasis.repr_apply_apply b q p).symm

theorem namedMultifactorProductBasis_iff (Φ : ConjugateRealization H)
    (core : PairingCore H) :
    hasProductBasis H Φ core ↔ multifactorProductBasisPointwise Φ core := by
  let : Fintype (ProductIndex H) := productIndexFintype H
  let : NormedAddCommGroup (Tensor H) := coreNormedGroup H core
  let : InnerProductSpace ℂ (Tensor H) := coreInnerProduct H core
  change (∀ e : FactorBases H, ∃ b : ProductBasis H core,
    (∀ p, basisValue H core b p = elementaryClass H (factorTuple H e p)) ∧
    (∀ q p, basisCoefficient H core b q p = conjugateEvaluation H Φ q (factorTuple H e p)) ∧
    (∀ F : ConjugateFunctional H, ∃! c : ProductIndex H → ℂ,
      ∀ x : Tuple H, F x = productBasisExpansion H e c x)) ↔ _
  simp only [basisCoefficient_eq_coordinate]
  rfl

end ProductBasis

theorem namedMultifactorProductPairing_iff {k : ℕ} (H : Fin k → Type u)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (core : PairingCore H) :
    hasProductPairing H core ↔ multifactorProductPairingPointwise core := by
  unfold hasProductPairing multifactorProductPairingPointwise
  simp only [namedSameRepresentedTensor_iff_difference_mem]
  rfl

theorem multifactorNamedOperands_iff :
    Specifications.NamedMultifactor.multifactorTensorConstruction.{u} ↔
      Specifications.SharedMultifactor.multifactorTensorConstructionPointwise.{u} := by
  change (_ ∧ Specifications.NamedMultifactor.tensorPowerDimension.{u}) ↔ (_ ∧ tensorPowerDimensionPointwise.{u})
  have hPower : Specifications.NamedMultifactor.tensorPowerDimension.{u} ↔
      tensorPowerDimensionPointwise.{u} := Iff.rfl
  apply and_congr _ hPower
  unfold Specifications.NamedMultifactor.severalFactorTensorConstruction severalFactorTensorConstructionPointwise
  constructor <;> intro h k hk H norm inner finite
  · obtain ⟨Φ, Ψ, hf, c, hp, hb⟩ := h k hk H
    exact ⟨Φ, Ψ, hf, c, (namedMultifactorProductPairing_iff H c).mp hp,
      (namedMultifactorProductBasis_iff H Φ c).mp hb⟩
  · obtain ⟨Φ, Ψ, hf, c, hp, hb⟩ := h k hk H
    exact ⟨Φ, Ψ, hf, c, (namedMultifactorProductPairing_iff H c).mpr hp,
      (namedMultifactorProductBasis_iff H Φ c).mpr hb⟩

theorem multifactorPairing_iff_construction :
    Specifications.NamedMultifactor.multifactorTensorConstruction.{u} ↔
      Specifications.multifactorTensorConstruction.{u} :=
  multifactorNamedOperands_iff.trans Iff.rfl

theorem multifactorNamedOperands :
    Specifications.NamedMultifactor.multifactorTensorConstruction.{u} :=
  multifactorPairing_iff_construction.mpr multifactorTensorConstruction.{u}


end NumStability.OperatorTheory
