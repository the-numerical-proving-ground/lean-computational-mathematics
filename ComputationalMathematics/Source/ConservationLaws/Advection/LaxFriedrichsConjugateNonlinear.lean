/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.LaxFriedrichsDiagonalSmoothGlobal

/-!
# Nonlinear fluxes coupled by a fixed eigenbasis

A diagonal nonlinear flux in characteristic variables becomes a
generally coupled physical flux after a fixed linear change of basis.
The periodic source equation update commutes with that change.
-/

namespace NumStability

/-- A componentwise nonlinear flux conjugated into physical state
coordinates by a fixed real basis. -/
noncomputable def conjugateNonlinearFlux
    {m : ℕ} (basis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (flux : Fin m → ℝ → ℝ) (state : Fin m → ℝ) : Fin m → ℝ :=
  basis.equivFun.symm (fun p => flux p (basis.equivFun state p))

/-- The periodic equation vector update for an arbitrary
physical flux. -/
noncomputable def periodicVectorLaxFriedrichsStep
    {m : ℕ} (n : ℕ) [NeZero n]
    (physicalFlux : (Fin m → ℝ) → (Fin m → ℝ))
    (ratio : ℝ) (u : ZMod n → Fin m → ℝ) :
    ZMod n → Fin m → ℝ :=
  fun i => (1 / 2 : ℝ) • (u (i - 1) + u (i + 1)) -
    (ratio / 2) • (physicalFlux (u (i + 1)) -
      physicalFlux (u (i - 1)))

/-- The vector periodic stencil is the conservative source
equation update on the three actual neighboring states. -/
theorem periodicVectorLaxFriedrichs_eq_three_point_stencil
    {m : ℕ} (n : ℕ) [NeZero n]
    (physicalFlux : (Fin m → ℝ) → (Fin m → ℝ))
    (ratio width : ℝ) (hratio : 0 < ratio) (hwidth : 0 < width)
    (u : ZMod n → Fin m → ℝ) (i : ZMod n) (p : Fin m) :
    let old : ℤ → Fin m → ℝ := fun j =>
      if j = -1 then u (i - 1) else if j = 0 then u i else u (i + 1)
    periodicVectorLaxFriedrichsStep
        n physicalFlux ratio u i p =
      finiteVolumeUpdate (ratio * width) width old
        (localInterfaceFlux
          (laxFriedrichsFlux
            (ratio * width) width physicalFlux) old) 0 p := by
  dsimp only
  rw [laxFriedrichsFlux_update_eq_average_sub_flux_difference (ratio * width) width physicalFlux
    (fun j => if j = -1 then u (i - 1) else if j = 0 then u i else u (i + 1))
    0 p (mul_pos hratio hwidth) hwidth]
  simp only [zero_sub, zero_add, ite_true]
  have hnot : (1 : ℤ) ≠ -1 := by norm_num
  have hnot0 : (1 : ℤ) ≠ 0 := by norm_num
  simp only [hnot, hnot0, ↓reduceIte]
  have hcoef : ratio * width / (2 * width) = ratio / 2 := by
    field_simp
  rw [hcoef]
  simp only [periodicVectorLaxFriedrichsStep,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The physical vector update for a conjugated nonlinear flux is
exactly the diagonal nonlinear update in basis coordinates. -/
theorem periodicConjugateNonlinearLaxFriedrichs_characteristicStep
    {m : ℕ} (n : ℕ) [NeZero n]
    (basis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (flux : Fin m → ℝ → ℝ) (ratio : ℝ)
    (u : ZMod n → Fin m → ℝ) (i : ZMod n) (p : Fin m) :
    basis.equivFun
        (periodicVectorLaxFriedrichsStep n
          (conjugateNonlinearFlux basis flux) ratio u i) p =
      periodicDiagonalNonlinearLaxFriedrichsStep n flux ratio
        (fun j => basis.equivFun (u j)) i p := by
  simp only [periodicVectorLaxFriedrichsStep,
    periodicDiagonalNonlinearLaxFriedrichsStep,
    conjugateNonlinearFlux, map_sub, map_add, map_smul,
    basis.equivFun.apply_symm_apply, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]

end NumStability
