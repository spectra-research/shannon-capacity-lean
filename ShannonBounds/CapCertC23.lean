/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
import ShannonBounds.CertC23
import ShannonBounds.CosetC23Port
import ShannonBounds.CapC23
import ShannonBounds.Decimal

/-!
# `Theta (C23) >= 11.334557922754518`

`CertC23.bound` is conditional on a port system whose seven families have the sizes in
`w0`.  The coset system `CosetC23Port.base` has exactly those sizes, all proved there.
Transporting along `strongPower Cyc23 3040 ≃g strongPower G4 760` gives the capacity bound.
-/

namespace ShannonBounds
namespace CapCertC23

open SimpleGraph

/-- The seven families of the coset port system have the sizes recorded in `w0`. -/
theorem base_fam_card : ∀ a, (CosetC23Port.base.fam a).card = CertC23.w0 a := by
  intro a
  cases a
  · rw [RichPortSystem.card_fam_B, CosetC23Port.base_N, CosetC23Port.base_d]; rfl
  · rw [RichPortSystem.card_fam_N, CosetC23Port.base_eta]; rfl
  · exact CosetC23Port.base_Xc_false
  · exact CosetC23Port.base_Xc_true
  · rw [RichPortSystem.card_fam_O, CosetC23Port.base_d]; rfl
  · rw [RichPortSystem.card_fam_H, CosetC23Port.base_d]; rfl
  · rw [RichPortSystem.card_fam_V, CosetC23Port.base_d]; rfl

/-- The independent set, in the `760`-th strong power of the base graph. -/
theorem alpha_G4_ge : CertC23.M ≤ (strongPower BaseC23.G4 760).indepNum :=
  CertC23.bound CosetC23Port.base base_fam_card

/-- `C23^(box 3040)` is the `760`-th strong power of `C23^(box 4)`. -/
def iso3040 : strongPower BaseC23.Cyc23 3040 ≃g strongPower BaseC23.G4 760 :=
  (strongPower_mul_iso BaseC23.Cyc23 4 760).trans
    (strongPower_congr CapC23.G4_iso 760).symm

/-- The independent set, in `C23^(box 3040)`. -/
theorem alpha_strongPower_ge :
    CertC23.M ≤ (strongPower BaseC23.Cyc23 3040).indepNum := by
  rw [independenceNumber_iso iso3040]
  exact alpha_G4_ge

/-- The capacity bound, in exact root form. -/
theorem shannonCapacity_Cyc_ge :
    ((CertC23.M : ℕ) : ℝ) ^ ((1 : ℝ) / (3040 : ℕ)) ≤ shannonCapacity BaseC23.Cyc23 := by
  calc ((CertC23.M : ℕ) : ℝ) ^ ((1 : ℝ) / (3040 : ℕ))
      ≤ (((strongPower BaseC23.Cyc23 3040).indepNum : ℕ) : ℝ) ^ ((1 : ℝ) / (3040 : ℕ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast alpha_strongPower_ge
    _ ≤ shannonCapacity BaseC23.Cyc23 :=
        shannonCapacity_ge_root BaseC23.Cyc23 3040 (by norm_num)

theorem shannonCapacity_cycleGraph_ge :
    ((CertC23.M : ℕ) : ℝ) ^ ((1 : ℝ) / (3040 : ℕ))
      ≤ shannonCapacity (SimpleGraph.cycleGraph 23) := by
  rw [← CapC23.Cyc_eq_cycleGraph]
  exact shannonCapacity_Cyc_ge

/-- **`Theta (cycleGraph 23) >= 11.334557922754518`**. -/
theorem shannonCapacity_cycleGraph_23_ge :
    (11.334557922754518 : ℝ) ≤ shannonCapacity (SimpleGraph.cycleGraph 23) := by
  have h := shannonCapacity_cycleGraph_ge
  refine le_trans ?_ h
  rw [show ((11.334557922754518 : ℝ))
      = ((11334557922754518 : ℕ) : ℝ) / ((1000000000000000 : ℕ) : ℝ) by norm_num]
  exact Decimal.decimal_le (by norm_num) (by norm_num) (by native_decide) le_rfl

/-- The truncation is tight: `...518` is right and `...519` is not. -/
theorem tight :
    11334557922754518 ^ 3040 ≤ CertC23.M * (10 ^ 15) ^ 3040 ∧
      CertC23.M * (10 ^ 15) ^ 3040 < 11334557922754519 ^ 3040 := by
  constructor <;> native_decide

end CapCertC23
end ShannonBounds
