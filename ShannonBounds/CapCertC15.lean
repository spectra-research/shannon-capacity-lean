/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
import ShannonBounds.CertC15
import ShannonBounds.CapC15
import ShannonBounds.Decimal

/-!
# `Theta (C15) >= 7.301628695930103`

`CertC15.bound` is conditional on a port system whose seven families have the sizes in
`w0`.  The base system of `BaseC15` has exactly those sizes, all proved there.  Transporting
along `strongPower Cyc15 3664 ≃g strongPower G4 916` gives the capacity bound.
-/

namespace ShannonBounds
namespace CapCertC15

open SimpleGraph

/-- The seven families of the `C15` base system have the sizes recorded in `w0`. -/
theorem base_fam_card : ∀ a, (BaseC15.base.fam a).card = CertC15.w0 a := by
  intro a
  cases a
  · rw [RichPortSystem.card_fam_B, BaseC15.base_N, BaseC15.base_d]; rfl
  · rw [RichPortSystem.card_fam_N, BaseC15.base_eta]; rfl
  · exact BaseC15.base_Xc_false
  · exact BaseC15.base_Xc_true
  · rw [RichPortSystem.card_fam_O, BaseC15.base_d]; rfl
  · rw [RichPortSystem.card_fam_H, BaseC15.base_d]; rfl
  · rw [RichPortSystem.card_fam_V, BaseC15.base_d]; rfl

/-- The independent set, in the `916`-th strong power of the base graph. -/
theorem alpha_G4_ge : CertC15.M ≤ (strongPower BaseC15.G4 916).indepNum :=
  CertC15.bound BaseC15.base base_fam_card

/-- `C15^(box 3664)` is the `916`-th strong power of `C15^(box 4)`. -/
def iso3664 : strongPower BaseC15.Cyc15 3664 ≃g strongPower BaseC15.G4 916 :=
  (strongPower_mul_iso BaseC15.Cyc15 4 916).trans
    (strongPower_congr CapC15.G4_iso 916).symm

/-- The independent set, in `C15^(box 3664)`. -/
theorem alpha_strongPower_ge :
    CertC15.M ≤ (strongPower BaseC15.Cyc15 3664).indepNum := by
  rw [independenceNumber_iso iso3664]
  exact alpha_G4_ge

/-- The capacity bound, in exact root form. -/
theorem shannonCapacity_Cyc_ge :
    ((CertC15.M : ℕ) : ℝ) ^ ((1 : ℝ) / (3664 : ℕ)) ≤ shannonCapacity BaseC15.Cyc15 := by
  calc ((CertC15.M : ℕ) : ℝ) ^ ((1 : ℝ) / (3664 : ℕ))
      ≤ (((strongPower BaseC15.Cyc15 3664).indepNum : ℕ) : ℝ) ^ ((1 : ℝ) / (3664 : ℕ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast alpha_strongPower_ge
    _ ≤ shannonCapacity BaseC15.Cyc15 :=
        shannonCapacity_ge_root BaseC15.Cyc15 3664 (by norm_num)

theorem shannonCapacity_cycleGraph_ge :
    ((CertC15.M : ℕ) : ℝ) ^ ((1 : ℝ) / (3664 : ℕ))
      ≤ shannonCapacity (SimpleGraph.cycleGraph 15) := by
  rw [← CapC15.Cyc_eq_cycleGraph]
  exact shannonCapacity_Cyc_ge

/-- **`Theta (cycleGraph 15) >= 7.301628695930103`**. -/
theorem shannonCapacity_cycleGraph_15_ge :
    (7.301628695930103 : ℝ) ≤ shannonCapacity (SimpleGraph.cycleGraph 15) := by
  have h := shannonCapacity_cycleGraph_ge
  refine le_trans ?_ h
  rw [show ((7.301628695930103 : ℝ))
      = ((7301628695930103 : ℕ) : ℝ) / ((1000000000000000 : ℕ) : ℝ) by norm_num]
  exact Decimal.decimal_le (by norm_num) (by norm_num) (by native_decide) le_rfl

/-- The truncation is tight. -/
theorem tight :
    7301628695930103 ^ 3664 ≤ CertC15.M * (10 ^ 15) ^ 3664 ∧
      CertC15.M * (10 ^ 15) ^ 3664 < 7301628695930104 ^ 3664 := by
  constructor <;> native_decide

end CapCertC15
end ShannonBounds
