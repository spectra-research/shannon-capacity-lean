/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
import ShannonBounds.CertC11
import ShannonBounds.CapC11
import ShannonBounds.Decimal

/-!
# `Theta (C11) >= 5.295492315784620`

`CertC11.bound` is conditional on a port system whose seven families have the sizes in
`w0`.  The base system of `BaseC11` has exactly those sizes, all proved there.  Transporting
along `strongPower Cyc11 207 ≃g strongPower G3 69` gives the capacity bound.
-/

namespace ShannonBounds
namespace CapCertC11

open SimpleGraph

/-- The seven families of the `C11` base system have the sizes recorded in `w0`. -/
theorem base_fam_card : ∀ a, (BaseC11.base.fam a).card = CertC11.w0 a := by
  intro a
  cases a
  · rw [RichPortSystem.card_fam_B, BaseC11.base_N, BaseC11.base_d]; rfl
  · rw [RichPortSystem.card_fam_N, BaseC11.base_eta]; rfl
  · exact BaseC11.base_Xc_false
  · exact BaseC11.base_Xc_true
  · rw [RichPortSystem.card_fam_O, BaseC11.base_d]; rfl
  · rw [RichPortSystem.card_fam_H, BaseC11.base_d]; rfl
  · rw [RichPortSystem.card_fam_V, BaseC11.base_d]; rfl

/-- The independent set, in the `69`-th strong power of the base graph. -/
theorem alpha_G3_ge : CertC11.M ≤ (strongPower BaseC11.G3 69).indepNum :=
  CertC11.bound BaseC11.base base_fam_card

/-- `C11^(box 207)` is the `69`-th strong power of `C11^(box 3)`. -/
def iso207 : strongPower BaseC11.Cyc11 207 ≃g strongPower BaseC11.G3 69 :=
  (strongPower_mul_iso BaseC11.Cyc11 3 69).trans
    (strongPower_congr CapC11.G3_iso 69).symm

/-- The independent set, in `C11^(box 207)`. -/
theorem alpha_strongPower_ge :
    CertC11.M ≤ (strongPower BaseC11.Cyc11 207).indepNum := by
  rw [independenceNumber_iso iso207]
  exact alpha_G3_ge

/-- The capacity bound, in exact root form. -/
theorem shannonCapacity_Cyc_ge :
    ((CertC11.M : ℕ) : ℝ) ^ ((1 : ℝ) / (207 : ℕ)) ≤ shannonCapacity BaseC11.Cyc11 := by
  calc ((CertC11.M : ℕ) : ℝ) ^ ((1 : ℝ) / (207 : ℕ))
      ≤ (((strongPower BaseC11.Cyc11 207).indepNum : ℕ) : ℝ) ^ ((1 : ℝ) / (207 : ℕ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast alpha_strongPower_ge
    _ ≤ shannonCapacity BaseC11.Cyc11 :=
        shannonCapacity_ge_root BaseC11.Cyc11 207 (by norm_num)

theorem shannonCapacity_cycleGraph_ge :
    ((CertC11.M : ℕ) : ℝ) ^ ((1 : ℝ) / (207 : ℕ))
      ≤ shannonCapacity (SimpleGraph.cycleGraph 11) := by
  rw [← CapC11.Cyc_eq_cycleGraph]
  exact shannonCapacity_Cyc_ge

/-- **`Theta (cycleGraph 11) >= 5.295492315784620`**. -/
theorem shannonCapacity_cycleGraph_11_ge :
    (5.295492315784620 : ℝ) ≤ shannonCapacity (SimpleGraph.cycleGraph 11) := by
  have h := shannonCapacity_cycleGraph_ge
  refine le_trans ?_ h
  rw [show ((5.295492315784620 : ℝ))
      = ((5295492315784620 : ℕ) : ℝ) / ((1000000000000000 : ℕ) : ℝ) by norm_num]
  exact Decimal.decimal_le (by norm_num) (by norm_num) (by native_decide) le_rfl

/-- The truncation is tight. -/
theorem tight :
    5295492315784620 ^ 207 ≤ CertC11.M * (10 ^ 15) ^ 207 ∧
      CertC11.M * (10 ^ 15) ^ 207 < 5295492315784621 ^ 207 := by
  constructor <;> native_decide

end CapCertC11
end ShannonBounds
