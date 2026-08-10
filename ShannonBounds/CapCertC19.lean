/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
import ShannonBounds.CertC19
import ShannonBounds.CapC19
import ShannonBounds.Decimal

/-!
# `Theta (C19) >= 9.357200030000796`

`CertC19.bound` is conditional on a port system whose seven families have the sizes in
`w0`.  The base system of `BaseC19` has exactly those sizes, all proved there.  Transporting
along `strongPower Cyc19 11856 ≃g strongPower G4 2964` gives the capacity bound.
-/

namespace ShannonBounds
namespace CapCertC19

open SimpleGraph

/-- The seven families of the `C19` base system have the sizes recorded in `w0`. -/
theorem base_fam_card : ∀ a, (BaseC19.base.fam a).card = CertC19.w0 a := by
  intro a
  cases a
  · rw [RichPortSystem.card_fam_B, BaseC19.base_N, BaseC19.base_d]; rfl
  · rw [RichPortSystem.card_fam_N, BaseC19.base_eta]; rfl
  · exact BaseC19.base_Xc_false
  · exact BaseC19.base_Xc_true
  · rw [RichPortSystem.card_fam_O, BaseC19.base_d]; rfl
  · rw [RichPortSystem.card_fam_H, BaseC19.base_d]; rfl
  · rw [RichPortSystem.card_fam_V, BaseC19.base_d]; rfl

/-- The independent set, in the `2964`-th strong power of the base graph. -/
theorem alpha_G4_ge : CertC19.M ≤ (strongPower BaseC19.G4 2964).indepNum :=
  CertC19.bound BaseC19.base base_fam_card

/-- `C19^(box 11856)` is the `2964`-th strong power of `C19^(box 4)`. -/
def iso11856 : strongPower BaseC19.Cyc19 11856 ≃g strongPower BaseC19.G4 2964 :=
  (strongPower_mul_iso BaseC19.Cyc19 4 2964).trans
    (strongPower_congr CapC19.G4_iso 2964).symm

/-- The independent set, in `C19^(box 11856)`. -/
theorem alpha_strongPower_ge :
    CertC19.M ≤ (strongPower BaseC19.Cyc19 11856).indepNum := by
  rw [independenceNumber_iso iso11856]
  exact alpha_G4_ge

/-- The capacity bound, in exact root form. -/
theorem shannonCapacity_Cyc_ge :
    ((CertC19.M : ℕ) : ℝ) ^ ((1 : ℝ) / (11856 : ℕ)) ≤ shannonCapacity BaseC19.Cyc19 := by
  calc ((CertC19.M : ℕ) : ℝ) ^ ((1 : ℝ) / (11856 : ℕ))
      ≤ (((strongPower BaseC19.Cyc19 11856).indepNum : ℕ) : ℝ) ^ ((1 : ℝ) / (11856 : ℕ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast alpha_strongPower_ge
    _ ≤ shannonCapacity BaseC19.Cyc19 :=
        shannonCapacity_ge_root BaseC19.Cyc19 11856 (by norm_num)

theorem shannonCapacity_cycleGraph_ge :
    ((CertC19.M : ℕ) : ℝ) ^ ((1 : ℝ) / (11856 : ℕ))
      ≤ shannonCapacity (SimpleGraph.cycleGraph 19) := by
  rw [← CapC19.Cyc_eq_cycleGraph]
  exact shannonCapacity_Cyc_ge

/-- **`Theta (cycleGraph 19) >= 9.357200030000796`**. -/
theorem shannonCapacity_cycleGraph_19_ge :
    (9.357200030000796 : ℝ) ≤ shannonCapacity (SimpleGraph.cycleGraph 19) := by
  have h := shannonCapacity_cycleGraph_ge
  refine le_trans ?_ h
  rw [show ((9.357200030000796 : ℝ))
      = ((9357200030000796 : ℕ) : ℝ) / ((1000000000000000 : ℕ) : ℝ) by norm_num]
  exact Decimal.decimal_le (by norm_num) (by norm_num) (by native_decide) le_rfl

/-- The truncation is tight. -/
theorem tight :
    9357200030000796 ^ 11856 ≤ CertC19.M * (10 ^ 15) ^ 11856 ∧
      CertC19.M * (10 ^ 15) ^ 11856 < 9357200030000797 ^ 11856 := by
  constructor <;> native_decide

end CapCertC19
end ShannonBounds
