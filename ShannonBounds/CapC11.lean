/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# From the doubling tree to `Theta (C11)`

Chains together:
* `G3 ≃g strongPower Cyc11 3` -- base-11 digit expansion, `finFunctionFinEquiv`;
* `strongPower_add_iso` -- `strongPower G (m+n) ≃g strongPower G m ⊠ strongPower G n`;
* `strongProd_congr` -- congruence of the strong product;
* `independenceNumber_iso` -- independence number is an isomorphism invariant;
* `shannonCapacity_ge_root` -- the analytic step.

Because `3+3 = 6`, `6+6 = 12`, ..., `96+96 = 192`, no reassociation is needed:
each level of the tree is one application of `strongPower_add_iso`.
-/
import ShannonBounds.CycleC11
import ShannonBounds.Flatten
import ShannonBounds.IterC11
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace ShannonBounds
namespace CapC11

open BaseC11 IterC11 SimpleGraph

/- Same reason as in `IterC11.lean`: the 64-leaf product vertex type makes the
structural `DecidableEq` / `Fintype` instance terms exceed the default
`synthInstance.maxSize`. -/
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 4000000

/-- Base-11 digit expansion `Fin 1331 ≃ (Fin 3 → Fin 11)`.  The arguments of
`finFunctionFinEquiv : (Fin n → Fin m) ≃ Fin (m ^ n)` are given explicitly: left to
itself the elaborator has to solve `?m ^ ?n =?= 1331` and gives up. -/
def codeEquiv : Code ≃ (Fin 3 → Fin 11) :=
  (@finFunctionFinEquiv 11 3).symm

lemma codeEquiv_apply (u : Code) (i : Fin 3) :
    (codeEquiv u i : ℕ) = u.val / 11 ^ (i : ℕ) % 11 := rfl

/-- `codeEquiv u i` is the `coord` at modulus `11 ^ i`. -/
lemma codeEquiv_coord_pow (u : Code) (i : Fin 3) :
    codeEquiv u i = coord (11 ^ (i : ℕ)) u := by
  apply Fin.ext
  exact codeEquiv_apply u i

/-- The three coordinates of the digit expansion are the three `coord`s. -/
lemma forall_coord_iff (u v : Code) :
    (∀ i : Fin 3, conflict Cyc11 (codeEquiv u i) (codeEquiv v i)) ↔
      (conflict Cyc11 (coord 1 u) (coord 1 v) ∧ conflict Cyc11 (coord 11 u) (coord 11 v) ∧
       conflict Cyc11 (coord 121 u) (coord 121 v)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [codeEquiv_coord_pow] using h 0
    · simpa [codeEquiv_coord_pow] using h 1
    · simpa [codeEquiv_coord_pow] using h 2
  · intro h i
    rw [codeEquiv_coord_pow u i, codeEquiv_coord_pow v i]
    fin_cases i
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2

/-- **`G3 ≃g strongPower Cyc11 3`.** -/
def G3_iso : G3 ≃g strongPower Cyc11 3 where
  toEquiv := codeEquiv
  map_rel_iff' := by
    intro u v
    have hc : conflict (strongPower Cyc11 3) (codeEquiv u) (codeEquiv v) ↔ conflict G3 u v := by
      rw [conflict_strongPower, conflict_G3_iff_coords]
      exact forall_coord_iff u v
    constructor
    · rintro ⟨hne, h⟩
      have hne' : u ≠ v := fun huv => hne (by rw [huv])
      rcases hc.mp (Or.inr ⟨hne, h⟩) with heq | hadj
      · exact absurd heq hne'
      · exact hadj
    · rintro ⟨hne, h⟩
      rcases hc.mpr (Or.inr ⟨hne, h⟩) with heq | hadj
      · exact absurd (codeEquiv.injective heq) hne
      · exact hadj

/-! ### The six levels -/

def iso6 : G6 ≃g strongPower Cyc11 6 :=
  (strongProd_congr G3_iso G3_iso).trans (strongPower_add_iso Cyc11 3 3).symm

def iso12 : G12 ≃g strongPower Cyc11 12 :=
  (strongProd_congr iso6 iso6).trans (strongPower_add_iso Cyc11 6 6).symm

def iso24 : G24 ≃g strongPower Cyc11 24 :=
  (strongProd_congr iso12 iso12).trans (strongPower_add_iso Cyc11 12 12).symm

def iso48 : G48 ≃g strongPower Cyc11 48 :=
  (strongProd_congr iso24 iso24).trans (strongPower_add_iso Cyc11 24 24).symm

def iso96 : G96 ≃g strongPower Cyc11 96 :=
  (strongProd_congr iso48 iso48).trans (strongPower_add_iso Cyc11 48 48).symm

def iso192 : G192 ≃g strongPower Cyc11 192 :=
  (strongProd_congr iso96 iso96).trans (strongPower_add_iso Cyc11 96 96).symm

/-! ### The transported bound -/

/-- The independent set the tree produces in `C11^(box 192)`. -/
theorem alpha_strongPower_ge_192 :
    (9425550564588300328751676683351518151960657650132594205366652671355651621520890088628177598871610283300727982268577661321394254318163565441 : ℕ)
      ≤ (strongPower Cyc11 192).indepNum := by
  rw [← SimpleGraph.independenceNumber_iso iso192]
  exact alpha_G192_ge

/-- **The balanced-tree Shannon capacity bound**, in exact root form.  Numerically the
right-hand side is `5.294494655027906...`; the optimal tree below improves it. -/
theorem shannonCapacity_Cyc_ge_192 :
    ((9425550564588300328751676683351518151960657650132594205366652671355651621520890088628177598871610283300727982268577661321394254318163565441 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (192 : ℕ)) ≤ shannonCapacity Cyc11 := by
  calc ((9425550564588300328751676683351518151960657650132594205366652671355651621520890088628177598871610283300727982268577661321394254318163565441 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (192 : ℕ))
      ≤ (((strongPower Cyc11 192).indepNum : ℕ) : ℝ) ^ ((1 : ℝ) / (192 : ℕ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast alpha_strongPower_ge_192
    _ ≤ shannonCapacity Cyc11 := shannonCapacity_ge_root Cyc11 192 (by norm_num)


/-! ### The optimal tree: powers 9, 21, 42, 45, 87, 174

`strongPower_add_iso` is stated for arbitrary `m + n`, so the unbalanced tree costs
nothing extra: `3 + 6 = 9`, `9 + 12 = 21`, `21 + 21 = 42`, `21 + 24 = 45`,
`42 + 45 = 87`, `87 + 87 = 174`. -/

def iso9 : G9 ≃g strongPower Cyc11 9 :=
  (strongProd_congr G3_iso iso6).trans (strongPower_add_iso Cyc11 3 6).symm

def iso21 : G21 ≃g strongPower Cyc11 21 :=
  (strongProd_congr iso9 iso12).trans (strongPower_add_iso Cyc11 9 12).symm

def iso42 : G42 ≃g strongPower Cyc11 42 :=
  (strongProd_congr iso21 iso21).trans (strongPower_add_iso Cyc11 21 21).symm

def iso45 : G45 ≃g strongPower Cyc11 45 :=
  (strongProd_congr iso21 iso24).trans (strongPower_add_iso Cyc11 21 24).symm

def iso87 : G87 ≃g strongPower Cyc11 87 :=
  (strongProd_congr iso42 iso45).trans (strongPower_add_iso Cyc11 42 45).symm

def iso174 : G174 ≃g strongPower Cyc11 174 :=
  (strongProd_congr iso87 iso87).trans (strongPower_add_iso Cyc11 87 87).symm

/-- The independent set the tree produces in `C11^(box 174)`. -/
theorem alpha_strongPower_ge :
    (882221744100632005674769618013933735011419532711315494280102505401018850276155712572128940587489665742428394773529899847139897 : ℕ)
      ≤ (strongPower Cyc11 174).indepNum := by
  rw [← SimpleGraph.independenceNumber_iso iso174]
  exact alpha_G174_ge

/-- **The Shannon capacity bound**, in exact root form.  Numerically the right-hand
side is `5.294502522149606...`, the best value the lift tree attains at any power. -/
theorem shannonCapacity_Cyc_ge :
    ((882221744100632005674769618013933735011419532711315494280102505401018850276155712572128940587489665742428394773529899847139897 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (174 : ℕ)) ≤ shannonCapacity Cyc11 := by
  calc ((882221744100632005674769618013933735011419532711315494280102505401018850276155712572128940587489665742428394773529899847139897 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (174 : ℕ))
      ≤ (((strongPower Cyc11 174).indepNum : ℕ) : ℝ) ^ ((1 : ℝ) / (174 : ℕ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast alpha_strongPower_ge
    _ ≤ shannonCapacity Cyc11 := shannonCapacity_ge_root Cyc11 174 (by norm_num)


/-- **`Cyc11` is Mathlib's `cycleGraph 11`.** -/
theorem Cyc_eq_cycleGraph : Cyc11 = SimpleGraph.cycleGraph 11 := by
  ext a b
  revert a b
  decide

/-- **`Theta (cycleGraph 11) >= 5.294502522149606...`**, in exact root form. -/
theorem shannonCapacity_cycleGraph_ge :
    ((882221744100632005674769618013933735011419532711315494280102505401018850276155712572128940587489665742428394773529899847139897 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (174 : ℕ)) ≤ shannonCapacity (SimpleGraph.cycleGraph 11) := by
  rw [← Cyc_eq_cycleGraph]
  exact shannonCapacity_Cyc_ge

/-- The balanced-tree bound, likewise against Mathlib's cycle graph. -/
theorem shannonCapacity_cycleGraph_ge_192 :
    ((9425550564588300328751676683351518151960657650132594205366652671355651621520890088628177598871610283300727982268577661321394254318163565441 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (192 : ℕ)) ≤ shannonCapacity (SimpleGraph.cycleGraph 11) := by
  rw [← Cyc_eq_cycleGraph]
  exact shannonCapacity_Cyc_ge_192

end CapC11
end ShannonBounds
