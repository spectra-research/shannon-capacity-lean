/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# From the 72-leaf lift tree to `Theta (C13)`
-/
import ShannonBounds.CycleC13
import ShannonBounds.Flatten
import ShannonBounds.IterC13
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace ShannonBounds
namespace CapC13

open BaseC13 IterC13 SimpleGraph

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 10000000
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

/-- Base-13 digit expansion `Fin 4826809 ≃ (Fin 6 → Fin 13)`. -/
def codeEquiv : Code ≃ (Fin 6 → Fin 13) := (@finFunctionFinEquiv 13 6).symm

lemma codeEquiv_apply (u : Code) (i : Fin 6) :
    (codeEquiv u i : ℕ) = u.val / 13 ^ (i : ℕ) % 13 := rfl

lemma codeEquiv_coord_pow (u : Code) (i : Fin 6) :
    codeEquiv u i = coord (13 ^ (i : ℕ)) u := by
  apply Fin.ext
  exact codeEquiv_apply u i

lemma forall_coord_iff (u v : Code) :
    (∀ i : Fin 6, conflict Cyc13 (codeEquiv u i) (codeEquiv v i)) ↔
      (conflict Cyc13 (coord 1 u) (coord 1 v) ∧
       conflict Cyc13 (coord 13 u) (coord 13 v) ∧
       conflict Cyc13 (coord 169 u) (coord 169 v) ∧
       conflict Cyc13 (coord 2197 u) (coord 2197 v) ∧
       conflict Cyc13 (coord 28561 u) (coord 28561 v) ∧
       conflict Cyc13 (coord 371293 u) (coord 371293 v)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [codeEquiv_coord_pow] using h 0
    · simpa [codeEquiv_coord_pow] using h 1
    · simpa [codeEquiv_coord_pow] using h 2
    · simpa [codeEquiv_coord_pow] using h 3
    · simpa [codeEquiv_coord_pow] using h 4
    · simpa [codeEquiv_coord_pow] using h 5
  · intro h i
    rw [codeEquiv_coord_pow u i, codeEquiv_coord_pow v i]
    fin_cases i
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2.1
    · simpa using h.2.2.2.1
    · simpa using h.2.2.2.2.1
    · simpa using h.2.2.2.2.2

/-- **`G6 ≃g strongPower Cyc13 6`.** -/
def G6_iso : G6 ≃g strongPower Cyc13 6 where
  toEquiv := codeEquiv
  map_rel_iff' := by
    intro u v
    have hc : conflict (strongPower Cyc13 6) (codeEquiv u) (codeEquiv v) ↔ conflict G6 u v := by
      rw [conflict_strongPower, conflict_G6_iff_coords]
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

def isoT1 : GT1 ≃g strongPower Cyc13 12 :=
  (strongProd_congr G6_iso G6_iso).trans (strongPower_add_iso Cyc13 6 6).symm

def isoT2 : GT2 ≃g strongPower Cyc13 24 :=
  (strongProd_congr isoT1 isoT1).trans (strongPower_add_iso Cyc13 12 12).symm

def isoT3 : GT3 ≃g strongPower Cyc13 18 :=
  (strongProd_congr G6_iso isoT1).trans (strongPower_add_iso Cyc13 6 12).symm

def isoT4 : GT4 ≃g strongPower Cyc13 30 :=
  (strongProd_congr isoT1 isoT3).trans (strongPower_add_iso Cyc13 12 18).symm

def isoT5 : GT5 ≃g strongPower Cyc13 54 :=
  (strongProd_congr isoT2 isoT4).trans (strongPower_add_iso Cyc13 24 30).symm

def isoT6 : GT6 ≃g strongPower Cyc13 108 :=
  (strongProd_congr isoT5 isoT5).trans (strongPower_add_iso Cyc13 54 54).symm

def isoT7 : GT7 ≃g strongPower Cyc13 216 :=
  (strongProd_congr isoT6 isoT6).trans (strongPower_add_iso Cyc13 108 108).symm

def isoT8 : GT8 ≃g strongPower Cyc13 432 :=
  (strongProd_congr isoT7 isoT7).trans (strongPower_add_iso Cyc13 216 216).symm

/-- The independent set the tree produces in `C13^(box 432)`. -/
theorem alpha_strongPower_ge :
    (2444646010283624433488879693946957247297390608570812832640297338675524045045516782411262871164490324401230895174235293616541094788971772106878061026833380981567426597287894348487580317563955195281146775340405279736673167369803155186986544140064201627805585008291314436329303864262014528592048921046699712328849467929544782244235875772891817574400 : ℕ) ≤ (strongPower Cyc13 432).indepNum := by
  rw [← SimpleGraph.independenceNumber_iso isoT8]
  exact alpha_top_ge

/-- **The Shannon capacity bound**, in exact root form.  Numerically `6.30245508346494281037`. -/
theorem shannonCapacity_Cyc_ge :
    ((2444646010283624433488879693946957247297390608570812832640297338675524045045516782411262871164490324401230895174235293616541094788971772106878061026833380981567426597287894348487580317563955195281146775340405279736673167369803155186986544140064201627805585008291314436329303864262014528592048921046699712328849467929544782244235875772891817574400 : ℕ) : ℝ) ^ ((1 : ℝ) / (432 : ℕ)) ≤ shannonCapacity Cyc13 := by
  calc ((2444646010283624433488879693946957247297390608570812832640297338675524045045516782411262871164490324401230895174235293616541094788971772106878061026833380981567426597287894348487580317563955195281146775340405279736673167369803155186986544140064201627805585008291314436329303864262014528592048921046699712328849467929544782244235875772891817574400 : ℕ) : ℝ) ^ ((1 : ℝ) / (432 : ℕ))
      ≤ (((strongPower Cyc13 432).indepNum : ℕ) : ℝ) ^ ((1 : ℝ) / (432 : ℕ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast alpha_strongPower_ge
    _ ≤ shannonCapacity Cyc13 := shannonCapacity_ge_root Cyc13 432 (by norm_num)

/-- **`Cyc13` is Mathlib's `cycleGraph 13`.** -/
theorem Cyc_eq_cycleGraph : Cyc13 = SimpleGraph.cycleGraph 13 := by
  ext a b
  revert a b
  decide

/-- **`Theta (cycleGraph 13) >= 6.30245508346494281037`**, in exact root form.
The previously best known value is `6.300604251700`. -/
theorem shannonCapacity_cycleGraph_ge :
    ((2444646010283624433488879693946957247297390608570812832640297338675524045045516782411262871164490324401230895174235293616541094788971772106878061026833380981567426597287894348487580317563955195281146775340405279736673167369803155186986544140064201627805585008291314436329303864262014528592048921046699712328849467929544782244235875772891817574400 : ℕ) : ℝ) ^ ((1 : ℝ) / (432 : ℕ)) ≤
      shannonCapacity (SimpleGraph.cycleGraph 13) := by
  rw [← Cyc_eq_cycleGraph]
  exact shannonCapacity_Cyc_ge

end CapC13
end ShannonBounds
