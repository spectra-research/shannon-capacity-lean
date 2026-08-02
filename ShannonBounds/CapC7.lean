/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# From the doubling tree to `Theta (C7)`

Chains together:
* `G5 ≃g strongPower Cyc7 5` -- base-7 digit expansion, `finFunctionFinEquiv`;
* `strongPower_add_iso` -- `strongPower G (m+n) ≃g strongPower G m ⊠ strongPower G n`;
* `strongProd_congr` -- congruence of the strong product;
* `independenceNumber_iso` -- independence number is an isomorphism invariant;
* `shannonCapacity_ge_root` -- the analytic step.

Because `5+5 = 10`, `10+10 = 20`, ..., `80+80 = 160`, no reassociation is needed:
each level of the tree is one application of `strongPower_add_iso`.
-/
import ShannonBounds.CycleC7
import ShannonBounds.Flatten
import ShannonBounds.IterC7
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace ShannonBounds
namespace CapC7

open BaseC7 IterC7 SimpleGraph

/- The power-200 tree is one `Prod` level deeper than the balanced power-160 one, so the
structural `DecidableEq` / `Fintype` instance *terms* exceed the default
`synthInstance.maxSize`.  They are the ordinary structural instances, merely big. -/
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 4000000

/-- Base-7 digit expansion `Fin 16807 ≃ (Fin 5 → Fin 7)`. -/
def codeEquiv : Code ≃ (Fin 5 → Fin 7) :=
  (@finFunctionFinEquiv 7 5).symm

lemma codeEquiv_apply (u : Code) (i : Fin 5) :
    (codeEquiv u i : ℕ) = u.val / 7 ^ (i : ℕ) % 7 := rfl


/-- `codeEquiv u i` is the `coord` at modulus `7 ^ i`. -/
lemma codeEquiv_coord_pow (u : Code) (i : Fin 5) :
    codeEquiv u i = coord (7 ^ (i : ℕ)) u := by
  apply Fin.ext
  exact codeEquiv_apply u i

/-- The five coordinates of the digit expansion are the five `coord`s. -/
lemma forall_coord_iff (u v : Code) :
    (∀ i : Fin 5, conflict Cyc7 (codeEquiv u i) (codeEquiv v i)) ↔
      (conflict Cyc7 (coord 1 u) (coord 1 v) ∧ conflict Cyc7 (coord 7 u) (coord 7 v) ∧
       conflict Cyc7 (coord 49 u) (coord 49 v) ∧ conflict Cyc7 (coord 343 u) (coord 343 v) ∧
       conflict Cyc7 (coord 2401 u) (coord 2401 v)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [codeEquiv_coord_pow] using h 0
    · simpa [codeEquiv_coord_pow] using h 1
    · simpa [codeEquiv_coord_pow] using h 2
    · simpa [codeEquiv_coord_pow] using h 3
    · simpa [codeEquiv_coord_pow] using h 4
  · intro h i
    rw [codeEquiv_coord_pow u i, codeEquiv_coord_pow v i]
    fin_cases i
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2.1
    · simpa using h.2.2.2.1
    · simpa using h.2.2.2.2

/-- **`G5 ≃g strongPower Cyc7 5`.** -/
def G5_iso : G5 ≃g strongPower Cyc7 5 where
  toEquiv := codeEquiv
  map_rel_iff' := by
    intro u v
    have hc : conflict (strongPower Cyc7 5) (codeEquiv u) (codeEquiv v) ↔ conflict G5 u v := by
      rw [conflict_strongPower, conflict_G5_iff_coords]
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

/-! ### The five levels -/

def iso10 : G10 ≃g strongPower Cyc7 10 :=
  (strongProd_congr G5_iso G5_iso).trans (strongPower_add_iso Cyc7 5 5).symm

def iso20 : G20 ≃g strongPower Cyc7 20 :=
  (strongProd_congr iso10 iso10).trans (strongPower_add_iso Cyc7 10 10).symm

def iso40 : G40 ≃g strongPower Cyc7 40 :=
  (strongProd_congr iso20 iso20).trans (strongPower_add_iso Cyc7 20 20).symm

def iso80 : G80 ≃g strongPower Cyc7 80 :=
  (strongProd_congr iso40 iso40).trans (strongPower_add_iso Cyc7 40 40).symm

def iso160 : G160 ≃g strongPower Cyc7 160 :=
  (strongProd_congr iso80 iso80).trans (strongPower_add_iso Cyc7 80 80).symm

/-! ### The transported bound -/

/-- The independent set the tree produces in `C7^(box 160)`. -/
theorem alpha_strongPower_ge_160 :
    (12281408181434450060325226149378858328219692008676716431035966019691146672962938369 : ℕ)
      ≤ (strongPower Cyc7 160).indepNum := by
  rw [← SimpleGraph.independenceNumber_iso iso160]
  exact alpha_G160_ge

/-- **The balanced-tree Shannon capacity bound**, in exact root form.  Numerically the
right-hand side is `3.258800700819712...`; the optimal tree below improves it. -/
theorem shannonCapacity_Cyc_ge_160 :
    ((12281408181434450060325226149378858328219692008676716431035966019691146672962938369 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (160 : ℕ)) ≤ shannonCapacity Cyc7 := by
  calc ((12281408181434450060325226149378858328219692008676716431035966019691146672962938369 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (160 : ℕ))
      ≤ (((strongPower Cyc7 160).indepNum : ℕ) : ℝ) ^ ((1 : ℝ) / (160 : ℕ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast alpha_strongPower_ge_160
    _ ≤ shannonCapacity Cyc7 := shannonCapacity_ge_root Cyc7 160 (by norm_num)


/-! ### The optimal tree: powers 15, 25, 50, 100, 200

`strongPower_add_iso` is stated for arbitrary `m + n`, so an unbalanced tree costs
nothing extra: `5 + 10 = 15`, `10 + 15 = 25`, `25 + 25 = 50`, and so on. -/

def iso15 : G15 ≃g strongPower Cyc7 15 :=
  (strongProd_congr G5_iso iso10).trans (strongPower_add_iso Cyc7 5 10).symm

def iso25 : G25 ≃g strongPower Cyc7 25 :=
  (strongProd_congr iso10 iso15).trans (strongPower_add_iso Cyc7 10 15).symm

def iso50 : G50 ≃g strongPower Cyc7 50 :=
  (strongProd_congr iso25 iso25).trans (strongPower_add_iso Cyc7 25 25).symm

def iso100 : G100 ≃g strongPower Cyc7 100 :=
  (strongProd_congr iso50 iso50).trans (strongPower_add_iso Cyc7 50 50).symm

def iso200 : G200 ≃g strongPower Cyc7 200 :=
  (strongProd_congr iso100 iso100).trans (strongPower_add_iso Cyc7 100 100).symm

/-- The independent set the tree produces in `C7^(box 200)`. -/
theorem alpha_strongPower_ge :
    (4089635995108338053456272492117641008738901835089431264388780413340766441486608118807897325023935704961 : ℕ)
      ≤ (strongPower Cyc7 200).indepNum := by
  rw [← SimpleGraph.independenceNumber_iso iso200]
  exact alpha_G200_ge

/-- **The Shannon capacity bound**, in exact root form.  Numerically the right-hand
side is `3.258805369885465...`, the best value the lift tree attains at any power. -/
theorem shannonCapacity_Cyc_ge :
    ((4089635995108338053456272492117641008738901835089431264388780413340766441486608118807897325023935704961 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (200 : ℕ)) ≤ shannonCapacity Cyc7 := by
  calc ((4089635995108338053456272492117641008738901835089431264388780413340766441486608118807897325023935704961 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (200 : ℕ))
      ≤ (((strongPower Cyc7 200).indepNum : ℕ) : ℝ) ^ ((1 : ℝ) / (200 : ℕ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast alpha_strongPower_ge
    _ ≤ shannonCapacity Cyc7 := shannonCapacity_ge_root Cyc7 200 (by norm_num)


/-- **`Cyc7` is Mathlib's `cycleGraph 7`.** -/
theorem Cyc_eq_cycleGraph : Cyc7 = SimpleGraph.cycleGraph 7 := by
  ext a b
  revert a b
  decide

/-- **`Theta (cycleGraph 7) >= 3.258805369885465...`**, in exact root form. -/
theorem shannonCapacity_cycleGraph_ge :
    ((4089635995108338053456272492117641008738901835089431264388780413340766441486608118807897325023935704961 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (200 : ℕ)) ≤ shannonCapacity (SimpleGraph.cycleGraph 7) := by
  rw [← Cyc_eq_cycleGraph]
  exact shannonCapacity_Cyc_ge

/-- The balanced-tree bound, likewise against Mathlib's cycle graph. -/
theorem shannonCapacity_cycleGraph_ge_160 :
    ((12281408181434450060325226149378858328219692008676716431035966019691146672962938369 : ℕ) : ℝ)
        ^ ((1 : ℝ) / (160 : ℕ)) ≤ shannonCapacity (SimpleGraph.cycleGraph 7) := by
  rw [← Cyc_eq_cycleGraph]
  exact shannonCapacity_Cyc_ge_160

end CapC7
end ShannonBounds
