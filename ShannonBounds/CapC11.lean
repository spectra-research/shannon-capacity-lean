/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# The graph of `BaseC11Data` as a strong power of the cycle graph

Two identifications:
* `G3 ≃g strongPower Cyc11 3`, via the base-11 digit expansion `finFunctionFinEquiv`;
* `Cyc11 = SimpleGraph.cycleGraph 11`.
-/
import ShannonBounds.CycleC11
import ShannonBounds.Flatten
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace ShannonBounds
namespace CapC11

open BaseC11 SimpleGraph

/- The product vertex types make the structural `DecidableEq` / `Fintype` instance terms
exceed the default `synthInstance.maxSize`. -/
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 4000000

/-- Base-11 digit expansion `Fin 1331 ≃ (Fin 3 → Fin 11)`.  The arguments of
`finFunctionFinEquiv : (Fin n → Fin m) ≃ Fin (m ^ n)` are given explicitly. -/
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

/-- **`Cyc` is Mathlib's cycle graph.** -/
theorem Cyc_eq_cycleGraph : Cyc11 = SimpleGraph.cycleGraph 11 := by
  ext a b
  revert a b
  decide

end CapC11
end ShannonBounds
