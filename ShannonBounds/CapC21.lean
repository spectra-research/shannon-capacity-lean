/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# The graph of `BaseC21Data` as a strong power of the cycle graph

Two identifications:
* `G4 ≃g strongPower Cyc21 4`, via the base-21 digit expansion `finFunctionFinEquiv`;
* `Cyc21 = SimpleGraph.cycleGraph 21`.
-/
import ShannonBounds.CycleC21
import ShannonBounds.Flatten
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace ShannonBounds
namespace CapC21

open BaseC21 SimpleGraph

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 10000000
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

/-- Base-21 digit expansion `Fin 194481 ≃ (Fin 4 → Fin 21)`. -/
def codeEquiv : Code ≃ (Fin 4 → Fin 21) := (@finFunctionFinEquiv 21 4).symm

lemma codeEquiv_apply (u : Code) (i : Fin 4) :
    (codeEquiv u i : ℕ) = u.val / 21 ^ (i : ℕ) % 21 := rfl

lemma codeEquiv_coord_pow (u : Code) (i : Fin 4) :
    codeEquiv u i = coord (21 ^ (i : ℕ)) u := by
  apply Fin.ext
  exact codeEquiv_apply u i

lemma forall_coord_iff (u v : Code) :
    (∀ i : Fin 4, conflict Cyc21 (codeEquiv u i) (codeEquiv v i)) ↔
      (conflict Cyc21 (coord 1 u) (coord 1 v) ∧
       conflict Cyc21 (coord 21 u) (coord 21 v) ∧
       conflict Cyc21 (coord 441 u) (coord 441 v) ∧
       conflict Cyc21 (coord 9261 u) (coord 9261 v)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [codeEquiv_coord_pow] using h 0
    · simpa [codeEquiv_coord_pow] using h 1
    · simpa [codeEquiv_coord_pow] using h 2
    · simpa [codeEquiv_coord_pow] using h 3
  · intro h i
    rw [codeEquiv_coord_pow u i, codeEquiv_coord_pow v i]
    fin_cases i
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2.1
    · simpa using h.2.2.2

/-- **`G4 ≃g strongPower Cyc21 4`.** -/
def G4_iso : G4 ≃g strongPower Cyc21 4 where
  toEquiv := codeEquiv
  map_rel_iff' := by
    intro u v
    have hc : conflict (strongPower Cyc21 4) (codeEquiv u) (codeEquiv v) ↔ conflict G4 u v := by
      rw [conflict_strongPower, conflict_G4_iff_coords]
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
theorem Cyc_eq_cycleGraph : Cyc21 = SimpleGraph.cycleGraph 21 := by
  ext a b
  revert a b
  decide

end CapC21
end ShannonBounds
