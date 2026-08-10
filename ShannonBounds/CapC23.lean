/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# The graph of `BaseC23Data` as a strong power of the cycle graph

Two identifications:
* `G4 ≃g strongPower Cyc23 4`, via the base-23 digit expansion `finFunctionFinEquiv`;
* `Cyc23 = SimpleGraph.cycleGraph 23`.
-/
import ShannonBounds.CycleC23
import ShannonBounds.Flatten
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace ShannonBounds
namespace CapC23

open BaseC23 SimpleGraph

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 10000000
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

/-- Base-23 digit expansion `Fin 279841 ≃ (Fin 4 → Fin 23)`. -/
def codeEquiv : Code ≃ (Fin 4 → Fin 23) := (@finFunctionFinEquiv 23 4).symm

lemma codeEquiv_apply (u : Code) (i : Fin 4) :
    (codeEquiv u i : ℕ) = u.val / 23 ^ (i : ℕ) % 23 := rfl

lemma codeEquiv_coord_pow (u : Code) (i : Fin 4) :
    codeEquiv u i = coord (23 ^ (i : ℕ)) u := by
  apply Fin.ext
  exact codeEquiv_apply u i

lemma forall_coord_iff (u v : Code) :
    (∀ i : Fin 4, conflict Cyc23 (codeEquiv u i) (codeEquiv v i)) ↔
      (conflict Cyc23 (coord 1 u) (coord 1 v) ∧
       conflict Cyc23 (coord 23 u) (coord 23 v) ∧
       conflict Cyc23 (coord 529 u) (coord 529 v) ∧
       conflict Cyc23 (coord 12167 u) (coord 12167 v)) := by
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

/-- **`G4 ≃g strongPower Cyc23 4`.** -/
def G4_iso : G4 ≃g strongPower Cyc23 4 where
  toEquiv := codeEquiv
  map_rel_iff' := by
    intro u v
    have hc : conflict (strongPower Cyc23 4) (codeEquiv u) (codeEquiv v) ↔ conflict G4 u v := by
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
theorem Cyc_eq_cycleGraph : Cyc23 = SimpleGraph.cycleGraph 23 := by
  ext a b
  revert a b
  decide

end CapC23
end ShannonBounds
