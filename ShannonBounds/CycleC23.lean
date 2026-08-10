/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# `G4` really is `C23^(box 4)`
-/
import ShannonBounds.BaseC23Data
import ShannonBounds.Defs

namespace ShannonBounds
namespace BaseC23

/-- The 23-cycle. -/
def Cyc23 : SimpleGraph (Fin 23) where
  Adj a b := (a.val + 1) % 23 = b.val ∨ (b.val + 1) % 23 = a.val
  symm := ⟨by
    intro a b h
    exact h.symm⟩
  loopless := ⟨by decide⟩

instance decCyc23 : DecidableRel Cyc23.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val + 1) % 23 = b.val ∨ (b.val + 1) % 23 = a.val))

/-- Coordinate `k` of a code, as an element of `Fin 23`. -/
def coord (m : Nat) (u : Code) : Fin 23 := ⟨dgt m u, dgt_lt m u⟩

lemma sconf_iff_conflict (a b : Fin 23) : sconf a.val b.val = true ↔ conflict Cyc23 a b := by
  native_decide +revert

/-- **`G4` is `C23^(box 4)`.** -/
lemma conflict_G4_iff_coords (u v : Code) :
    conflict G4 u v ↔
      (conflict Cyc23 (coord 1 u) (coord 1 v) ∧
       conflict Cyc23 (coord 23 u) (coord 23 v) ∧
       conflict Cyc23 (coord 529 u) (coord 529 v) ∧
       conflict Cyc23 (coord 12167 u) (coord 12167 v)) := by
  have key : ∀ m : Nat,
      (sconf (dgt m u) (dgt m v) = true) ↔ conflict Cyc23 (coord m u) (coord m v) :=
    fun m => sconf_iff_conflict (coord m u) (coord m v)
  rw [conflict_G4, wconf_eq]
  simp only [Bool.and_eq_true, key]
  tauto

end BaseC23
end ShannonBounds
