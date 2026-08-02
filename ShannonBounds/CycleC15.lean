/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# `G4` really is `C15^(box 4)`
-/
import ShannonBounds.BaseC15
import ShannonBounds.Defs

namespace ShannonBounds
namespace BaseC15

/-- The 15-cycle. -/
def Cyc15 : SimpleGraph (Fin 15) where
  Adj a b := (a.val + 1) % 15 = b.val ∨ (b.val + 1) % 15 = a.val
  symm := ⟨by
    intro a b h
    exact h.symm⟩
  loopless := ⟨by decide⟩

instance decCyc15 : DecidableRel Cyc15.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val + 1) % 15 = b.val ∨ (b.val + 1) % 15 = a.val))

/-- Coordinate `k` of a code, as an element of `Fin 15`. -/
def coord (m : Nat) (u : Code) : Fin 15 := ⟨dgt m u, dgt_lt m u⟩

lemma sconf_iff_conflict (a b : Fin 15) : sconf a.val b.val = true ↔ conflict Cyc15 a b := by
  native_decide +revert

/-- **`G4` is `C15^(box 4)`.** -/
lemma conflict_G4_iff_coords (u v : Code) :
    conflict G4 u v ↔
      (conflict Cyc15 (coord 1 u) (coord 1 v) ∧
       conflict Cyc15 (coord 15 u) (coord 15 v) ∧
       conflict Cyc15 (coord 225 u) (coord 225 v) ∧
       conflict Cyc15 (coord 3375 u) (coord 3375 v)) := by
  have key : ∀ m : Nat,
      (sconf (dgt m u) (dgt m v) = true) ↔ conflict Cyc15 (coord m u) (coord m v) :=
    fun m => sconf_iff_conflict (coord m u) (coord m v)
  rw [conflict_G4, wconf_eq]
  simp only [Bool.and_eq_true, key]
  tauto

end BaseC15
end ShannonBounds
