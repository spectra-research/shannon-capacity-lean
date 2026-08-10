/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# `G4` really is `C21^(box 4)`
-/
import ShannonBounds.BaseC21Data
import ShannonBounds.Defs

namespace ShannonBounds
namespace BaseC21

/-- The 21-cycle. -/
def Cyc21 : SimpleGraph (Fin 21) where
  Adj a b := (a.val + 1) % 21 = b.val ∨ (b.val + 1) % 21 = a.val
  symm := ⟨by
    intro a b h
    exact h.symm⟩
  loopless := ⟨by decide⟩

instance decCyc21 : DecidableRel Cyc21.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val + 1) % 21 = b.val ∨ (b.val + 1) % 21 = a.val))

/-- Coordinate `k` of a code, as an element of `Fin 21`. -/
def coord (m : Nat) (u : Code) : Fin 21 := ⟨dgt m u, dgt_lt m u⟩

lemma sconf_iff_conflict (a b : Fin 21) : sconf a.val b.val = true ↔ conflict Cyc21 a b := by
  native_decide +revert

/-- **`G4` is `C21^(box 4)`.** -/
lemma conflict_G4_iff_coords (u v : Code) :
    conflict G4 u v ↔
      (conflict Cyc21 (coord 1 u) (coord 1 v) ∧
       conflict Cyc21 (coord 21 u) (coord 21 v) ∧
       conflict Cyc21 (coord 441 u) (coord 441 v) ∧
       conflict Cyc21 (coord 9261 u) (coord 9261 v)) := by
  have key : ∀ m : Nat,
      (sconf (dgt m u) (dgt m v) = true) ↔ conflict Cyc21 (coord m u) (coord m v) :=
    fun m => sconf_iff_conflict (coord m u) (coord m v)
  rw [conflict_G4, wconf_eq]
  simp only [Bool.and_eq_true, key]
  tauto

end BaseC21
end ShannonBounds
