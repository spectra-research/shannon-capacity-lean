/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# `G4` really is `C19^(box 4)`
-/
import ShannonBounds.BaseC19
import ShannonBounds.Defs

namespace ShannonBounds
namespace BaseC19

/-- The 19-cycle. -/
def Cyc19 : SimpleGraph (Fin 19) where
  Adj a b := (a.val + 1) % 19 = b.val ∨ (b.val + 1) % 19 = a.val
  symm := ⟨by
    intro a b h
    exact h.symm⟩
  loopless := ⟨by decide⟩

instance decCyc19 : DecidableRel Cyc19.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val + 1) % 19 = b.val ∨ (b.val + 1) % 19 = a.val))

/-- Coordinate `k` of a code, as an element of `Fin 19`. -/
def coord (m : Nat) (u : Code) : Fin 19 := ⟨dgt m u, dgt_lt m u⟩

lemma sconf_iff_conflict (a b : Fin 19) : sconf a.val b.val = true ↔ conflict Cyc19 a b := by
  native_decide +revert

/-- **`G4` is `C19^(box 4)`.** -/
lemma conflict_G4_iff_coords (u v : Code) :
    conflict G4 u v ↔
      (conflict Cyc19 (coord 1 u) (coord 1 v) ∧
       conflict Cyc19 (coord 19 u) (coord 19 v) ∧
       conflict Cyc19 (coord 361 u) (coord 361 v) ∧
       conflict Cyc19 (coord 6859 u) (coord 6859 v)) := by
  have key : ∀ m : Nat,
      (sconf (dgt m u) (dgt m v) = true) ↔ conflict Cyc19 (coord m u) (coord m v) :=
    fun m => sconf_iff_conflict (coord m u) (coord m v)
  rw [conflict_G4, wconf_eq]
  simp only [Bool.and_eq_true, key]
  tauto

end BaseC19
end ShannonBounds
