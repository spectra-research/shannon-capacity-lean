/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# `G3` really is `C11^(box 3)`

`BaseC11.G3` is defined by a `Bool`-valued conflict test on base-11 codes, chosen so
that `native_decide` can evaluate it.  This file exhibits the 11-cycle `Cyc11` explicitly
and proves that the test is exactly conflict in `C11`, coordinatewise, so that `G3`
is the strong cube of the 11-cycle.
-/
import ShannonBounds.BaseC11
import ShannonBounds.Defs

namespace ShannonBounds
namespace BaseC11

/-- The 11-cycle `C11`: `a` and `b` are adjacent iff they differ by one, cyclically. -/
def Cyc11 : SimpleGraph (Fin 11) where
  Adj a b := (a.val + 1) % 11 = b.val ∨ (b.val + 1) % 11 = a.val
  symm := ⟨by
    intro a b h
    exact h.symm⟩
  loopless := ⟨by decide⟩

instance decCyc11 : DecidableRel Cyc11.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val + 1) % 11 = b.val ∨ (b.val + 1) % 11 = a.val))

/-- Coordinate `k` of a code, as an element of `Fin 11`. -/
def coord (m : Nat) (u : Code) : Fin 11 := ⟨dgt m u, dgt_lt m u⟩

/-- The `Bool` test `sconf` is exactly conflict in the 11-cycle. -/
lemma sconf_iff_conflict (a b : Fin 11) : sconf a.val b.val = true ↔ conflict Cyc11 a b := by
  native_decide +revert

/-- **`G3` is `C11^(box 3)`.**  Conflict in `G3` is conflict in *every* one of the three
`C11`-coordinates, which is the defining property of the strong cube. -/
lemma conflict_G3_iff_coords (u v : Code) :
    conflict G3 u v ↔
      (conflict Cyc11 (coord 1 u) (coord 1 v) ∧ conflict Cyc11 (coord 11 u) (coord 11 v) ∧
       conflict Cyc11 (coord 121 u) (coord 121 v)) := by
  have key : ∀ m : Nat,
      (sconf (dgt m u) (dgt m v) = true) ↔ conflict Cyc11 (coord m u) (coord m v) :=
    fun m => sconf_iff_conflict (coord m u) (coord m v)
  rw [conflict_G3, wconf]
  simp only [Bool.and_eq_true, key]
  tauto

/-- The adjacency form of the same statement. -/
lemma adj_G3_iff_coords (u v : Code) :
    G3.Adj u v ↔ u ≠ v ∧
      (conflict Cyc11 (coord 1 u) (coord 1 v) ∧ conflict Cyc11 (coord 11 u) (coord 11 v) ∧
       conflict Cyc11 (coord 121 u) (coord 121 v)) := by
  constructor
  · intro h
    exact ⟨h.1, (conflict_G3_iff_coords u v).mp (Or.inr h)⟩
  · intro ⟨hne, h⟩
    rcases (conflict_G3_iff_coords u v).mpr h with he | h'
    · exact absurd he hne
    · exact h'

end BaseC11

end ShannonBounds
