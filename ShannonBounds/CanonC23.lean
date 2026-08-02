/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# `T = ports`: the port set is exactly the part of `I` that the ports touch

No `I`-word other than a parent is adjacent to any endpoint.  That is what makes
`eta` insensitive to which of the two endpoints a strip rule decides to call the
"parent": whichever orientation is chosen, the set of `I`-words removed is the same.

It is derived here from three facts already proved: `ports subset I`, privacy of the
alternatives, and independence of `I`.

For this cycle, 4 of the 31 pairs have `side = true`.
-/
import ShannonBounds.BaseC23

namespace ShannonBounds
namespace BaseC23

/-- **`T = ports`.**  An `I`-word is touched by the port structure iff it is a port. -/
theorem mem_T_iff (w : Code) (hw : w ∈ Iset) :
    (∃ r ∈ portsSet, ∃ c : Bool, conflict G4 w (bep c r)) ↔ w ∈ portsSet := by
  constructor
  · rintro ⟨r, hr, c, hc⟩
    rcases bool_eq_or_eq_not c (bside r) with rfl | rfl
    · rw [h_ep_parent r hr] at hc
      exact eq_of_conflict_of_indep isIndepSet_I hw (h_ports hr) hc ▸ hr
    · exact h_private r hr w hw (conflict_symm hc) ▸ hr
  · intro hw2
    refine ⟨w, hw2, bside w, ?_⟩
    rw [h_ep_parent w hw2]
    exact conflict_rfl w

/-- The orientation of every private pair, as a literal fact about the port table.
`side r = false` means the parent lies on the `c = false` transversal, i.e. the
canonical `P_0 = T` convention. -/
theorem sidesCheck : (pairsRaw.filter (fun p => p.2.2)).length = 4 := by native_decide

end BaseC23
end ShannonBounds
