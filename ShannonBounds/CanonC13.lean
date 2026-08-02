/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# `T = ports` for `C13`, and the orientation of the port table
-/
import ShannonBounds.BaseC13

namespace ShannonBounds
namespace BaseC13

set_option maxRecDepth 4000000

/-- **`T = ports`.**  An `I`-word is touched by the port structure iff it is a port. -/
theorem mem_T_iff (w : Code) (hw : w ∈ Iset) :
    (∃ r ∈ portsSet, ∃ c : Bool, conflict G6 w (bep c r)) ↔ w ∈ portsSet := by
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

/-- Every side is `false`: the parent transversal is `P_0`, the canonical convention, so
`eta` does not depend on which endpoint a strip rule calls the parent.  In the
`K`-equivariant encoding this is the definition of `bside` rather than a property of a
1014-row table; `pairConflict` is what records that the six representative pairs really
are conflicting `(parent, alternative)` pairs. -/
theorem sidesCheck : ∀ r : Code, bside r = false := fun _ => rfl

end BaseC13
end ShannonBounds
