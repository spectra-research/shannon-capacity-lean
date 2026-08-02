/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
import ShannonBounds.Decimal

/-!
# Lower bounds on the Shannon capacity of the odd cycles

Shannon capacity lower bounds for `C7`, `C11`, `C13`, `C15`, `C19`, `C21` and `C23`.
Each is stated as a truncation of the exact value proved in the corresponding `CapC*`
file, which has the form `N ^ (1/p)` for the size `N` of an explicit independent set in
`Cₙ^⊠p`, that file having already proved `N ≤ α(Cₙ^⊠p)`.
`Decimal.lean` bridges the two.
-/

namespace ShannonBounds

open SimpleGraph

theorem shannonCapacity_cycleGraph_7_ge :
    (3.258805369885465 : ℝ) ≤ shannonCapacity (cycleGraph 7) :=
  Decimal.cycleGraph_7

theorem shannonCapacity_cycleGraph_11_ge :
    (5.294502522149606 : ℝ) ≤ shannonCapacity (cycleGraph 11) :=
  Decimal.cycleGraph_11

theorem shannonCapacity_cycleGraph_13_ge :
    (6.302455083464942 : ℝ) ≤ shannonCapacity (cycleGraph 13) :=
  Decimal.cycleGraph_13

theorem shannonCapacity_cycleGraph_15_ge :
    (7.301600548493336 : ℝ) ≤ shannonCapacity (cycleGraph 15) :=
  Decimal.cycleGraph_15

theorem shannonCapacity_cycleGraph_19_ge :
    (9.357192717365020 : ℝ) ≤ shannonCapacity (cycleGraph 19) :=
  Decimal.cycleGraph_19

theorem shannonCapacity_cycleGraph_21_ge :
    (10.342510607602256 : ℝ) ≤ shannonCapacity (cycleGraph 21) :=
  Decimal.cycleGraph_21

theorem shannonCapacity_cycleGraph_23_ge :
    (11.328288402745310 : ℝ) ≤ shannonCapacity (cycleGraph 23) :=
  Decimal.cycleGraph_23

end ShannonBounds
