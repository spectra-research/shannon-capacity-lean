/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
import ShannonBounds.CapCertC7
import ShannonBounds.CapCertC11
import ShannonBounds.CapCertC13
import ShannonBounds.CapCertC15
import ShannonBounds.CapCertC19
import ShannonBounds.CosetC21
import ShannonBounds.CapCertC23

/-!
# Lower bounds on the Shannon capacity of the odd cycles

Shannon capacity lower bounds for `C7`, `C11`, `C13`, `C15`, `C19`, `C21` and `C23`.
Each is stated as a truncation of the exact value proved in the corresponding `Cap*`
file, which has the form `N ^ (1/p)` for the size `N` of an explicit independent set in
`Cₙ^⊠p`, that file having already proved `N ≤ α(Cₙ^⊠p)`.
`Decimal.lean` bridges the two.
-/

namespace ShannonBounds

open SimpleGraph

theorem shannonCapacity_cycleGraph_7_ge :
    (3.258827985920007 : ℝ) ≤ shannonCapacity (cycleGraph 7) :=
  CapCertC7.shannonCapacity_cycleGraph_7_ge

theorem shannonCapacity_cycleGraph_11_ge :
    (5.295492315784620 : ℝ) ≤ shannonCapacity (cycleGraph 11) :=
  CapCertC11.shannonCapacity_cycleGraph_11_ge

theorem shannonCapacity_cycleGraph_13_ge :
    (6.302926729310108 : ℝ) ≤ shannonCapacity (cycleGraph 13) :=
  CapCertC13.shannonCapacity_cycleGraph_13_ge

theorem shannonCapacity_cycleGraph_15_ge :
    (7.301628695930103 : ℝ) ≤ shannonCapacity (cycleGraph 15) :=
  CapCertC15.shannonCapacity_cycleGraph_15_ge

theorem shannonCapacity_cycleGraph_19_ge :
    (9.357200030000796 : ℝ) ≤ shannonCapacity (cycleGraph 19) :=
  CapCertC19.shannonCapacity_cycleGraph_19_ge

theorem shannonCapacity_cycleGraph_21_ge :
    (10.347918137743866 : ℝ) ≤ shannonCapacity (cycleGraph 21) :=
  CosetC21.shannonCapacity_cycleGraph_21_ge_coset

theorem shannonCapacity_cycleGraph_23_ge :
    (11.334557922754518 : ℝ) ≤ shannonCapacity (cycleGraph 23) :=
  CapCertC23.shannonCapacity_cycleGraph_23_ge

end ShannonBounds
