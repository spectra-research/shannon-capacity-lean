/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
import ShannonBounds.C7
import ShannonBounds.C11
import ShannonBounds.C13
import ShannonBounds.C15
import ShannonBounds.C19
import ShannonBounds.C21
import ShannonBounds.C23

/-!
# From a root to the value stated in `Main.lean`

The `CapC*` files prove each bound in the form `N ^ (1/p) ≤ Θ(Cₙ)`, where `N` is the size
of an explicit independent set in `Cₙ^⊠p` and that file has already proved `N ≤ α(Cₙ^⊠p)`.  `decimal_le` converts that to the truncated value
`Main.lean` states: comparing `a / b` against `N ^ (1/p)` is the integer inequality
`a ^ p ≤ N * b ^ p`, which the kernel evaluates directly.
-/

namespace ShannonBounds
namespace Decimal

open SimpleGraph

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

/-- Comparing a decimal `a / b` against a bound of the form `N ^ (1/p)` comes
down to the integer inequality `a ^ p ≤ N * b ^ p`. -/
theorem decimal_le {a b N p : ℕ} {c : ℝ} (hb : 0 < b) (hp : 0 < p)
    (hpow : a ^ p ≤ N * b ^ p)
    (hcap : ((N : ℕ) : ℝ) ^ ((1 : ℝ) / (p : ℕ)) ≤ c) :
    ((a : ℕ) : ℝ) / ((b : ℕ) : ℝ) ≤ c := by
  refine le_trans ?_ hcap
  have hb' : (0 : ℝ) < (b : ℕ) := by exact_mod_cast hb
  rw [show ((1 : ℝ) / (p : ℕ)) = ((p : ℕ) : ℝ)⁻¹ by norm_num,
      Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hp),
      Real.rpow_natCast, div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast hpow

theorem cycleGraph_7 : (3.258805369885465 : ℝ) ≤ shannonCapacity (cycleGraph 7) :=
  le_trans (by norm_num) (decimal_le (a := 3258805369885465) (b := 1000000000000000)
    (by norm_num) (by norm_num) (by decide) CapC7.shannonCapacity_cycleGraph_ge)

theorem cycleGraph_11 : (5.294502522149606 : ℝ) ≤ shannonCapacity (cycleGraph 11) :=
  le_trans (by norm_num) (decimal_le (a := 5294502522149606) (b := 1000000000000000)
    (by norm_num) (by norm_num) (by decide) CapC11.shannonCapacity_cycleGraph_ge)

theorem cycleGraph_13 : (6.302455083464942 : ℝ) ≤ shannonCapacity (cycleGraph 13) :=
  le_trans (by norm_num) (decimal_le (a := 6302455083464942) (b := 1000000000000000)
    (by norm_num) (by norm_num) (by decide) CapC13.shannonCapacity_cycleGraph_ge)

theorem cycleGraph_15 : (7.301600548493336 : ℝ) ≤ shannonCapacity (cycleGraph 15) :=
  le_trans (by norm_num) (decimal_le (a := 7301600548493336) (b := 1000000000000000)
    (by norm_num) (by norm_num) (by decide) CapC15.shannonCapacity_cycleGraph_ge)

theorem cycleGraph_19 : (9.357192717365020 : ℝ) ≤ shannonCapacity (cycleGraph 19) :=
  le_trans (by norm_num) (decimal_le (a := 9357192717365020) (b := 1000000000000000)
    (by norm_num) (by norm_num) (by decide) CapC19.shannonCapacity_cycleGraph_ge)

theorem cycleGraph_21 : (10.342510607602256 : ℝ) ≤ shannonCapacity (cycleGraph 21) :=
  le_trans (by norm_num) (decimal_le (a := 10342510607602256) (b := 1000000000000000)
    (by norm_num) (by norm_num) (by decide) CapC21.shannonCapacity_cycleGraph_ge)

theorem cycleGraph_23 : (11.328288402745310 : ℝ) ≤ shannonCapacity (cycleGraph 23) :=
  le_trans (by norm_num) (decimal_le (a := 11328288402745310) (b := 1000000000000000)
    (by norm_num) (by norm_num) (by decide) CapC23.shannonCapacity_cycleGraph_ge)

end Decimal
end ShannonBounds
