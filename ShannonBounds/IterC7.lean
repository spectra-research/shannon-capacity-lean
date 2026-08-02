/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# The lift trees over the base system: balanced (power 160) and optimal (power 200)

`Q0` is the Polak--Schrijver rich port system on `C7^(box 5)`; `Q(k+1)` is
`liftRPS Qk Qk`.  So `Qk` lives on the `2^k`-fold strong product of `C7^(box 5)`,
i.e. on `C7^(box (5 * 2^k))` up to the canonical reassociation of coordinates.

Every parameter below is obtained from `liftRPS_N/d/L/eta` and numeral arithmetic;
no `Finset` is ever evaluated at these sizes.

| power | N | d | L | eta |
|---|---|---|---|---|
| 5 | 367 | 8 | 367 | 322 |
| 10 | 134753 | 5152 | 134689 | 105709 |
| 20 | 18184254657 | 1089225536 | 18141126721 | 12014233081 |
| 40 | 331759577600488327553 | 26172418934562312832 | 329100478707380211841 | 181880622200467202161 |
| 80 | 110610222742102959245408207045623653995265 | 9520511680618964706480057801088536859904 | 108307125085426816189615484100218036609281 | 54754246881945139715665158969095016772321 |
| 160 | 12281408181434450060325226149378858328219692008676716431035966019691146672962938369 | 1042576894006106460264083636809933868772605856961726939976450382983513029283834368 | 11730433344270290726099156801050005014506482211414662803032726275827186755455336961 | 5865938315485941887113686343994127002660574266004948765665192871544925965733768641 |
-/
import ShannonBounds.BaseC7

set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 4000000

namespace ShannonBounds
namespace IterC7

open BaseC7

abbrev G10 := strongProd G5 G5
abbrev G20 := strongProd G10 G10
abbrev G40 := strongProd G20 G20
abbrev G80 := strongProd G40 G40
abbrev G160 := strongProd G80 G80

abbrev Q1 : RichPortSystem G10 := liftRPS base base
abbrev Q2 : RichPortSystem G20 := liftRPS Q1 Q1
abbrev Q3 : RichPortSystem G40 := liftRPS Q2 Q2
abbrev Q4 : RichPortSystem G80 := liftRPS Q3 Q3
abbrev Q5 : RichPortSystem G160 := liftRPS Q4 Q4

theorem N1 : Q1.N = 134753 := by
  rw [liftRPS_N, base_N, base_d, base_L]

theorem d1 : Q1.d = 5152 := by
  rw [liftRPS_d, base_eta, base_d]

theorem L1 : Q1.L = 134689 := by
  rw [liftRPS_L, base_L]

theorem eta1 : Q1.eta = 105709 := by
  rw [liftRPS_eta, base_eta, base_L]

theorem N2 : Q2.N = 18184254657 := by
  rw [liftRPS_N, N1, d1, L1]

theorem d2 : Q2.d = 1089225536 := by
  rw [liftRPS_d, eta1, d1]

theorem L2 : Q2.L = 18141126721 := by
  rw [liftRPS_L, L1]

theorem eta2 : Q2.eta = 12014233081 := by
  rw [liftRPS_eta, eta1, L1]

theorem N3 : Q3.N = 331759577600488327553 := by
  rw [liftRPS_N, N2, d2, L2]

theorem d3 : Q3.d = 26172418934562312832 := by
  rw [liftRPS_d, eta2, d2]

theorem L3 : Q3.L = 329100478707380211841 := by
  rw [liftRPS_L, L2]

theorem eta3 : Q3.eta = 181880622200467202161 := by
  rw [liftRPS_eta, eta2, L2]

theorem N4 : Q4.N = 110610222742102959245408207045623653995265 := by
  rw [liftRPS_N, N3, d3, L3]

theorem d4 : Q4.d = 9520511680618964706480057801088536859904 := by
  rw [liftRPS_d, eta3, d3]

theorem L4 : Q4.L = 108307125085426816189615484100218036609281 := by
  rw [liftRPS_L, L3]

theorem eta4 : Q4.eta = 54754246881945139715665158969095016772321 := by
  rw [liftRPS_eta, eta3, L3]

theorem N5 : Q5.N = 12281408181434450060325226149378858328219692008676716431035966019691146672962938369 := by
  rw [liftRPS_N, N4, d4, L4]

theorem d5 : Q5.d = 1042576894006106460264083636809933868772605856961726939976450382983513029283834368 := by
  rw [liftRPS_d, eta4, d4]

theorem L5 : Q5.L = 11730433344270290726099156801050005014506482211414662803032726275827186755455336961 := by
  rw [liftRPS_L, L4]

theorem eta5 : Q5.eta = 5865938315485941887113686343994127002660574266004948765665192871544925965733768641 := by
  rw [liftRPS_eta, eta4, L4]

/-- `C7^(box 160)`, presented as the five-fold doubling of `C7^(box 5)`, has an
independent set of the stated size. -/
theorem alpha_G160_ge :
    (12281408181434450060325226149378858328219692008676716431035966019691146672962938369 : ℕ) ≤ G160.indepNum :=
  le_trans (le_of_eq N5.symm) (SimpleGraph.IsIndepSet.card_le_indepNum Q5.hI)


/-! ### The optimal tree: a five-leaf seed at power 25, then three self-lifts

The balanced tree above is convenient but not optimal.  In the coordinates
`(a, d, b, eta) = (N - d, d, L - eta, eta)` the lift is bilinear with nonnegative
coefficients, so componentwise dominance is preserved and a Pareto search over
*all* lift trees is exhaustive rather than heuristic.  That search puts the maximum
of `N ^ (1 / P)` at `P = 200`, on a 40-leaf tree which factors as

    40 = 5 * 2 ^ 3 :   a five-leaf seed   U = (B * B) * (B * (B * B))   at power 25,
                       followed by three self-lifts.

`Q1 = liftRPS base base` is exactly the `B * B` sub-tree, so beyond the balanced
chain only four further lift nodes are needed.

| power | N | d | L | eta |
|---|---|---|---|---|
| 15 | 49495055 | 2504616 | 49430863 | 35342398 |
| 25 | 6682019915439 | 446844487240 | 6657793506607 | 4144293265882 |
| 50 | 44827409271635795938772961 | 3703709198730454552691360 | 44326214376618333352652449 | 23492850133759526493763549 |
| 100 | 2019501523549433665370042929896589009706259921004481 | 174021370289602295861954435875267744430906830473280 | 1964813280961925822867388861325816065858783785697601 | 985943073082912908643895159527435003434932864285401 |
| 200 | 4089635995108338053456272492117641008738901835089431264388780413340766441486608118807897325023935704961 | 343150329210860011013795573580080483722302389870455561965851811807538906160613151286142772395649170560 | 3860491229044367663214847916013186797674708668270770249465092388920759776866022866097233079886217155201 | 1930270627233280101262247814625234076736757725249457713407175947503353429712573890112679985160690570801 |

The rate rises from `3.258800700819712` (balanced, power 160) to
`3.258805369885465` (power 200).
-/

abbrev G15 := strongProd G5 G10
abbrev G25 := strongProd G10 G15
abbrev G50 := strongProd G25 G25
abbrev G100 := strongProd G50 G50
abbrev G200 := strongProd G100 G100

/-- `B * (B * B)` at power 15. -/
abbrev R15 : RichPortSystem G15 := liftRPS base Q1
/-- The seed `(B * B) * (B * (B * B))` at power 25. -/
abbrev U25 : RichPortSystem G25 := liftRPS Q1 R15
abbrev V50 : RichPortSystem G50 := liftRPS U25 U25
abbrev V100 : RichPortSystem G100 := liftRPS V50 V50
abbrev V200 : RichPortSystem G200 := liftRPS V100 V100

theorem R15N : R15.N = 49495055 := by
  rw [liftRPS_N, base_N, base_d, base_L, N1, d1, L1]

theorem R15d : R15.d = 2504616 := by
  rw [liftRPS_d, base_eta, d1, base_d, eta1]

theorem R15L : R15.L = 49430863 := by
  rw [liftRPS_L, base_L, L1]

theorem R15eta : R15.eta = 35342398 := by
  rw [liftRPS_eta, base_eta, eta1, base_L, L1]

theorem U25N : U25.N = 6682019915439 := by
  rw [liftRPS_N, N1, d1, L1, R15N, R15d, R15L]

theorem U25d : U25.d = 446844487240 := by
  rw [liftRPS_d, eta1, R15d, d1, R15eta]

theorem U25L : U25.L = 6657793506607 := by
  rw [liftRPS_L, L1, R15L]

theorem U25eta : U25.eta = 4144293265882 := by
  rw [liftRPS_eta, eta1, R15eta, L1, R15L]

theorem V50N : V50.N = 44827409271635795938772961 := by
  rw [liftRPS_N, U25N, U25d, U25L]

theorem V50d : V50.d = 3703709198730454552691360 := by
  rw [liftRPS_d, U25eta, U25d]

theorem V50L : V50.L = 44326214376618333352652449 := by
  rw [liftRPS_L, U25L]

theorem V50eta : V50.eta = 23492850133759526493763549 := by
  rw [liftRPS_eta, U25eta, U25L]

theorem V100N : V100.N = 2019501523549433665370042929896589009706259921004481 := by
  rw [liftRPS_N, V50N, V50d, V50L]

theorem V100d : V100.d = 174021370289602295861954435875267744430906830473280 := by
  rw [liftRPS_d, V50eta, V50d]

theorem V100L : V100.L = 1964813280961925822867388861325816065858783785697601 := by
  rw [liftRPS_L, V50L]

theorem V100eta : V100.eta = 985943073082912908643895159527435003434932864285401 := by
  rw [liftRPS_eta, V50eta, V50L]

theorem V200N : V200.N = 4089635995108338053456272492117641008738901835089431264388780413340766441486608118807897325023935704961 := by
  rw [liftRPS_N, V100N, V100d, V100L]

theorem V200d : V200.d = 343150329210860011013795573580080483722302389870455561965851811807538906160613151286142772395649170560 := by
  rw [liftRPS_d, V100eta, V100d]

theorem V200L : V200.L = 3860491229044367663214847916013186797674708668270770249465092388920759776866022866097233079886217155201 := by
  rw [liftRPS_L, V100L]

theorem V200eta : V200.eta = 1930270627233280101262247814625234076736757725249457713407175947503353429712573890112679985160690570801 := by
  rw [liftRPS_eta, V100eta, V100L]

/-- `C7^(box 200)`, presented as the 40-leaf lift tree over `C7^(box 5)`, has an
independent set of the stated size. -/
theorem alpha_G200_ge :
    (4089635995108338053456272492117641008738901835089431264388780413340766441486608118807897325023935704961 : ℕ) ≤ G200.indepNum :=
  le_trans (le_of_eq V200N.symm) (SimpleGraph.IsIndepSet.card_le_indepNum V200.hI)

end IterC7
end ShannonBounds
