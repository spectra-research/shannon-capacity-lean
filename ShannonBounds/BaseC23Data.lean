/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# Base data for `C23^(box 4)`

Words of `C23^4` are encoded as their base-23 code in `Fin 279841`; coordinate `k` is
`(n / 23^k) % 23`.  Conflict in `C23` is `sconf` and conflict in the strong 4th power
is `wconf` (conflict in *every* coordinate), so `G4` is `C23^(box 4)` by definition;
`CycleC23.lean` proves this for an explicitly constructed 23-cycle.

## What this file provides

This is the graph-encoding layer only; it carries no code of its own.

* `Code`, `sconf`, `wconf`, `G4`, `decG4`, `conflict_G4` -- the graph;
* `nb` and `mem_nb` -- the 81 closed cyclic neighbours, and the fact that a conflicting
  word is always one of them;
* `ssorted` and `ssorted_nodup` -- strict sortedness gives `Nodup` in linear time;
* `toCode`, `mem_map_toCode` and `nodup_map_toCode` -- raw `Nat` data lifted to `Code`.

The code used for the `C23` bound is the expanded coset code in `BaseC23CosetData.lean`;
`CosetC23.lean` proves it independent -- a list of words is independent as soon as every
word is in the membership set and no closed cyclic neighbour of a word other than itself
is -- and `CosetC23Port.lean` builds the port system on it.
-/
import ShannonBounds.Lift

set_option maxRecDepth 4000000
set_option maxHeartbeats 0

namespace ShannonBounds
namespace BaseC23

/-- Words of `C23^4`, encoded in base 23. -/
abbrev Code := Fin 279841

/-! ### The coordinate conflict test -/

/-- **Reference spec** for conflict in `C23`: `(a - b) mod 23` is `0`, `1` or `22`. -/
def sconfSpec (a b : Nat) : Bool :=
  ((a + 23 - b) % 23 == 0) || ((a + 23 - b) % 23 == 1) || ((a + 23 - b) % 23 == 22)

/-- Equivalently: `{0,1,22}` shifted up by one mod 23 is `{x | x <= 2}`. -/
def sconf (a b : Nat) : Bool := (a + 24 - b) % 23 <= 2

theorem sconf_eq_spec : ∀ a < 23, ∀ b < 23, sconf a b = sconfSpec a b := by native_decide
theorem sconf_symm : ∀ a < 23, ∀ b < 23, sconf a b = sconf b a := by native_decide
theorem sconf_refl : ∀ a < 23, sconf a a = true := by native_decide

/-- The three admissible cyclic offsets, as residues mod 23. -/
def ds : List Nat := [22, 0, 1]

/-- `sconf` really does mean "differs by one of the three offsets". -/
theorem sconf_cases : ∀ a < 23, ∀ b < 23,
    sconf a b = true → ds.any (fun i => b == (a + i) % 23) = true := by native_decide

/-! ### Conflict in `C23^(box 4)` -/

/-- Conflict on raw codes: conflict in every one of the four coordinates. -/
def wconfN (u v : Nat) : Bool :=
  sconf (u / 1 % 23) (v / 1 % 23) && sconf (u / 23 % 23) (v / 23 % 23) &&
    sconf (u / 529 % 23) (v / 529 % 23) && sconf (u / 12167 % 23) (v / 12167 % 23)

/-- Coordinate `k` of a code, as a `Nat`, for `m = 23^k`. -/
def dgt (m : Nat) (u : Code) : Nat := u.val / m % 23

lemma dgt_lt (m : Nat) (u : Code) : dgt m u < 23 := Nat.mod_lt _ (by decide)

def wconf (u v : Code) : Bool := wconfN u.val v.val

lemma wconf_eq (u v : Code) :
    wconf u v = (sconf (dgt 1 u) (dgt 1 v) && sconf (dgt 23 u) (dgt 23 v) &&
      sconf (dgt 529 u) (dgt 529 v) && sconf (dgt 12167 u) (dgt 12167 v)) := rfl

lemma wconf_symm (u v : Code) : wconf u v = wconf v u := by
  rw [wconf_eq, wconf_eq,
    sconf_symm (dgt 1 u) (dgt_lt 1 u) (dgt 1 v) (dgt_lt 1 v),
    sconf_symm (dgt 23 u) (dgt_lt 23 u) (dgt 23 v) (dgt_lt 23 v),
    sconf_symm (dgt 529 u) (dgt_lt 529 u) (dgt 529 v) (dgt_lt 529 v),
    sconf_symm (dgt 12167 u) (dgt_lt 12167 u) (dgt 12167 v) (dgt_lt 12167 v)]

lemma wconf_refl (u : Code) : wconf u u = true := by
  rw [wconf_eq, sconf_refl (dgt 1 u) (dgt_lt 1 u), sconf_refl (dgt 23 u) (dgt_lt 23 u),
    sconf_refl (dgt 529 u) (dgt_lt 529 u), sconf_refl (dgt 12167 u) (dgt_lt 12167 u)]
  rfl

/-- `C23^(box 4)`. -/
def G4 : SimpleGraph Code where
  Adj u v := u ≠ v ∧ wconf u v = true
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, by rw [wconf_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance decG4 : DecidableRel G4.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ wconf u v = true))

lemma conflict_G4 (u v : Code) : conflict G4 u v ↔ wconf u v = true := by
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · exact wconf_refl u
    · exact h
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr ⟨huv, h⟩

/-! ### Digit reconstruction and the 81 neighbours -/

/-- A code below `279841` is recovered from its four base-23 digits. -/
theorem recon (v : Nat) (h : v < 279841) :
    ((v / 12167 % 23 * 23 + v / 529 % 23) * 23 + v / 23 % 23) * 23 + v / 1 % 23 = v := by
  omega

/-- The 81 closed cyclic neighbours of `u` in `Z_23^4`. -/
def nb (u : Nat) : List Nat :=
  ds.flatMap fun i => ds.flatMap fun j => ds.flatMap fun k => ds.map fun m =>
    ((((u / 12167 % 23 + i) % 23) * 23 + (u / 529 % 23 + j) % 23) * 23
      + (u / 23 % 23 + k) % 23) * 23 + (u / 1 % 23 + m) % 23

private lemma pick {a b : Nat} (ha : a < 23) (hb : b < 23) (h : sconf a b = true) :
    ∃ i ∈ ds, b = (a + i) % 23 := by
  obtain ⟨i, hi, he⟩ := List.any_eq_true.mp (sconf_cases a ha b hb h)
  exact ⟨i, hi, by simpa using he⟩

/-- **Conflict implies neighbour.**  This is the bridge that makes the 81-neighbour
certificate a proof of independence. -/
theorem mem_nb (u v : Nat) (hv : v < 279841) (h : wconfN u v = true) : v ∈ nb u := by
  simp only [wconfN, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  obtain ⟨i0, hi0, e0⟩ := pick (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h0
  obtain ⟨i1, hi1, e1⟩ := pick (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h1
  obtain ⟨i2, hi2, e2⟩ := pick (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h2
  obtain ⟨i3, hi3, e3⟩ := pick (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h3
  refine List.mem_flatMap.mpr ⟨i3, hi3, ?_⟩
  refine List.mem_flatMap.mpr ⟨i2, hi2, ?_⟩
  refine List.mem_flatMap.mpr ⟨i1, hi1, ?_⟩
  refine List.mem_map.mpr ⟨i0, hi0, ?_⟩
  rw [← e3, ← e2, ← e1, ← e0]
  exact recon v hv

/-! ### Strict sortedness gives `Nodup` in linear time -/

def ssorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => (a < b) && ssorted (b :: t)

theorem ssorted_pairwise : ∀ {l : List Nat}, ssorted l = true → l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a t ih =>
      cases t with
      | nil => intro _; simp
      | cons b t' =>
          intro h
          simp only [ssorted, Bool.and_eq_true, decide_eq_true_eq] at h
          have hp := ih h.2
          refine List.Pairwise.cons ?_ hp
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact h.1
          · exact lt_trans h.1 (List.rel_of_pairwise_cons hp hc')

theorem ssorted_nodup {l : List Nat} (h : ssorted l = true) : l.Nodup :=
  (ssorted_pairwise h).imp Nat.ne_of_lt

/-! ### Raw `Nat` data lifted to `Code` -/

def toCode (u : Nat) : Code := ⟨u % 279841, Nat.mod_lt _ (by decide)⟩

theorem toCode_val {u : Nat} (h : u < 279841) : (toCode u).val = u := Nat.mod_eq_of_lt h

theorem mem_map_toCode {raw : List Nat} (hb : ∀ u ∈ raw, u < 279841) (x : Code) :
    x ∈ raw.map toCode ↔ x.val ∈ raw := by
  constructor
  · intro hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rwa [toCode_val (hb u hu)]
  · intro hx
    exact List.mem_map.mpr ⟨x.val, hx, by apply Fin.ext; exact toCode_val x.isLt⟩

theorem nodup_map_toCode {raw : List Nat} (hb : ∀ u ∈ raw, u < 279841)
    (hn : raw.Nodup) : (raw.map toCode).Nodup := by
  refine List.Nodup.map_on ?_ hn
  intro a ha b hb' hab
  have := congrArg Fin.val hab
  rwa [toCode_val (hb a ha), toCode_val (hb b hb')] at this

end BaseC23
end ShannonBounds
