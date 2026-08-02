/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# The base `RichPortSystem` on `C21^(box 4)`

Every finite certificate is a fold over a literal `List`; no `decide` is applied to
a `Finset` quantifier or a bounded existential over `Code = Fin 194481`.

Privacy is checked in the *neighbour* direction (`10 * 81` mask lookups) rather
than by scanning `Iraw` for each alternative (`10 * 11441` conflict tests).
-/
import ShannonBounds.BaseC21Data

namespace ShannonBounds
namespace BaseC21

set_option maxRecDepth 4000000
set_option maxHeartbeats 0

/-! ### The lists as `Code` data -/

def Ilist : List Code := Iraw.map toCode
def Xlist : List Code := Xraw.map toCode

lemma Ibound : ∀ u ∈ Iraw, u < 194481 := by
  intro u hu; simpa using List.all_eq_true.mp IboundCheck u hu

lemma Xbound : ∀ u ∈ Xraw, u < 194481 := by
  intro u hu; simpa using List.all_eq_true.mp XboundCheck u hu

def Iset : Finset Code :=
  ⟨(Ilist : Multiset Code), nodup_map_toCode Ibound (ssorted_nodup IsortCheck)⟩
def Xset : Finset Code :=
  ⟨(Xlist : Multiset Code), nodup_map_toCode Xbound (ssorted_nodup XsortCheck)⟩

lemma mem_Iset (x : Code) : x ∈ Iset ↔ x.val ∈ Iraw := by
  rw [Iset, Finset.mem_mk, Multiset.mem_coe]
  exact mem_map_toCode Ibound x

lemma mem_Xset (x : Code) : x ∈ Xset ↔ x.val ∈ Xraw := by
  rw [Xset, Finset.mem_mk, Multiset.mem_coe]
  exact mem_map_toCode Xbound x

/-! ### Independence -/

lemma Isub : ∀ u ∈ Iraw, memb maskI u = true := by
  intro u hu; exact List.all_eq_true.mp IsubCheck u hu

lemma Xsub : ∀ u ∈ Xraw, memb maskX u = true := by
  intro u hu; exact List.all_eq_true.mp XsubCheck u hu

lemma Inbr : ∀ u ∈ Iraw, ∀ w ∈ nb u, w = u ∨ memb maskI w = false := by
  intro u hu w hw
  have h := List.all_eq_true.mp (List.all_eq_true.mp InbrCheck u hu) w hw
  rcases Bool.or_eq_true_iff.mp h with h1 | h1
  · exact Or.inl (by simpa using h1)
  · exact Or.inr (by simpa using h1)

lemma Xnbr : ∀ u ∈ Xraw, ∀ w ∈ nb u, w = u ∨ memb maskX w = false := by
  intro u hu w hw
  have h := List.all_eq_true.mp (List.all_eq_true.mp XnbrCheck u hu) w hw
  rcases Bool.or_eq_true_iff.mp h with h1 | h1
  · exact Or.inl (by simpa using h1)
  · exact Or.inr (by simpa using h1)

theorem isIndepSet_I : G4.IsIndepSet (Iset : Set Code) :=
  indep_of_mask Ibound Isub Inbr _

theorem isIndepSet_X : G4.IsIndepSet (Xset : Set Code) :=
  indep_of_mask Xbound Xsub Xnbr _

/-! ### Ports -/

def portsList : List Code := portsRaw.map toCode

lemma portsBoundCheck : portsRaw.all (fun u => u < 194481) = true := by native_decide

lemma portsBound : ∀ u ∈ portsRaw, u < 194481 := by
  intro u hu; simpa using List.all_eq_true.mp portsBoundCheck u hu

theorem portsNodupCheck : portsRaw.Nodup := by native_decide

def portsSet : Finset Code :=
  ⟨(portsList : Multiset Code), nodup_map_toCode portsBound portsNodupCheck⟩

lemma mem_portsSet (r : Code) : r ∈ portsSet ↔ r.val ∈ portsRaw := by
  rw [portsSet, Finset.mem_mk, Multiset.mem_coe]
  exact mem_map_toCode portsBound r

def bsideN (r : Nat) : Bool :=
  match pairsRaw.find? (fun p => p.1 == r) with
  | some p => p.2.2
  | none => false

def bepN (c : Bool) (r : Nat) : Nat :=
  match pairsRaw.find? (fun p => p.1 == r) with
  | some p => if c == p.2.2 then r else p.2.1
  | none => r

def bside (r : Code) : Bool := bsideN r.val
def bep (c : Bool) (r : Code) : Code := toCode (bepN c r.val)

theorem bepBoundCheck :
    portsRaw.all (fun r => (bepN false r < 194481) && (bepN true r < 194481)) = true := by
  native_decide

lemma bep_val {c : Bool} {r : Code} (hr : r ∈ portsSet) : (bep c r).val = bepN c r.val := by
  have h := List.all_eq_true.mp bepBoundCheck r.val ((mem_portsSet r).mp hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases c
  · exact toCode_val h.1
  · exact toCode_val h.2

/-! ### Raw certificates for the structure fields -/

theorem portsCheck : portsRaw.all (fun r => Iraw.contains r) = true := by native_decide

theorem h_ports : portsSet ⊆ Iset := by
  intro r hr
  rw [mem_Iset]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp portsCheck r.val ((mem_portsSet r).mp hr))

theorem epParentCheck : portsRaw.all (fun r => bepN (bsideN r) r == r) = true := by
  native_decide

theorem h_ep_parent : ∀ r ∈ portsSet, bep (bside r) r = r := by
  intro r hr
  apply Fin.val_injective
  rw [bep_val hr]
  have h := List.all_eq_true.mp epParentCheck r.val ((mem_portsSet r).mp hr)
  show bepN (bsideN r.val) r.val = r.val
  simpa using h

theorem altNotCheck : portsRaw.all (fun r => !(Iraw.contains (bepN (!bsideN r) r))) = true := by
  native_decide

theorem h_alt_not : ∀ r ∈ portsSet, bep (!bside r) r ∉ Iset := by
  intro r hr
  rw [mem_Iset, bep_val hr, ← List.contains_iff_mem]
  have h := List.all_eq_true.mp altNotCheck r.val ((mem_portsSet r).mp hr)
  show ¬ (Iraw.contains (bepN (!bsideN r.val) r.val) = true)
  simpa using h

theorem altInjCheck :
    portsRaw.all (fun r => portsRaw.all (fun s =>
      !(bepN (!bsideN r) r == bepN (!bsideN s) s) || (r == s))) = true := by
  native_decide

theorem h_alt_inj : ∀ r ∈ portsSet, ∀ s ∈ portsSet,
    bep (!bside r) r = bep (!bside s) s → r = s := by
  intro r hr s hs hrs
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp altInjCheck r.val ((mem_portsSet r).mp hr))
    s.val ((mem_portsSet s).mp hs)
  have hv : bepN (!bsideN r.val) r.val = bepN (!bsideN s.val) s.val := by
    have h2 := congrArg Fin.val hrs
    rwa [bep_val hr, bep_val hs] at h2
  apply Fin.val_injective
  simpa [hv] using h

theorem pFalseCheck :
    portsRaw.all (fun r => portsRaw.all (fun s =>
      (r == s) || !(wconfN (bepN false r) (bepN false s)))) = true := by native_decide

theorem pTrueCheck :
    portsRaw.all (fun r => portsRaw.all (fun s =>
      (r == s) || !(wconfN (bepN true r) (bepN true s)))) = true := by native_decide

theorem h_P_indep : ∀ c : Bool, ∀ r ∈ portsSet, ∀ s ∈ portsSet, r ≠ s →
    ¬ conflict G4 (bep c r) (bep c s) := by
  intro c r hr s hs hrs hc
  have hw : wconfN (bepN c r.val) (bepN c s.val) = true := by
    have h2 : wconfN (bep c r).val (bep c s).val = true := (conflict_G4 _ _).mp hc
    rwa [bep_val hr, bep_val hs] at h2
  have hne : (r.val == s.val) = false := by
    simpa using fun h => hrs (Fin.ext h)
  cases c with
  | false =>
      have h := List.all_eq_true.mp
        (List.all_eq_true.mp pFalseCheck r.val ((mem_portsSet r).mp hr))
        s.val ((mem_portsSet s).mp hs)
      rw [hw, hne] at h
      simp at h
  | true =>
      have h := List.all_eq_true.mp
        (List.all_eq_true.mp pTrueCheck r.val ((mem_portsSet r).mp hr))
        s.val ((mem_portsSet s).mp hs)
      rw [hw, hne] at h
      simp at h

/-- **Privacy, in the neighbour direction.**  For each port the alternative has 81
neighbours; the only one the mask accepts is the parent itself.  `10 * 81` lookups. -/
theorem privCheck :
    portsRaw.all (fun r => (nb (bepN (!bsideN r) r)).all
      (fun w => !(memb maskI w) || (w == r))) = true := by native_decide

theorem h_private : ∀ r ∈ portsSet, ∀ w ∈ Iset,
    conflict G4 (bep (!bside r) r) w → w = r := by
  intro r hr w hw hc
  have hwr : w.val ∈ Iraw := (mem_Iset w).mp hw
  have hconf : wconfN (bepN (!bsideN r.val) r.val) w.val = true := by
    have h2 : wconfN (bep (!bside r) r).val w.val = true := (conflict_G4 _ _).mp hc
    rwa [bep_val hr] at h2
  have hmem : w.val ∈ nb (bepN (!bsideN r.val) r.val) := mem_nb _ _ w.isLt hconf
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp privCheck r.val ((mem_portsSet r).mp hr)) w.val hmem
  rw [Isub w.val hwr] at h
  apply Fin.val_injective
  simpa using h

/-- **The pairs are edges**: each parent conflicts with its own alternative.  This is
the port-indexed form of the data-layer `pairConflict` (`portsRaw` is exactly the list of
first components of `pairsRaw`).  With `h_private` it makes `N[alt r] ∩ I = {r}` an
equality rather than just an inclusion. -/
theorem epConflictCheck :
    portsRaw.all (fun r => wconfN r (bepN (!bsideN r) r)) = true := by native_decide

theorem h_ep_conflict : ∀ r ∈ portsSet, conflict G4 r (bep (!bside r) r) := by
  intro r hr
  have h : wconfN r.val (bepN (!bsideN r.val) r.val) = true :=
    List.all_eq_true.mp epConflictCheck r.val ((mem_portsSet r).mp hr)
  rw [conflict_G4]
  show wconfN r.val (bep (!bside r) r).val = true
  rw [bep_val hr]
  exact h

/-! ### Footprints and separation -/

def fpBN (c : Bool) (x : Nat) : Bool := portsRaw.any fun r => wconfN x (bepN c r)

def fpB (c : Bool) (x : Code) : Bool := fpBN c x.val

lemma fpB_iff (c : Bool) (x : Code) :
    (∃ r ∈ portsSet, conflict G4 x (bep c r)) ↔ fpB c x = true := by
  rw [fpB, fpBN, List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hc⟩
    refine ⟨r.val, (mem_portsSet r).mp hr, ?_⟩
    have h2 : wconfN x.val (bep c r).val = true := (conflict_G4 _ _).mp hc
    rwa [bep_val hr] at h2
  · rintro ⟨rv, hrv, hc⟩
    have hb := portsBound rv hrv
    have hmem : (toCode rv) ∈ portsSet := (mem_portsSet _).mpr (by rwa [toCode_val hb])
    refine ⟨toCode rv, hmem, ?_⟩
    rw [conflict_G4]
    show wconfN x.val (bep c (toCode rv)).val = true
    rw [bep_val hmem, toCode_val hb]
    exact hc

theorem sepCheck :
    (Xraw.filter (fpBN false)).all (fun x => !(fpBN true x)) = true := by native_decide

theorem h_sep : ∀ x ∈ Xset, ¬ ((∃ r ∈ portsSet, conflict G4 x (bep false r)) ∧
    (∃ r ∈ portsSet, conflict G4 x (bep true r))) := by
  intro x hx hcon
  obtain ⟨h0, h1⟩ := hcon
  rw [fpB_iff] at h0 h1
  have h0' : fpBN false x.val = true := h0
  have h1' : fpBN true x.val = true := h1
  have hmem : x.val ∈ Xraw.filter (fpBN false) :=
    List.mem_filter.mpr ⟨(mem_Xset x).mp hx, h0'⟩
  have h := List.all_eq_true.mp sepCheck x.val hmem
  rw [h1'] at h
  simp at h

/-! ### The assembled system -/

/-- **The base system on `C21^(box 4)`.** -/
def base : RichPortSystem G4 where
  I := Iset
  hI := isIndepSet_I
  ports := portsSet
  hports := h_ports
  ep := bep
  side := bside
  hep_parent := h_ep_parent
  halt_not := h_alt_not
  hprivate := h_private
  hep_conflict := h_ep_conflict
  halt_inj := h_alt_inj
  hP_indep := h_P_indep
  X := Xset
  hX := isIndepSet_X
  hsep := h_sep

/-! ### The four parameters -/

theorem portsLenCheck : portsRaw.length = 10 := by native_decide

theorem base_N : base.N = 11441 := by
  change Iset.card = 11441
  change (Iraw.map toCode).length = 11441
  rw [List.length_map]
  exact IlenCheck

theorem base_d : base.d = 10 := by
  change portsSet.card = 10
  change (portsRaw.map toCode).length = 10
  rw [List.length_map]
  exact portsLenCheck

theorem base_L : base.L = 11441 := by
  change Xset.card = 11441
  change (Xraw.map toCode).length = 11441
  rw [List.length_map]
  exact XlenCheck

lemma Xlist_nodup : Xlist.Nodup := nodup_map_toCode Xbound (ssorted_nodup XsortCheck)

def XcFast (c : Bool) : Finset Code :=
  ⟨((Xraw.filter (fpBN c)).map toCode : Multiset Code),
    nodup_map_toCode (fun u hu => Xbound u (List.mem_of_mem_filter hu))
      (List.Nodup.filter _ (ssorted_nodup XsortCheck))⟩

lemma mem_XcFast {c : Bool} {x : Code} :
    x ∈ XcFast c ↔ x.val ∈ Xraw ∧ fpBN c x.val = true := by
  rw [XcFast, Finset.mem_mk, Multiset.mem_coe,
    mem_map_toCode (fun u hu => Xbound u (List.mem_of_mem_filter hu)) x, List.mem_filter]

lemma Xc_eq (c : Bool) : base.Xc c = XcFast c := by
  ext x
  rw [RichPortSystem.mem_Xc, mem_XcFast]
  change (x ∈ Xset ∧ ∃ r ∈ portsSet, conflict G4 x (bep c r)) ↔ _
  rw [mem_Xset, fpB_iff]
  exact Iff.rfl

theorem XcFalseLenCheck : (Xraw.filter (fpBN false)).length = 14 := by native_decide
theorem XcTrueLenCheck : (Xraw.filter (fpBN true)).length = 16 := by native_decide

theorem base_Xc_false : (base.Xc false).card = 14 := by
  rw [Xc_eq]
  change ((Xraw.filter (fpBN false)).map toCode).length = 14
  rw [List.length_map]
  exact XcFalseLenCheck

theorem base_Xc_true : (base.Xc true).card = 16 := by
  rw [Xc_eq]
  change ((Xraw.filter (fpBN true)).map toCode).length = 16
  rw [List.length_map]
  exact XcTrueLenCheck

theorem base_eta : base.eta = 11411 := by
  change (Xset \ (base.Xc false ∪ base.Xc true)).card = 11411
  have hsub : base.Xc false ∪ base.Xc true ⊆ Xset := by
    change base.Xc false ∪ base.Xc true ⊆ base.X
    exact Finset.union_subset (base.Xc_subset_X false) (base.Xc_subset_X true)
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint base.Xc_disjoint,
    base_Xc_false, base_Xc_true]
  have hXcard : Xset.card = 11441 := by
    change (Xraw.map toCode).length = 11441
    rw [List.length_map]; exact XlenCheck
  rw [hXcard]

end BaseC21
end ShannonBounds
