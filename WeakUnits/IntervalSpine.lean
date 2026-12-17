module
public import WeakUnits.IntervalTransport
public import WeakUnits.RelativeSpine
public import WeakUnits.FieldsLifting

@[expose] public section

/-! # Vertex and edge labels indexed by the ambient positions of an interval -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

open Pasting (Over)
open Pasting.Over.Fields Boundary
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z)

abbrev Vtx (a : (Intervals F S).Obj) := {i : Fin (S.len+1) // contains i a}
abbrev Col (a : (Intervals F S).Obj) := {j : Fin S.len // crosses j a}

def startAt (j : Col a) : Vtx a := ⟨j.val.castSucc,contains_start j.property⟩
def endAt (j : Col a) : Vtx a := ⟨j.val.succ,contains_end j.property⟩

def vpos (a : (Intervals F S).Obj) (k : Fin (a.val.src.1+1)) : Vtx a :=
  ⟨atV (outer a) k,⟨k,rfl⟩⟩

def epos (a : (Intervals F S).Obj) (k : Fin a.val.src.1) : Col a :=
  ⟨_,k,(covers (interval a) k).choose_spec⟩

theorem local_vertex (k : Fin (a.val.src.1+1)) :
    loc (vpos a k).property = k := atV_inj (interval a) (lookup _)

theorem local_col (k : Fin a.val.src.1) :
    col (epos a k).property = k :=
  same_slot (hit _) (covers (interval a) k).choose_spec

theorem global_vertex (i : Vtx a) : vpos a (loc i.property) = i :=
  Subtype.ext (lookup _)

theorem global_col (j : Col a) : epos a (col j.property) = j := by
  apply Subtype.ext
  apply Fin.ext
  exact (pos (interval a) (covers (interval a) (col j.property)).choose_spec).trans
    (pos (interval a) (hit j.property)).symm

theorem start_pos (k : Fin a.val.src.1) : startAt (epos a k) = vpos a k.castSucc :=
  Subtype.ext (at_left (interval a) (covers (interval a) k).choose_spec).symm

theorem end_pos (k : Fin a.val.src.1) : endAt (epos a k) = vpos a k.succ :=
  Subtype.ext (at_right (interval a) (covers (interval a) k).choose_spec).symm

def blockAt (a : (Intervals F S).Obj) : Shape C := block a.val.src.1 (F.obj a.val.src.2)

def joints (a : (Intervals F S).Obj) := A.vertices (Vtx a)

def tips (j : Col a) : Map (joints A a).space A.ends := A.endpoints (startAt j) (endAt j)

def bars (a : (Intervals F S).Obj) : Over (joints A a).space :=
  Pasting.Over.Fields.product (tips A) (fun _ : Col a => A.suspended.level (F.obj a.val.src.2))

theorem bars_kan (h : Pasting.KanFibration (A.endpoint (F.obj a.val.src.2))) :
    Pasting.KanFibration (bars A a).proj := kan _ fun _ => h


end
end Rect
end Positive
end WeakUnits.Theta
