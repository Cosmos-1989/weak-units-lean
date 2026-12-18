module
public import WeakUnits.TranslationAction
public import WeakUnits.AdjoiningUnits
public import WeakUnits.ClosedComponents

@[expose] public section

/-! # Fixed tuples are unions of components over discrete objects -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

open Blocks (forgetFirst)
open Blocks.Shear (initial first last long)
open Pasting.Coordinates (joint)
variable {A} (k : Fibrant P) (c : Loops A)

namespace Pin
open Pasting (PartialMap SimpIso)
open Boundary (column_mem atColumn)
variable {a b d : (P.obj (pt C)).obj 0}

open Pasting.Over.Fields (Record)
variable {z : Points P S} {w : Points P D}

open Pasting.Translation (Test hold)
variable {r : C.Obj}

def Separated (P : Space (outer C)) : Prop :=
  ∀ {m} (u v : (P.obj (pt C)).obj m),
    (P.obj (pt C)).quotient.app u = (P.obj (pt C)).quotient.app v → u = v

theorem separated_of_iso {I : Type} (i : SimpIso (P.obj (pt C)) (Pasting.discrete I)) :
    Separated P :=
  fun {_} u v e => i.one _ ((i.to.descend_eq u).symm.trans
    ((congrArg i.to.descend e).trans (i.to.descend_eq v)))

variable (δ : Separated P)

include δ in
theorem separate {L : Simp} (f : Map L (P.obj (pt C))) {x : L.obj n} {y : L.obj m}
    (e : L.quotient.app x = L.quotient.app y) (a : Obj P)
    (u : f.app x = (P.obj (pt C)).constant a n) :
    f.app y = (P.obj (pt C)).constant a m := by
  apply δ
  exact (f.quotient_natural _).trans ((congrArg f.components e.symm).trans
    ((f.quotient_natural _).symm.trans ((congrArg (P.obj _).quotient.app u).trans
      (((P.obj _).quotient.natural (Arrow.drop n) a).trans
        ((P.obj _).quotient.natural (Arrow.drop m) a).symm))))

include δ in
theorem fixed_closed (z : Points P S) : Closed (atNodes P S z) :=
  fun {_ _ _ _} e h => funext fun i => separate δ (node P S i) e (z i) (congrFun h i)

include δ in
theorem discrete_obj (u v : Obj P) (e : (P.obj (pt C)).cls u = (P.obj (pt C)).cls v) : u = v :=
  δ u v (((P.obj _).quotient_zero _).trans (e.trans ((P.obj _).quotient_zero _).symm))

theorem room_first (v : (Room P r a b).obj 0) : (face P (Strings.source r)).app v.val = a :=
  (at_node v 0).trans ((P.obj _).constant_zero _)

theorem room_last (v : (Room P r a b).obj 0) : (face P (target r)).app v.val = b :=
  (at_node v 1).trans ((P.obj _).constant_zero _)

include δ in
theorem same_room {x y : Obj P} (u : (Room P r a b).obj 0) (v : (Room P r x y).obj 0)
    (e : (P.obj (susp r)).cls u.val = (P.obj (susp r)).cls v.val) : a = x ∧ b = y :=
  ⟨(room_first u).symm.trans ((discrete_obj δ _ _
    (congrArg (face P (Strings.source r)).components e)).trans (room_first v)),
    (room_last u).symm.trans ((discrete_obj δ _ _
      (congrArg (face P (target r)).components e)).trans (room_last v))⟩

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
