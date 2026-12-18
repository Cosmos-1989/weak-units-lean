module
public import WeakUnits.TriangleFibres

@[expose] public section

/-! # Left and right translation on fixed positive mapping spaces -/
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

open Blocks.Shear (double)
variable {p q l : Nat}

open Pasting.ComponentsOf (pull)
variable (a : Obj P)

variable (r : C.Obj) (b d : Obj P)
open Pasting.Arc (fibre)

def On (A : Marks (disk C) P) {a : Obj P} (u : (Room P C.pt a a).obj 0) :=
  (A.sub ()).has u.val

def Translates (A : Marks (disk C) P) : Prop :=
  ∀ (a : Obj P) (u : (Room P C.pt a a).obj 0), On A u →
    ∀ (r : C.Obj) (b : Obj P),
      HEquiv ((fibre (left r a a b) ((move r a).app u)).incl.thenMap (result r a a b)) ∧
      HEquiv ((fibre (right r b a a) ((move r a).app u)).incl.thenMap (result r b a a))

theorem stationary (u : (Room P C.pt a a).obj 0) :
    (move C.pt a).app u = u := by
  have e : Strings.up (C.last C.pt) = Theta.unit (susp C.pt) :=
    (congrArg Strings.up (C.unique (C.unit C.pt)).symm).trans (up_unit _)
  exact Subtype.ext ((by_arrow (h := Increasing.ident _) (l := Increasing.ident _) e u.val).trans
    (P.ident _))

def loops (A : Marks (disk C) P) (a : Obj P) :=
  pull (atNodes P (susp C.pt) (pair a a)).incl (A.sub ())

def markedOne : SimpIso ((fixed c a).obj (1 : Nat)) (loops A a).toSimp where
  to :=
    { app t := ⟨⟨t.val.val,funext fun i => (independent c t.val i).symm.trans
        (t.property.trans (congrArg (fun z => (P.obj (pt C)).constant z _)
          (pair_cases (q := fun i => a = pair a a i) rfl rfl i)))⟩,(one_iff _ _).mp t.val.property⟩
      natural _ _ := rfl }
  inv :=
    { app t := ⟨⟨t.val.val,(one_iff _ _).mpr t.property⟩,at_node t.val 0⟩
      natural _ _ := rfl }
  left _ := rfl
  right _ := rfl

def fixedFaces (a : Obj P) (f : ord.Hom (1 : Nat) (2 : Nat)) :
    Map (tri C.pt a a a) (Room P C.pt a a) :=
  along (S := susp C.pt) (D := rep C.pt 2) (z := pair a a) (w := triple a a a)
    (Theta.lift (horizontal C 1) f.val) f.property (fun i => by simp [triple,pair])

theorem uniformTriple : triple a a a = constantAt a 2 := by
  funext i
  simp [triple,constantAt]

def keepTwo (A : Marks (disk C) P) (a : Obj P) :=
  pull (atNodes P (rep C.pt 2) (triple a a a)).incl (allMarked A 2)

def markedTwo : SimpIso ((fixed c a).obj (2 : Nat)) (keepTwo A a).toSimp where
  to :=
    { app t := ⟨⟨t.val.val,funext fun i => (independent c t.val i).symm.trans
        (t.property.trans (congrArg (fun z => (P.obj (pt C)).constant z _)
          (congrFun (uniformTriple a).symm i)))⟩,t.val.property⟩
      natural _ _ := rfl }
  inv :=
    { app t := ⟨⟨t.val.val,t.property⟩,at_node t.val 0⟩
      natural _ _ := rfl }
  left _ := rfl
  right _ := rfl

theorem rawFace (f : ord.Hom (1 : Nat) (2 : Nat)) (t : ((fixed c a).obj (2 : Nat)).obj n) :
    ((markedOne c a).to.app (((fixed c a).res f).app t)).val =
      (fixedFaces a f).app (((markedTwo c a).to.app t).val) := rfl

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
