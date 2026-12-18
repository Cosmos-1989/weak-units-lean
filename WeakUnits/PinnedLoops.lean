module
public import WeakUnits.TriangleMarks
public import WeakUnits.ComponentPullback

@[expose] public section

/-! # Marked chains as a union of components over a constant tuple -/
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

def constantAt (m : Nat) : Points P (horizontal C m) := fun _ => a

def chains (a : Obj P) (m : Nat) := atNodes P (horizontal C m) (constantAt a m)

def kept (A : Marks (disk C) P) (a : Obj P) (m : Nat) :=
  pull (chains a m).incl (allMarked A m)

def fixedIso (m : Nat) :
    SimpIso ((fixed c a).obj m) (kept A a m).toSimp where
  to :=
    { app t := ⟨⟨t.val.val,funext fun i => (independent c t.val i).symm.trans t.property⟩,t.val.property⟩
      natural _ _ := rfl }
  inv :=
    { app t := ⟨⟨t.val.val,t.property⟩,at_node (z := constantAt a m) t.val 0⟩
      natural _ _ := rfl }
  left _ := rfl
  right _ := rfl

def every (A : Marks (disk C) P) (a : Obj P) (m : Nat) : Sub (edges (constantAt a m)) where
  has t := ∀ j, (A.sub ()).has (t j).val
  stable u _ h j := (A.sub ()).stable u (h j)

theorem every_closed (A : Marks (disk C) P) (m : Nat) : Closed (every A a m) :=
  fun e h j => Closed.pullback (A.closed ())
    ((Pasting.Families.atCoord (line (constantAt a m)) j).thenMap
      (atNodes P (susp C.pt) (pair a a)).incl) e (h j)

def everyIso (m : Nat) : SimpIso (every A a m).toSimp
    (Pasting.Families.pi (fun _ : Fin m => (fixed c a).obj (1 : Nat))) where
  to :=
    { app t j := ⟨⟨(t.val j).val,(one_iff _ _).mpr (t.property j)⟩,at_node (t.val j) 0⟩
      natural _ _ := rfl }
  inv :=
    { app t := ⟨fun j => ⟨(t j).val.val,funext fun i => (independent c (t j).val i).symm.trans
        ((t j).property.trans (congrArg (fun z => (P.obj (pt C)).constant z _)
          (pair_cases (q := fun i => a = pair a a i) rfl rfl i)))⟩,
        fun j => (one_iff _ _).mp (t j).val.property⟩
      natural _ _ := rfl }
  left _ := rfl
  right _ := rfl

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
