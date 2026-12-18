module
public import WeakUnits.WeakUnitBlocks
public import WeakUnits.InnerSegalCompletion

@[expose] public section

/-! # Graphs and inner families of an outer positive diagram -/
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

open Boundary (under Tests Good)
open Pasting (StringDiagram)
variable {X Y : Pre (wreath C)} {Q : Space (outer C)} {B₀ : Support C}

def graph (P : Space (outer C)) (S : Shape C) : StringDiagram S.len where
  points := P.obj (pt C)
  edge j := P.obj (susp (S.slot j))
  src _ := face P (Strings.source _)
  dst _ := face P (target _)

def strings (P : Space (outer C)) (S : Shape C) :
    SimpIso ((Ran.ground P).spans S).space (graph P S).strings where
  to :=
    { app t := ⟨t.key.item,t.item,fun j => congrArg Boundary.Pair.left (t.fits j),
        fun j => congrArg Boundary.Pair.right (t.fits j)⟩
      natural _ _ := rfl }
  inv :=
    { app t := ⟨⟨(),t.vertex,fun _ => rfl⟩,t.column,fun j => Boundary.Pair.ext (t.left j) (t.right j)⟩
      natural _ _ := rfl }
  left _ := Record.ext (Record.ext rfl (fun _ => rfl)) (fun _ => rfl)
  right _ := rfl

def graphMap (f : Mor P Q) (R : Shape C) : (graph P R).Hom (graph Q R) where
  base := f.val _
  arrow _ := f.val _
  left _ _ := (f.natural _ _ _).symm
  right _ _ := (f.natural _ _ _).symm

def inner (P : Space (outer C)) := Entire.diagram (Boundary.SpaceEdge (W := Wide.all C) P)

def family (P : Space (outer C)) (W : Wide C) :
    Boundary (restrict W (inner P)) (Ran.ground P).ends where
  proj := (Ran.ground P).suspended.proj
  fixed f _ := (Ran.ground P).suspended.fixed f trivial

def change (f : Mor P Q) : Transform (inner P) (inner Q) :=
  Entire.transform (f.pull (Boundary.suspIndex (Wide.all C)))

include k in
theorem graphEquiv (l : Fibrant Q) {f : Mor P Q} (w : f.Weak) (S : Shape C) :
    HEquiv (graphMap f S).map :=
  (graphMap f S).equiv (Probes.object_kan k _) (Probes.object_kan l _)
    (fun _ => horizontal_kan k _ (fromPoint _)) (fun _ => horizontal_kan l _ (fromPoint _))
    (w _) (fun _ => w _)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
