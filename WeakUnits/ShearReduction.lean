module
public import WeakUnits.MarkedFibres

@[expose] public section

/-! # Restricting translation equivalences to the marked triangles -/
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

variable (f : ord.Hom (1 : Nat) (2 : Nat)) (v : ((fixed c a).obj (1 : Nat)).obj 0)

theorem first_edge : fixedFaces a (first 1) = left C.pt a a a :=
  Map.ext fun t => Subtype.ext (by_arrow (f := Theta.lift (horizontal C 1) (first 1).val)
    (g := Strings.leg C.pt .fst) (h := (first 1).property)
    (l := (column_mem (Wide.all C) (rep C.pt 2) (0 : Fin 2)).1)
    (horizontal_ext (arrow_ext rfl rfl)) t.val)

theorem last_edge : fixedFaces a (Blocks.up.val (1 : Nat)) = right C.pt a a a :=
  Map.ext fun t => Subtype.ext (by_arrow (f := Theta.lift (horizontal C 1) (Blocks.up.val (1 : Nat)).val)
    (g := Strings.leg C.pt .snd) (h := (Blocks.up.val (1 : Nat)).property)
    (l := (column_mem (Wide.all C) (rep C.pt 2) (1 : Fin 2)).1)
    (horizontal_ext (arrow_ext rfl rfl)) t.val)

theorem outer_edge : fixedFaces a (long 1) = result C.pt a a a :=
  Map.ext fun t => Subtype.ext (by_arrow (f := Theta.lift (horizontal C 1) (long 1).val)
    (g := Strings.leg C.pt .out) (h := (long 1).property) (l := out_inc _)
    (horizontal_ext (arrow_ext rfl rfl)) t.val)

variable (t : Translates A) (h : Triangle A)
include t h
theorem left_translation :
    HEquiv ((chamber c a (first 1) v).incl.thenMap ((fixed c a).res (long 1))) := by
  apply cut_result
  · have e := (t a (originEdge c a v) ((markedOne c a).to.app v).property C.pt a).1
    rw [stationary] at e
    unfold testFibre
    rw [first_edge,outer_edge]
    exact e
  intro n u w
  apply (consecutive h _).mpr
  have b := given c a _ v u
  have g := ((h _).1 b).mpr w
  refine pair_cases (q := fun j => side A u.val.val (unitStep j)) ?_ ?_
  · rw [show unitStep (0 : Fin 2) = first 1 from double rfl rfl]
    exact b
  rw [show unitStep (1 : Fin 2) = last 1 from double rfl rfl]
  exact g

theorem right_translation :
    HEquiv ((chamber c a (Blocks.up.val (1 : Nat)) v).incl.thenMap ((fixed c a).res (long 1))) := by
  apply cut_result
  · have e := (t a (originEdge c a v) ((markedOne c a).to.app v).property C.pt a).2
    rw [stationary] at e
    unfold testFibre
    rw [last_edge,outer_edge]
    exact e
  intro n u w
  apply (consecutive h _).mpr
  have b := given c a _ v u
  have b := (congrArg (side A u.val.val) (show Blocks.up.val (1 : Nat) = last 1 from double rfl rfl)).mp b
  have g := ((h _).2 b).mpr w
  refine pair_cases (q := fun j => side A u.val.val (unitStep j)) ?_ ?_
  · rw [show unitStep (0 : Fin 2) = first 1 from double rfl rfl]
    exact g
  rw [show unitStep (1 : Fin 2) = last 1 from double rfl rfl]
  exact b

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
