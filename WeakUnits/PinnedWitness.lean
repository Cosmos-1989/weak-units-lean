module
public import WeakUnits.WeakTranslationCriterion
public import WeakUnits.HomotopyTriangles

@[expose] public section

/-! # A triangle over discrete objects can be recognized by its faces up to homotopy -/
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

open Pasting.Translation (Faces closed_homotopy)
variable (δ : Separated P)

def faces (P : Space (outer C)) (r : C.Obj) :
    Faces (P.obj (rep r 2)) (P.obj (susp r)) where
  fst := atColumn P (rep r 2) (0 : Fin 2)
  snd := atColumn P (rep r 2) (1 : Fin 2)
  out := act P (Strings.leg r .out) (out_inc r)

abbrev forget (f : Map K (Room P r a b)) :=
  f.thenMap (atNodes P (susp r) (pair a b)).incl

def Form (f : Map K (Room P r a b)) (g : Map K (Room P r b d))
    (w : Map K (Room P r a d)) :=
  (faces P r).Forms (forget f) (forget g) (forget w)

theorem corners {t : (P.obj (rep r 2)).obj n}
    (l : (atNodes P (susp r) (pair a b)).has ((faces P r).fst.app t))
    (q : (atNodes P (susp r) (pair b d)).has ((faces P r).snd.app t)) :
    (atNodes P (rep r 2) (triple a b d)).has t := by
  refine funext (Units.three_vertices ?_ ?_ ?_)
  · exact (pointed (column (rep r 2) (0 : Fin 2))
      (column_mem (Wide.all C) _ _).1 0 t).symm.trans (congrFun l 0)
  · exact (pointed (column (rep r 2) (0 : Fin 2))
      (column_mem (Wide.all C) _ _).1 1 t).symm.trans (congrFun l 1)
  exact (pointed (column (rep r 2) (1 : Fin 2))
    (column_mem (Wide.all C) _ _).1 1 t).symm.trans (congrFun q 1)

include δ in
theorem witness {f : Map K (Room P r a b)} {g : Map K (Room P r b d)}
    {w : Map K (Room P r a d)} (h : Form f g w) :
    ∃ s : Map K (tri r a b d), Homotopic (s.thenMap (left r a b d)) f ∧
      Homotopic (s.thenMap (right r a b d)) g ∧ Homotopic (s.thenMap (result r a b d)) w := by
  obtain ⟨t,x,y,z⟩ := h
  let s : Map K (tri r a b d) :=
    { app := fun k => ⟨t.app k,corners (t := t.app k)
        (fixed_closed δ (S := susp r) (pair a b) (x.same k).symm (f.app k).property)
        (fixed_closed δ (S := susp r) (pair b d) (y.same k).symm (g.app k).property)⟩
      natural := fun u k => Subtype.ext (t.natural u k) }
  exact ⟨s,closed_homotopy (fixed_closed δ _) x,closed_homotopy (fixed_closed δ _) y,
    closed_homotopy (fixed_closed δ _) z⟩

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
