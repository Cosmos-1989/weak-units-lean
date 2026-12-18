module
public import WeakUnits.ConsecutiveMarks
public import WeakUnits.PinnedLifting

@[expose] public section

/-! # Recognition of a fully marked string by its consecutive entries -/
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

def hres (P : Space (outer C)) (f : ord.Hom p q) :=
  act P (Theta.lift (horizontal C p) f.val) f.property

theorem hcomp (f : ord.Hom p q) (g : ord.Hom q l) (t : (P.obj (horizontal C l)).obj n) :
    (hres P f).app ((hres P g).app t) = (hres P (ord.mul f g)).app t :=
  by_comp (f := Theta.lift (horizontal C p) f.val) (g := Theta.lift (horizontal C q) g.val)
    (u := Theta.lift (horizontal C p) (ord.mul f g).val) (h := f.property) (l := g.property) (w := (ord.mul f g).property)
    (horizontal_ext rfl) t

def side (A : Marks (disk C) P) (t : (P.obj (horizontal C m)).obj n)
    (f : ord.Hom (1 : Nat) m) := (A.sub ()).has ((hres P f).app t)

def Triangle (A : Marks (disk C) P) :=
  ∀ {n} (t : (P.obj (horizontal C 2)).obj n),
    (side A t (first 1) → (side A t (last 1) ↔ side A t (long 1))) ∧
    (side A t (last 1) → (side A t (first 1) ↔ side A t (long 1)))

theorem consecutive (h : Triangle A) (t : (P.obj (horizontal C m)).obj n) :
    (allMarked A m).has t ↔ ∀ j, side A t (unitStep j) := by
  refine ⟨fun g j => g _ (unitStep j).property,fun u f r =>
    propagate (side A t) (fun g => ?_) u ⟨f,r⟩⟩
  have w (d : ord.Hom (1 : Nat) (2 : Nat)) :
      side A ((hres P g).app t) d = side A t (ord.mul d g) :=
    congrArg (A.sub ()).has (hcomp d g t)
  rw [← w,← w,← w]
  exact fun a => ((h _).1 a).mp

theorem column_step (j : Fin m) :
    column (horizontal C m) j = Theta.lift (horizontal C 1) (unitStep j).val := by
  apply horizontal_ext
  exact congrArg Subtype.val (double (f := ⟨_,(column_mem (Wide.all C)
    (horizontal C m) j).1⟩) (g := unitStep j) rfl rfl)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
