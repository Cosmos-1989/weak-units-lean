module
public import WeakUnits.PinnedLoops

@[expose] public section

/-! # The Segal condition for strings of marked loops -/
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

def adjacent (E : Diagram ord) (m : Nat) : Map (E.obj m)
    (Pasting.Families.pi (fun _ : Fin m => E.obj (1 : Nat))) :=
  ⟨fun t j => (E.res (unitStep j)).app t,fun u t => funext fun j => (E.res (unitStep j)).natural u t⟩

theorem every_iff (h : Triangle A) (t : (chains a m).toSimp.obj n) :
    (every A a m).has ((spine (constantAt a m)).app t) ↔ (kept A a m).has t := by
  change _ ↔ (allMarked A m).has t.val
  rw [consecutive h]
  exact forall_congr' fun j => iff_of_eq (congrArg (A.sub ()).has (by_arrow
    (h := (column_mem (Wide.all C) (horizontal C m) j).1) (l := (unitStep j).property) (column_step j) t.val))

theorem marked_spine (s : Segal P) (h : Triangle A) (m : Nat) :
    HEquiv (adjacent (fixed c a) m) := by
  have e := Pasting.ComponentsOf.equiv (s _ (constantAt a m))
    (Closed.pullback (all_closed A m) (chains a m).incl) (every_closed a A m)
    (fun t => every_iff a h t)
  refine (congrArg HEquiv (Map.ext (f := ((fixedIso c a m).to.thenMap _).thenMap
    (everyIso c a m).to) (g := adjacent (fixed c a) m) ?_)).mp
    (((HEquiv.of_iso (fixedIso c a m)).comp e).comp (HEquiv.of_iso (everyIso c a m)))
  intro n t
  exact funext fun j => Subtype.ext (Subtype.ext (by_arrow
    (f := column (horizontal C m) j) (g := Theta.lift (horizontal C 1) (unitStep j).val)
    (h := (column_mem (Wide.all C) (horizontal C m) j).1)
    (l := (unitStep j).property) (column_step j) t.val.val))

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
