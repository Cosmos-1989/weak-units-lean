module
public import WeakUnits.ProbeBlocks

@[expose] public section

/-! # Fibrations of marked strings over their common label -/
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

abbrev fixed (c : Loops A) (z : (P.obj (pt C)).obj 0) := (labels A c).atPoint z
variable {z : (P.obj (pt C)).obj 0}

include k
theorem horizontal_kan (u : Hom (horizontal C m) S) (h : Increasing u.outer) :
    KanFibration (act P u h) :=
  Probes.one k u (bright h) (cancel_horizontal u h)

theorem label_kan (j : Nat) : KanFibration ((labels A c).proj j) :=
  fun {_ _ _} u w => Pasting.ComponentsOf.fibration (all_closed A _)
    (horizontal_kan k (atPoint (horizontal C j) 0) (fromPoint _)) u w

theorem repeats_kan (f : ord.Hom m n) : KanFibration ((repeats A).res f) := by
  apply KanFibration.remove (allMarked A m).incl (fun _ _ _ e => Subtype.ext e)
  intro Z U V i w
  exact Pasting.ComponentsOf.fibration (all_closed A n)
    (horizontal_kan k (Theta.lift (horizontal C m) f.val) f.property) i w

theorem fixed_kan (f : ord.Hom m n) : KanFibration ((fixed c z).res f) := by
  intro Z U V i w
  exact Pasting.Over.fibration (p := (labels A c).proj n) (q := (labels A c).proj m)
    ((repeats A).res f) ((labels A c).fixed f) (repeats_kan (A := A) k f) z i w

theorem fixed_obj (n : Nat) : KanObject ((fixed c z).obj n) := by
  intro K U V i w
  exact Pasting.Over.kan _ (label_kan k c n) z i w

omit k in
theorem unique_zero (t u : ((fixed c z).obj (0 : Nat)).obj n) : t = u :=
  Subtype.ext (Subtype.ext ((at_zero c t.val).symm.trans
    (t.property.trans (u.property.symm.trans (at_zero c u.val)))))

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
