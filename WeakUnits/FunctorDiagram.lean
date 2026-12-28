module
public import WeakUnits.HomComposition
public import WeakUnits.TransportTranslation

@[expose] public section

/-! # The weak-unit condition tested directly on realized strict product functors -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Realization (send Pointwise)
open Labels.Arrays (Closed table strict_value)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}

open Pasting.Translation (Test)
open Labels.Arrays (WeakAt)
variable {x : A.X a} {p : U.layer.X (bd x x)}

/-- Only the actual strict functors of the binary diagram enter this condition. -/
structure Diagram (h : d < w) (U : Tower w A.next n) (a : B) : Prop where
  fst : ∀ x y z : A.X a, (product (homs x y) (homs y z) U U).fst.Marked
  snd : ∀ x y z : A.X a, (product (homs x y) (homs y z) U U).snd.Marked
  out : ∀ x y z : A.X a, (comp h U x y z).Marked

theorem diagram (r : U.Recursive) (c : Closed h U.marks a) : Diagram h U a :=
  ⟨fun _ _ _ => first_marked _ _ r r,fun _ _ _ => second_marked _ _ r r,
    (closed_iff r).mp c⟩

theorem diagram_iff (r : U.Recursive) : Diagram h U a ↔ Closed h U.marks a :=
  ⟨fun l => (closed_iff r).mpr l.out,diagram r⟩

def visit (p : U.layer.X (bd x x)) (t : (theta n).Obj) :
    ((U.real (bd x x)).obj t).obj 0 :=
  ((U.real (bd x x)).act ((theta n).last t)).app (Labels.entry U.marks (name U p))

/-- The input cancellation and output tests take place on the realization
of the strict product. The idempotence test takes place on cells. -/
structure TranslationUnit (D : Diagram h U a) (p : U.layer.X (bd x x)) : Prop where
  idem : equivalent U (bd x x) (U.layer.op (high h x x x) p p) p
  left : ∀ (y : A.X a) (t : (theta n).Obj),
    Test (((D.fst x x y).action ()).val t) (((D.snd x x y).action ()).val t)
      (((D.out x x y).action ()).val t) (visit p t)
  right : ∀ (y : A.X a) (t : (theta n).Obj),
    Test (((D.snd y x x).action ()).val t) (((D.fst y x x).action ()).val t)
      (((D.out y x x).action ()).val t) (visit p t)

end
end WeakUnits.Cells.Native.Tower.Tensor
