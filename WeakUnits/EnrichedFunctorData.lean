module
public import WeakUnits.EnrichedHomTest

@[expose] public section

/-! # An object function with strict hom maps, preserving composition and outer weak units -/
namespace WeakUnits.Cells.Native.ModelFor.Enriched
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (root face marks atLevel alongFace)
open ModelFor.Spine (zero Leg vertexAt)
open Unital.Blocks (pick)
open Disks (globes)
noncomputable section
variable {n : Nat} {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {x y z : A.X PUnit.unit} {t : (theta n).Obj}
    {P : Space (site n)} {D : Marking (globes n) P}
open ModelFor.Horizontal (diagram)
open ModelFor.Spine (asLeg asLeg_inj asLeg_face)
open Shift.Homs (H)
variable {U T : Model n}
open ModelFor.Endpoints (hom inc)
open ModelFor.Horizontal (action pull)
open Tower (Strict)
variable {B : Layer (initial (n+1))} {V : Tower (n+1) B.next n}
    (s : (Tower.step h B V).Recursive)
open ModelFor.Endpoints (presentation)
open Shift.Homs (compose)
open RowProduct (width)
abbrev readHom (x y : A.X PUnit.unit) (l m : B.X PUnit.unit)
    (u : Arrow (hom r x y) (hom s l m)) :=
  read (presentation r x y) (presentation s l m) u

structure Functor where
  obj : A.X PUnit.unit → B.X PUnit.unit
  arr : ∀ x y, Arrow (hom r x y) (hom s (obj x) (obj y))
  mult : ∀ {M : Model n} {x y z} (p : Arrow M (hom r x y)) (q : Arrow M (hom r y z)),
    (Shift.Homs.compose r (RowProduct.width n) p q).seq (arr x z) =
      Shift.Homs.compose s (RowProduct.width n) (p.seq (arr x y)) (q.seq (arr y z))
  unit : ∀ x (v : Cells.Hom (Labels.atoms W.system) x x), Tower.UnitAt r v →
    Tower.UnitAt s (x := obj x)
      (((readHom r s x x (obj x) (obj x) (arr x x)).map.val (theta n).pt).app (m := 0) v)

variable {r s} (F : Functor r s)

abbrev component (x y : A.X PUnit.unit) :=
  readHom r s x y (F.obj x) (F.obj y) (F.arr x y)

def value (x y : A.X PUnit.unit) (t : (theta n).Obj) :
    (W.system.atShape t).X (bd x y) → (V.system.atShape t).X (bd (F.obj x) (F.obj y)) :=
  ((component F x y).map.val t).app (m := 0)

theorem application (p : Arrow U (hom r x y)) :
    Shift.view (p.seq (F.arr x y)) = (Shift.view p).seq (component F x y) :=
  read_comp (own U) (presentation r x y) (presentation s (F.obj x) (F.obj y)) p (F.arr x y)

end
end WeakUnits.Cells.Native.ModelFor.Enriched
