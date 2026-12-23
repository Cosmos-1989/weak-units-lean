module
public import WeakUnits.PanelCoordinates

@[expose] public section

/-! # Active refinements with fixed two-dimensional labels -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

structure Ref (s : Label G X) (t : Label G Y) where
  map : (theta 2).hom X.shape Y.shape
  pos : (site 2).has map
  act : (Support.thetaSystem 2).active map
  eq : restrict (X := X) (Y := Y) map pos t = s

variable {s : Label G X} {t : Label G Y} {u : Label G Z}

namespace Ref

theorem ext {f g : Ref s t} (e : f.map = g.map) : f = g := by
  cases f; cases g; cases e; rfl

def one (s : Label G X) : Ref s s where
  map := (theta 2).unit _
  pos := (site 2).unit _
  act := (Support.thetaSystem 2).active_id _
  eq := congrArg (Piece.mk _ (A := String.layer (vertical G) X.outer))
    ((FreeSource.two G).unit (x := X.shape) s.val)

def seq (f : Ref s t) (g : Ref t u) : Ref s u where
  map := (theta 2).mul f.map g.map
  pos := (site 2).comp f.pos g.pos
  act := (Support.thetaSystem 2).active_mul f.act g.act
  eq := by
    have e := (FreeSource.two G).comp f.map g.map f.pos g.pos u.val
    exact (congrArg (Piece.mk _ (A := String.layer (vertical G) X.outer)) e.symm).trans
      ((congrArg (restrict (G := G) (X := X) (Y := Y) f.map f.pos) g.eq).trans f.eq)

theorem product_eq (f : Ref s t) : product s = product t :=
  (congrArg product f.eq.symm).trans (active f.map f.pos f.act t)

abbrev outer (f : Ref s t) : Pasting.Arrow X.outer.len Y.outer.len :=
  Theta.Hom.outer f.map

theorem position (D : Widths U) (f : Ref s t) (l) (w : l ≤ X.outer.len) :
    coord D s l w = coord D t _ (f.outer.bound _ w) :=
  (congrArg (fun x => coord D x l w) f.eq.symm).trans (natural D f.map f.pos f.act t l w)

theorem unique_outer (D : Widths U) (f g : Ref s t) : f.outer = g.outer :=
  Pasting.Arrow.ext fun l w => injective D t ((f.position D l w).symm.trans (g.position D l w))

end Ref

def Sees (D : Widths U) (k : Nat) (s : Label G X) :=
  ∃ l, ∃ w : l ≤ X.outer.len, coord D s l w = k

theorem sees_next {D : Widths U} {k : Nat} (f : Ref s t) (r : Sees D k s) : Sees D k t := by
  obtain ⟨_,b,c⟩ := r
  exact ⟨_,_,(f.position D _ b).symm.trans c⟩

end Panel

end
end WeakUnits.Cells.Plane
