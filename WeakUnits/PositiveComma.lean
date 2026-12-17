module
public import WeakUnits.LastVertex
public import WeakUnits.PositiveAdjunction

@[expose] public section

/-! # The positive comma category and the augmentation of its simplicial replacement -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

variable {W : Wide C} {b : C.Obj}

namespace Forms
open Runs
variable (F : Forms W)

open Pasting (Simp Map)
variable (P : Space W) {Q R : Space W} {T : Pre C}

variable {a c d : Key x}

theorem Over.ext {u v : Over W a c} (h : u.val = v.val) : u = v := by
  cases u
  cases v
  cases h
  rfl

def comma (W : Wide C) (x : C.Obj) : Ordinary.Category.{0,0} where
  Obj := Key x
  Hom := Over W
  one a := ⟨C.unit _,W.unit _,C.right a.2⟩
  mul := by
    intro a b c f g
    exact ⟨C.mul f.val g.val,W.comp f.pos g.pos,
      (C.assoc _ _ _).symm.trans
        ((congrArg (fun h => C.mul h g.val) f.triangle).trans g.triangle)⟩
  left f := Over.ext (C.left f.val)
  right f := Over.ext (C.right f.val)
  assoc f g h := Over.ext (C.assoc f.val g.val h.val)

def diagram (x : C.Obj) : Bar.Diagram (comma W x) where
  obj p := P.obj p.1
  res f := P.act f.val f.pos
  unit := P.ident
  comp f g := P.comp _ _ f.pos g.pos

noncomputable def augmentation (x : C.Obj) :
    Bar.Augment (diagram P x).replacement (F.fibreSum P x) where
  label t := F.place P t.idx.2 t.val
  same := by
    intro n i j h
    let u : Over W i.idx j.idx := h.val
    exact (congrArg (F.place P i.idx.2) h.property.symm).trans
      ((F.move P i.idx.2 u.val u.pos j.val).symm.trans
        (congrArg (fun g => F.place P g j.val) u.triangle))
  natural u t := F.vertical P _ u t.val

def startPoint (t : F.Entry P x n) : (diagram P x).Point n :=
  ⟨⟨t.target,t.index⟩,t.val⟩

noncomputable def liftSimplex (t : (diagram P x).Point n) :
    (diagram P x).Arr (F.startPoint P ((F.augmentation P x).label t)) t :=
  ⟨⟨F.leg t.idx.2,F.allowed _,F.factor _⟩,rfl⟩

theorem simplex_unique (t : (diagram P x).Point n)
    (f : (diagram P x).Arr (F.startPoint P ((F.augmentation P x).label t)) t) :
    f = F.liftSimplex P t :=
  Subtype.ext (Over.ext
    (F.leg_unique (F.normal t.idx.2) f.val.pos (F.allowed _) (f.val.triangle.trans (F.factor _).symm)))

end Forms
end Positive
end WeakUnits.Theta
