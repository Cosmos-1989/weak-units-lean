module
public import WeakUnits.PositiveSums

@[expose] public section

/-! # Left Kan extension of simplicial presheaves along a positive inclusion -/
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

noncomputable def pre (f : C.hom x y) : Map (F.fibreSum P y) (F.fibreSum P x) where
  app s := F.place P (C.mul f s.index) s.val
  natural u s := F.vertical P _ u s.val

theorem pre_place (f : C.hom x y) (g : C.hom y z) (t : (P.obj z).obj n) :
    (F.pre P f).app (F.place P g t) = F.place P (C.mul f g) t := by
  change F.place P (C.mul f (F.head g)) ((P.act _ (F.allowed g)).app t) = _
  rw [← F.move P _ _ (F.allowed g),C.assoc,F.factor]

noncomputable def lan : Pre C where
  obj := F.fibreSum P
  act := F.pre P
  ident := by
    rintro x n ⟨y,f,h,t⟩
    change F.place P (C.mul (C.unit x) f) t = _
    rw [C.left,F.place_reduced P h]
  comp := by
    intro x y z n f g t
    change (F.pre P f).app (F.place P (C.mul g t.index) t.val) =
      F.place P (C.mul (C.mul f g) t.index) t.val
    rw [F.pre_place,C.assoc]

noncomputable def eta : Mor P (restrict W (F.lan P)) where
  val x := ⟨F.place P (C.unit x),fun u t => F.vertical P _ u t⟩
  natural := by
    intro x y n f h t
    change F.place P (C.unit x) ((P.act f h).app t) =
      (F.pre P f).app (F.place P (C.unit y) t)
    rw [F.pre_place,← F.move P _ _ h,C.right,C.left]

theorem counit (f : C.hom x y) (t : (P.obj y).obj n) :
    ((F.lan P).act f).app (((F.eta P).val y).app t) = F.place P f t :=
  (F.pre_place P f (C.unit y) t).trans (congrArg (fun a => F.place P a t) (C.right _))

variable {P}

noncomputable def extend (a : Mor P (restrict W T)) : Transform (F.lan P) T where
  val x :=
    { app := fun s => (T.act s.index).app ((a.val s.target).app s.val)
      natural := fun u s => (congrArg (T.act s.index).app ((a.val s.target).natural u s.val)).trans
        ((T.act s.index).natural u _) }
  natural := by
    intro x y n f t
    let g := C.mul f t.index
    have h : (a.val (F.dest g)).app ((P.act (F.leg g) (F.allowed g)).app t.val) =
        (T.act (F.leg g)).app ((a.val t.target).app t.val) :=
      a.natural _ _ _
    exact (congrArg (T.act (F.head g)).app h).trans
      ((T.comp _ _ _).trans ((congrArg (fun u => (T.act u).app ((a.val t.target).app t.val))
        (F.factor g)).trans (T.comp _ _ _).symm))

theorem extend_place (a : Mor P (restrict W T)) (f : C.hom x y) (s : (P.obj y).obj n) :
    ((F.extend a).val x).app (F.place P f s) = (T.act f).app ((a.val y).app s) :=
  (congrArg (T.act (F.head f)).app (a.natural _ (F.allowed f) s)).trans
    ((T.comp _ _ _).trans (congrArg (fun u => (T.act u).app ((a.val y).app s)) (F.factor f)))

end Forms
end Positive
end WeakUnits.Theta
