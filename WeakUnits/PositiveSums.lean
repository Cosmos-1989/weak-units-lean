module
public import WeakUnits.PositiveNormalForms
public import WeakUnits.PositiveSpaces

@[expose] public section

/-! # The sum over reduced arrows, in every simplicial degree -/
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

structure Entry (x : C.Obj) (m : Nat) where
  target : C.Obj
  index : C.hom x target
  reduced : F.reduced index
  val : (P.obj target).obj m

def fibreSum (x : C.Obj) : Simp where
  obj m := F.Entry P x m
  act u t := ⟨t.target,t.index,t.reduced,(P.obj _).act u t.val⟩
  ident := by
    rintro m ⟨z,a,h,t⟩
    exact congrArg (Entry.mk z a h) ((P.obj z).ident t)
  comp := by
    rintro k m n u v ⟨z,a,h,t⟩
    exact congrArg (Entry.mk z a h) ((P.obj z).comp _ _ t)

noncomputable def place (f : C.hom x y) (t : (P.obj y).obj n) : F.Entry P x n :=
  ⟨F.dest f,F.head f,F.normal f,(P.act (F.leg f) (F.allowed f)).app t⟩

theorem place_eq (f : C.hom x z) (t : (P.obj z).obj n)
    {a : C.hom x y} {g : C.hom y z} (h : F.reduced a) (v : W.has g) (e : C.mul a g = f) :
    F.place P f t = ⟨y,a,h,(P.act g v).app t⟩ := by
  obtain ⟨b,k,l⟩ := F.unique h v (F.normal f) (F.allowed f) (e.trans (F.factor f).symm)
  subst y
  obtain rfl := eq_of_heq k
  obtain rfl := eq_of_heq l
  rfl

theorem place_reduced {a : C.hom x y} (h : F.reduced a) (t : (P.obj y).obj n) :
    F.place P a t = ⟨y,a,h,t⟩ :=
  (F.place_eq P _ _ h (W.unit _) (C.right a)).trans (congrArg (Entry.mk _ _ h) (P.ident t))

theorem move (f : C.hom x y) (g : C.hom y z) (v : W.has g) (t : (P.obj z).obj n) :
    F.place P (C.mul f g) t = F.place P f ((P.act g v).app t) :=
  (F.place_eq P _ _ (F.normal f) (W.comp (F.allowed f) v)
    ((C.assoc _ _ _).symm.trans (congrArg (fun l => C.mul l g) (F.factor f)))).trans
      (congrArg (Entry.mk _ _ (F.normal f)) (P.comp _ _ _ _ t).symm)

theorem vertical (f : C.hom x y) (u : Arrow m n) (t : (P.obj y).obj n) :
    F.place P f ((P.obj y).act u t) = (F.fibreSum P x).act u (F.place P f t) :=
  congrArg (Entry.mk _ _ (F.normal f)) ((P.act _ (F.allowed f)).natural u t)

end Forms
end Positive
end WeakUnits.Theta
