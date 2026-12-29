module
public import WeakUnits.InternalGlobeCells
public import WeakUnits.StrictNerveRecognition

@[expose] public section

/-! # Evaluation of strict functors on internal cells -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

/-- A natural bijection between values on a shape and a family of internal data. -/
structure Reading (D : Description V n) (x : (theta n).Obj) (F : Family V) where
  unpack : ∀ A, (D.view A).obj x → F.obj A
  pack : ∀ A, F.obj A → (D.view A).obj x
  left : ∀ {A} s, unpack A (pack A s) = s
  right : ∀ {A} t, pack A (unpack A t) = t
  natural : ∀ {A B} (f : V.Hom A B) t, unpack B ((D.map f).app t) = F.map f (unpack A t)

namespace Reading
variable (R : Reading D x F)

def read (f : V.Hom (D.shape x) X) : F.obj X := R.unpack X (D.read f)

def name (a : F.obj X) : V.Hom (D.shape x) X := D.factor (R.pack X a)

theorem read_name (a : F.obj X) : R.read (R.name a) = a :=
  (congrArg (R.unpack X) (D.read_factor _)).trans (R.left _)

theorem name_read (f : V.Hom (D.shape x) X) : R.name (R.read f) = f :=
  (congrArg D.factor (R.right _)).trans (D.factor_read _)

theorem inj {f g : V.Hom (D.shape x) X} (h : R.read f = R.read g) : f = g :=
  (R.name_read f).symm.trans ((congrArg R.name h).trans (R.name_read g))

theorem post (f : V.Hom (D.shape x) X) (g : V.Hom X Y) :
    R.read (V.mul f g) = F.map g (R.read f) :=
  (congrArg (R.unpack Y) (D.read_post f g)).trans (R.natural _ _)

theorem natural_name (t : F.obj X) (g : V.Hom X Y) :
    R.name (F.map g t) = V.mul (R.name t) g :=
  R.inj ((R.read_name _).trans ((congrArg (F.map g) (R.read_name _).symm).trans (R.post _ _).symm))

def zero (k : Nat) : Reading Description.discrete (disk 0 k) elements :=
  ⟨fun _ a => a,fun _ a => a,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

def point (D : Description V n) :
    Reading (D.tests.step D.dense) (disk (n+1) 0) (objects V) where
  unpack A := objectAt (D.tests.columns A)
  pack A := objectPanel (D.tests.columns A)
  left _ := rfl
  right _ := object_one _ rfl
  natural _ _ := rfl

end Reading
end
end WeakUnits.StrictTower.Globes
