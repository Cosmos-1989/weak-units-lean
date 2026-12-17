module
public import WeakUnits.MappingSpace
public import WeakUnits.NervePushout

@[expose] public section

/-! # Simplicial presheaves in fixed vertical degree -/
namespace WeakUnits.Theta
open Site
variable {C : Cat} {X Y : Pre C} {K L : SetPre C} {x y : C.Obj} {m n : Nat}

def Pre.level (X : Pre C) (n : Nat) : SetPre C where
  obj x := (X.obj x).obj n
  res f := (X.act f).app
  ident := X.ident
  comp := X.comp

def Pre.operator (X : Pre C) (u : Pasting.Arrow m n) : NatMap (X.level n) (X.level m) :=
  ⟨fun {x} => (X.obj x).act u,fun f t => ((X.act f).natural u t).symm⟩

def Transform.level (a : Transform X Y) (n : Nat) : NatMap (X.level n) (Y.level n) :=
  ⟨fun {x} => (a.val x).app,a.natural⟩

def Site.SetPre.const (K : SetPre C) : Pre C where
  obj x := ⟨fun _ => K.obj x,fun _ => id,fun _ => rfl,fun _ _ _ => rfl⟩
  act f := ⟨K.res f,fun _ _ => rfl⟩
  ident := K.ident
  comp := K.comp

def Site.NatMap.const (a : NatMap K L) : Transform K.const L.const where
  val _ := ⟨a.app,fun _ _ => rfl⟩
  natural := a.natural

def Site.NatMap.sectionAt (a : NatMap (yo x) K) := a.app (C.unit x)

def Site.yoneda (K : SetPre C) {x} (t : K.obj x) : NatMap (yo x) K where
  app f := K.res f t
  natural f g := (K.comp f g t).symm

theorem Site.NatMap.yoneda (a : NatMap (yo x) K) (f : C.hom y x) :
    K.res f a.sectionAt = a.app f := by
  unfold sectionAt
  exact (a.natural f _).symm.trans (congrArg a.app (C.right f))

namespace Pre
def simplex (X : Pre C) (n : Nat) :
    SetIso (X.level n) (power X (Pasting.full (Pasting.simplex n))) where
  to :=
    { app := fun {x} a => ⟨fun f _ => (X.obj x).act f a,fun u f _ => ((X.obj x).comp u f a).symm⟩
      natural := fun f t => Pasting.PartialMap.ext fun u _ => ((X.act f).natural u t).symm }
  inv :=
    { app := fun a => Pasting.PartialMap.val a (Pasting.Arrow.ident n) trivial
      natural := fun _ _ => rfl }
  left := fun {x} a => (X.obj x).ident a
  right a := Pasting.PartialMap.ext fun f _ =>
    (Pasting.PartialMap.natural a f (Pasting.Arrow.ident n) trivial).symm

end Pre
end WeakUnits.Theta
