module
public import WeakUnits.CartesianBase

@[expose] public section

/-! # Strict enriched functors and the category of enrichments -/
namespace WeakUnits.StrictTower
open Ordinary (Category)
noncomputable section
variable {V : Cartesian} {A B C D : Enriched V} {T S : V.Obj}

structure Functor (A B : Enriched V) where
  obj : A.Obj → B.Obj
  hom : ∀ x y, V.Hom (A.hom x y) (B.hom (obj x) (obj y))
  unit : ∀ T x, V.mul (A.identity T x) (hom x x) = B.identity T (obj x)
  comp : ∀ {T x y z} (f : V.Hom T (A.hom x y)) (g : V.Hom T (A.hom y z)),
    V.mul (A.mul f g) (hom x z) = B.mul (V.mul f (hom x y)) (V.mul g (hom y z))

namespace Functor
variable (F : Functor A B) (G : Functor B C) (H : Functor C D)

def map {x y : A.Obj} (f : V.Hom T (A.hom x y)) : V.Hom T (B.hom (F.obj x) (F.obj y)) :=
  V.mul f (F.hom x y)

theorem pre_map (e : V.Hom S T) {x y : A.Obj} (f : V.Hom T (A.hom x y)) :
    V.mul e (F.map f) = F.map (V.mul e f) := (V.assoc _ _ _).symm

theorem ext {F F' : Functor A B} (o : ∀ x, F.obj x = F'.obj x)
    (h : ∀ x y, HEq (F.hom x y) (F'.hom x y)) : F = F' := by
  cases F; cases F'
  cases funext o
  congr
  exact funext fun x => funext fun y => eq_of_heq (h x y)

def id (A : Enriched V) : Functor A A where
  obj := _root_.id
  hom x y := V.one (A.hom x y)
  unit _ _ := V.right _
  comp f g := by rw [V.right, V.right, V.right]

def seq : Functor A C where
  obj x := G.obj (F.obj x)
  hom x y := V.mul (F.hom x y) (G.hom _ _)
  unit T x := by rw [← V.assoc, F.unit, G.unit]
  comp f g := by rw [← V.assoc, F.comp, G.comp, V.assoc, V.assoc g]

theorem left : (id A).seq F = F := ext (fun _ => rfl) fun _ _ => heq_of_eq (V.left _)
theorem right : F.seq (id B) = F := ext (fun _ => rfl) fun _ _ => heq_of_eq (V.right _)
theorem assoc : (F.seq G).seq H = F.seq (G.seq H) :=
  ext (fun _ => rfl) fun _ _ => heq_of_eq (V.assoc _ _ _)

end Functor

def enrichments (V : Cartesian) : Category.{1,0} where
  Obj := Enriched V
  Hom := Functor
  one := Functor.id
  mul := Functor.seq
  left := Functor.left
  right := Functor.right
  assoc := Functor.assoc

def point (V : Cartesian) : Enriched V where
  Obj := Unit
  hom _ _ := V.pt
  unit _ := V.one V.pt
  compose _ _ _ := V.bang _
  left f := (V.unique _).trans (V.unique f).symm
  right f := (V.unique _).trans (V.unique f).symm
  assoc _ _ _ := (V.unique _).trans (V.unique _).symm

def toPoint (A : Enriched V) : Functor A (point V) where
  obj _ := ()
  hom _ _ := V.bang _
  unit _ _ := (V.unique _).trans (V.unique _).symm
  comp _ _ := (V.unique _).trans (V.unique _).symm

theorem toPoint_unique (F : Functor A (point V)) : F = toPoint A :=
  Functor.ext (fun _ => rfl) fun x y => heq_of_eq (V.unique (F.hom x y))

end
end WeakUnits.StrictTower
