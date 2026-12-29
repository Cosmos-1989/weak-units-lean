module
public import WeakUnits.Ordinary

@[expose] public section

/-! # Small cartesian enrichment, starting with sets -/
namespace WeakUnits.StrictTower
open Ordinary (Category)
noncomputable section

/-- A base with chosen terminal object and binary products. -/
structure Cartesian extends Category.{1,0} where
  pt : Obj
  bang : ∀ X, Hom X pt
  unique : ∀ {X} (f : Hom X pt), f = bang X
  pair : Obj → Obj → Obj
  fst : ∀ X Y, Hom (pair X Y) X
  snd : ∀ X Y, Hom (pair X Y) Y
  join : ∀ {T X Y}, Hom T X → Hom T Y → Hom T (pair X Y)
  first : ∀ {T X Y} (f : Hom T X) (g : Hom T Y), mul (join f g) (fst X Y) = f
  second : ∀ {T X Y} (f : Hom T X) (g : Hom T Y), mul (join f g) (snd X Y) = g
  detect : ∀ {T X Y} {f g : Hom T (pair X Y)},
    mul f (fst X Y) = mul g (fst X Y) → mul f (snd X Y) = mul g (snd X Y) → f = g

namespace Cartesian
variable (V : Cartesian) {T S X Y : V.Obj}

theorem pre_join (e : V.Hom S T) (f : V.Hom T X) (g : V.Hom T Y) :
    V.mul e (V.join f g) = V.join (V.mul e f) (V.mul e g) :=
  V.detect (by rw [V.assoc, V.first, V.first]) (by rw [V.assoc, V.second, V.second])

theorem pre_bang (e : V.Hom S T) : V.mul e (V.bang T) = V.bang S := V.unique _

theorem components (f : V.Hom T (V.pair X Y)) :
    V.join (V.mul f (V.fst X Y)) (V.mul f (V.snd X Y)) = f :=
  V.detect (V.first _ _) (V.second _ _)

end Cartesian

def sets : Cartesian where
  Obj := Type
  Hom X Y := X → Y
  one _ := id
  mul f g := g ∘ f
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  pt := Unit
  bang _ _ := ()
  unique _ := rfl
  pair := Prod
  fst _ _ := Prod.fst
  snd _ _ := Prod.snd
  join f g t := (f t, g t)
  first _ _ := rfl
  second _ _ := rfl
  detect h k := funext fun t => Prod.ext (congrFun h t) (congrFun k t)

/-- The defining data use only hom objects in the previous dimension. -/
structure Graph (V : Cartesian) where
  Obj : Type
  hom : Obj → Obj → V.Obj
  unit : ∀ x, V.Hom V.pt (hom x x)
  compose : ∀ x y z, V.Hom (V.pair (hom x y) (hom y z)) (hom x z)

namespace Graph
variable {V : Cartesian} (A : Graph V) {T S : V.Obj} {x y z : A.Obj}

def identity (T : V.Obj) (x : A.Obj) : V.Hom T (A.hom x x) :=
  V.mul (V.bang T) (A.unit x)

def mul (f : V.Hom T (A.hom x y)) (g : V.Hom T (A.hom y z)) : V.Hom T (A.hom x z) :=
  V.mul (V.join f g) (A.compose x y z)

theorem pre_id (e : V.Hom S T) (x : A.Obj) :
    V.mul e (A.identity T x) = A.identity S x := by
  rw [identity, ← V.assoc, V.pre_bang]; rfl

theorem pre_mul (e : V.Hom S T) (f : V.Hom T (A.hom x y)) (g : V.Hom T (A.hom y z)) :
    V.mul e (A.mul f g) = A.mul (V.mul e f) (V.mul e g) := by
  rw [mul, ← V.assoc, V.pre_join]; rfl

end Graph

/-- The equations are tested on generalized elements with arbitrary domain. -/
structure Enriched (V : Cartesian) extends Graph V where
  left : ∀ {T x y} (f : V.Hom T (hom x y)), toGraph.mul (toGraph.identity T x) f = f
  right : ∀ {T x y} (f : V.Hom T (hom x y)), toGraph.mul f (toGraph.identity T y) = f
  assoc : ∀ {T w x y z} (f : V.Hom T (hom w x)) (g : V.Hom T (hom x y))
    (h : V.Hom T (hom y z)), toGraph.mul (toGraph.mul f g) h = toGraph.mul f (toGraph.mul g h)

end
end WeakUnits.StrictTower
